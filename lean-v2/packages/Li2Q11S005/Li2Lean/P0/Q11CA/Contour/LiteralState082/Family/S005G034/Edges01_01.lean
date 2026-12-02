/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G034.Coordinates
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

def q11EdgeS005G034082P01U : Rat := ((-66102006225569585428753 : Rat) / 138030286034976362202500)
def q11EdgeS005G034082P01LogArgument : Rat := ((6146311159535289082304850252535497738839135009 : Rat) / 19052359862897390557324675742920470651006250000)
def q11EdgeS005G034082P01AtanArgument : Rat := ((-66102006225569585428753 : Rat) / 42152531744725000000000)
theorem q11EdgeS005G034082P01U_exact : q11EdgeS005G034082X - pinnedEdge 1 = q11EdgeS005G034082P01U := by
  have hBridge1 : q11EdgeS005G034082X = N3.frac (-28681297924906899205631) (276060572069952724405000) := by simp only [q11EdgeS005G034082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (138030286034976362202500 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-28681297924906899205631 : Int) * 32 - (12 : Int) * 276060572069952724405000) * (138030286034976362202500 : Int) = (-66102006225569585428753 : Int) * 276060572069952724405000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G034082X - pinnedEdge 1) = N3.frac (-66102006225569585428753) (138030286034976362202500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G034082P01U = N3.frac (-66102006225569585428753) (138030286034976362202500) := by simp only [q11EdgeS005G034082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (138030286034976362202500 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (138030286034976362202500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-66102006225569585428753 : Int) * 138030286034976362202500 = (-66102006225569585428753 : Int) * 138030286034976362202500 := by decide +kernel
  have hBridge12 : (q11EdgeS005G034082X - pinnedEdge 1) = q11EdgeS005G034082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G034082P01LogArgument_exact : q11EdgeS005G034082P01U ^ 2 + q11EdgeS005G034082Y ^ 2 = q11EdgeS005G034082P01LogArgument := by
  have hBridge1 : q11EdgeS005G034082P01U = N3.frac (-66102006225569585428753) (138030286034976362202500) := by simp only [q11EdgeS005G034082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (138030286034976362202500 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (138030286034976362202500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (19052359862897390557324675742920470651006250000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-66102006225569585428753 : Int) * (-66102006225569585428753 : Int) * (19052359862897390557324675742920470651006250000 : Int) = (4369475227045240229739524627535497738839135009 : Int) * 138030286034976362202500 * 138030286034976362202500 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082P01U * q11EdgeS005G034082P01U) = N3.frac (4369475227045240229739524627535497738839135009) (19052359862897390557324675742920470651006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P01U ^ 2) = (q11EdgeS005G034082P01U * q11EdgeS005G034082P01U) := pow_two q11EdgeS005G034082P01U
  have hBridge8 : (q11EdgeS005G034082P01U ^ 2) = N3.frac (4369475227045240229739524627535497738839135009) (19052359862897390557324675742920470651006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082Y = N3.frac (16861012697890000000) (55212114413990544881) := by simp only [q11EdgeS005G034082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3048377578063582489171948118867275304161 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16861012697890000000 : Int) * (16861012697890000000 : Int) * (3048377578063582489171948118867275304161 : Int) = (284293749198407816410452100000000000000 : Int) * 55212114413990544881 * 55212114413990544881 := by decide +kernel
  have hBridge14 : (q11EdgeS005G034082Y * q11EdgeS005G034082Y) = N3.frac (284293749198407816410452100000000000000) (3048377578063582489171948118867275304161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G034082Y ^ 2) = (q11EdgeS005G034082Y * q11EdgeS005G034082Y) := pow_two q11EdgeS005G034082Y
  have hBridge16 : (q11EdgeS005G034082Y ^ 2) = N3.frac (284293749198407816410452100000000000000) (3048377578063582489171948118867275304161) := hBridge15.trans hBridge14
  have hInt17 : (19052359862897390557324675742920470651006250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3048377578063582489171948118867275304161 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (19052359862897390557324675742920470651006250000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((4369475227045240229739524627535497738839135009 : Int) * 3048377578063582489171948118867275304161 + (284293749198407816410452100000000000000 : Int) * 19052359862897390557324675742920470651006250000) * (19052359862897390557324675742920470651006250000 : Int) = (6146311159535289082304850252535497738839135009 : Int) * 19052359862897390557324675742920470651006250000 * 3048377578063582489171948118867275304161 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G034082P01U ^ 2) + (q11EdgeS005G034082Y ^ 2)) = N3.frac (6146311159535289082304850252535497738839135009) (19052359862897390557324675742920470651006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G034082P01LogArgument = N3.frac (6146311159535289082304850252535497738839135009) (19052359862897390557324675742920470651006250000) := by simp only [q11EdgeS005G034082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (19052359862897390557324675742920470651006250000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (19052359862897390557324675742920470651006250000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (6146311159535289082304850252535497738839135009 : Int) * 19052359862897390557324675742920470651006250000 = (6146311159535289082304850252535497738839135009 : Int) * 19052359862897390557324675742920470651006250000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G034082P01U ^ 2) + (q11EdgeS005G034082Y ^ 2)) = q11EdgeS005G034082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G034082P01AtanArgument_exact : q11EdgeS005G034082P01U / q11EdgeS005G034082Y = q11EdgeS005G034082P01AtanArgument := by
  have hBridge1 : q11EdgeS005G034082P01U = N3.frac (-66102006225569585428753) (138030286034976362202500) := by simp only [q11EdgeS005G034082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082Y = N3.frac (16861012697890000000) (55212114413990544881) := by simp only [q11EdgeS005G034082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (138030286034976362202500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (42152531744725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (16861012697890000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-66102006225569585428753 : Int) * 55212114413990544881 * (42152531744725000000000 : Int) = (-66102006225569585428753 : Int) * 138030286034976362202500 * (16861012697890000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082P01U / q11EdgeS005G034082Y) = N3.frac (-66102006225569585428753) (42152531744725000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G034082P01AtanArgument = N3.frac (-66102006225569585428753) (42152531744725000000000) := by simp only [q11EdgeS005G034082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (42152531744725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (42152531744725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-66102006225569585428753 : Int) * 42152531744725000000000 = (-66102006225569585428753 : Int) * 42152531744725000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G034082P01U / q11EdgeS005G034082Y) = q11EdgeS005G034082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G034082P01LogK : Int := -2
def q11EdgeS005G034082P01LogDown : Rat := ((354703597689 : Rat) / 274877906944)
def q11EdgeS005G034082P01LogUp : Rat := ((1418814390757 : Rat) / 1099511627776)
def q11EdgeS005G034082P01LogY : Rat := ((79825690745 : Rat) / 629581504633)
theorem q11EdgeS005G034082P01LogK_exact : logRed q11EdgeS005G034082P01LogArgument = q11EdgeS005G034082P01LogK := by
  have hBridge1 : q11EdgeS005G034082P01LogArgument = N3.frac (6146311159535289082304850252535497738839135009) (19052359862897390557324675742920470651006250000) := by simp only [q11EdgeS005G034082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (19052359862897390557324675742920470651006250000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (8414109322165894728156240808648791245374053889 : Int) * 6146311159535289082304850252535497738839135009 + (-2714400441547899015288808885647701101761526162 : Int) * 19052359862897390557324675742920470651006250000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G034082P01LogArgument.num = (6146311159535289082304850252535497738839135009 : Int) ∧ q11EdgeS005G034082P01LogArgument.den = (19052359862897390557324675742920470651006250000 : Nat) := N3.canonical hInt2 (8414109322165894728156240808648791245374053889) (-2714400441547899015288808885647701101761526162) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 152 ≤ 6146311159535289082304850252535497738839135009 := by decide +kernel
  have hInt6 : (6146311159535289082304850252535497738839135009 : Nat) < 2 ^ (152 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 6146311159535289082304850252535497738839135009 = 152 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 153 ≤ 19052359862897390557324675742920470651006250000 := by decide +kernel
  have hInt9 : (19052359862897390557324675742920470651006250000 : Nat) < 2 ^ (153 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 19052359862897390557324675742920470651006250000 = 153 := N3.log2 hInt8 hInt9
  have hInt11 : (-1 : Int) < 0 := by decide +kernel
  have hInt12 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge13 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge13]
  have hBridge16 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge15
  have hBridge17 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge16.trans hBridge14
  have hInt18 : (19052359862897390557324675742920470651006250000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (9526179931448695278662337871460235325503125000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (6146311159535289082304850252535497738839135009 : Int) * 2 * (9526179931448695278662337871460235325503125000 : Int) = (6146311159535289082304850252535497738839135009 : Int) * 19052359862897390557324675742920470651006250000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G034082P01LogArgument / pow2z (-1 : Int)) = N3.frac (6146311159535289082304850252535497738839135009) (9526179931448695278662337871460235325503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (9526179931448695278662337871460235325503125000 : Int) := by decide +kernel
  have hInt41 : 0 < (3 : Int) := by decide +kernel
  have hInt42 : (6146311159535289082304850252535497738839135009 : Int) * 3 ≤ (4 : Int) * 9526179931448695278662337871460235325503125000 := by decide +kernel
  have hBridge43 : (q11EdgeS005G034082P01LogArgument / pow2z (-1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (9526179931448695278662337871460235325503125000 : Int) := by decide +kernel
  have hInt45 : 0 < (3 : Int) := by decide +kernel
  have hInt46 : (6146311159535289082304850252535497738839135009 : Int) * 3 < (2 : Int) * 9526179931448695278662337871460235325503125000 := by decide +kernel
  have hBridge47 : (q11EdgeS005G034082P01LogArgument / pow2z (-1 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge39] using N3.lt hInt44 hInt45 hInt46
  have hInt48 : (152 : Int) - 153 = -1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G034082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G034082P01LogArgument.den : Int) = -1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 6146311159535289082304850252535497738839135009 : Int) - (Nat.log2 19052359862897390557324675742920470651006250000 : Int)) = -1
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_lower q11EdgeS005G034082P01LogArgument (-1) he hBridge43 hBridge47
theorem q11EdgeS005G034082P01LogDown_exact : rdn (q11EdgeS005G034082P01LogArgument / pow2z q11EdgeS005G034082P01LogK) = q11EdgeS005G034082P01LogDown := by
  have hInt1 : (-2 : Int) < 0 := by decide +kernel
  have hInt2 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS005G034082P01LogK = pow2z (-2 : Int) := by simp only [q11EdgeS005G034082P01LogK]
  have hBridge9 : pow2z q11EdgeS005G034082P01LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G034082P01LogArgument = N3.frac (6146311159535289082304850252535497738839135009) (19052359862897390557324675742920470651006250000) := by simp only [q11EdgeS005G034082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (19052359862897390557324675742920470651006250000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4763089965724347639331168935730117662751562500 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (6146311159535289082304850252535497738839135009 : Int) * 4 * (4763089965724347639331168935730117662751562500 : Int) = (6146311159535289082304850252535497738839135009 : Int) * 19052359862897390557324675742920470651006250000 * (1 : Int) := by decide +kernel
  have hBridge16 : (q11EdgeS005G034082P01LogArgument / pow2z q11EdgeS005G034082P01LogK) = N3.frac (6146311159535289082304850252535497738839135009) (4763089965724347639331168935730117662751562500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (4763089965724347639331168935730117662751562500 : Nat) := by decide +kernel
  have hInt18 : (1418814390756 : Int) * 4763089965724347639331168935730117662751562500 ≤ (6146311159535289082304850252535497738839135009 : Int) * 1099511627776 := by decide +kernel
  have hInt19 : (6146311159535289082304850252535497738839135009 : Int) * 1099511627776 < ((1418814390756 : Int)+1) * 4763089965724347639331168935730117662751562500 := by decide +kernel
  have hBridge20 : (rdn (q11EdgeS005G034082P01LogArgument / pow2z q11EdgeS005G034082P01LogK)) = N3.frac (1418814390756) 1099511627776 := root129_rdn_cert (1418814390756 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G034082P01LogDown = N3.frac (354703597689) (274877906944) := by simp only [q11EdgeS005G034082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1418814390756 : Int) * 274877906944 = (354703597689 : Int) * 1099511627776 := by decide +kernel
  have hBridge25 : (rdn (q11EdgeS005G034082P01LogArgument / pow2z q11EdgeS005G034082P01LogK)) = q11EdgeS005G034082P01LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS005G034082P01LogUp_exact : rup (q11EdgeS005G034082P01LogArgument / pow2z q11EdgeS005G034082P01LogK) = q11EdgeS005G034082P01LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge8 : ((1 : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-2 : Int) < 0 := by decide +kernel
  have hInt10 : (-(-2 : Int)).toNat = 2 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 2 = 4 := by decide +kernel
  have hBridge12 : (2 : Rat) ^ 2 = 4 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-2 : Int) = ((1 : Rat) / (4 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS005G034082P01LogK = pow2z (-2 : Int) := by simp only [q11EdgeS005G034082P01LogK]
  have hBridge16 : pow2z q11EdgeS005G034082P01LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS005G034082P01LogArgument = N3.frac (6146311159535289082304850252535497738839135009) (19052359862897390557324675742920470651006250000) := by simp only [q11EdgeS005G034082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (19052359862897390557324675742920470651006250000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4763089965724347639331168935730117662751562500 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (6146311159535289082304850252535497738839135009 : Int) * 4 * (4763089965724347639331168935730117662751562500 : Int) = (6146311159535289082304850252535497738839135009 : Int) * 19052359862897390557324675742920470651006250000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G034082P01LogArgument / pow2z q11EdgeS005G034082P01LogK) = N3.frac (6146311159535289082304850252535497738839135009) (4763089965724347639331168935730117662751562500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (4763089965724347639331168935730117662751562500 : Nat) := by decide +kernel
  have hInt25 : ((1418814390757 : Int)-1) * 4763089965724347639331168935730117662751562500 < (6146311159535289082304850252535497738839135009 : Int) * 1099511627776 := by decide +kernel
  have hInt26 : (6146311159535289082304850252535497738839135009 : Int) * 1099511627776 ≤ (1418814390757 : Int) * 4763089965724347639331168935730117662751562500 := by decide +kernel
  have hBridge27 : (rup (q11EdgeS005G034082P01LogArgument / pow2z q11EdgeS005G034082P01LogK)) = N3.frac (1418814390757) 1099511627776 := root129_rup_cert (1418814390757 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS005G034082P01LogUp = N3.frac (1418814390757) (1099511627776) := by simp only [q11EdgeS005G034082P01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt29 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1418814390757 : Int) * 1099511627776 = (1418814390757 : Int) * 1099511627776 := by decide +kernel
  have hBridge32 : (rup (q11EdgeS005G034082P01LogArgument / pow2z q11EdgeS005G034082P01LogK)) = q11EdgeS005G034082P01LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS005G034082P01LogY_exact : logCoordinate q11EdgeS005G034082P01LogDown = q11EdgeS005G034082P01LogY := by
  have hBridge1 : q11EdgeS005G034082P01LogDown = N3.frac (354703597689) (274877906944) := by simp only [q11EdgeS005G034082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((354703597689 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (79825690745 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G034082P01LogDown - (1 : Rat)) = N3.frac (79825690745) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((354703597689 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (629581504633 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G034082P01LogDown + (1 : Rat)) = N3.frac (629581504633) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (629581504633 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (629581504633 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (79825690745 : Int) * 274877906944 * (629581504633 : Int) = (79825690745 : Int) * 274877906944 * (629581504633 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G034082P01LogDown - (1 : Rat)) / (q11EdgeS005G034082P01LogDown + (1 : Rat))) = N3.frac (79825690745) (629581504633) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G034082P01LogDown = ((q11EdgeS005G034082P01LogDown - (1 : Rat)) / (q11EdgeS005G034082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G034082P01LogDown = N3.frac (79825690745) (629581504633) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G034082P01LogY = N3.frac (79825690745) (629581504633) := by simp only [q11EdgeS005G034082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (629581504633 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (629581504633 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (79825690745 : Int) * 629581504633 = (79825690745 : Int) * 629581504633 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G034082P01LogDown = q11EdgeS005G034082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G034082P01LogH0 : Rat := ((6817049980730154407117494486456009823766614419902821549746564866007173381625934922320036475785941507419360867856071807932 : Rat) / 6780361453892778651731542907646037112183578770734060163850553481520621181087234712080511740279156969189648603548979597157)
def q11EdgeS005G034082P01LogH1 : Rat := ((5757645255550498210022026415683935082044138887244330567195314776928211528260588964967397265716231 : Rat) / 17106017970397728715220510193791155647165181650545757690417230036153960320226773821760655977245813)
def q11EdgeS005G034082P01LogH2 : Rat := ((43658219635772014742139425757184310576784117156151261454302124308891069792 : Rat) / 215781896579843688062102116647999892895453759735382240995386293927526674585)
def q11EdgeS005G034082P01LogH3 : Rat := ((15751074166410747359833880493742534386975907336079 : Rat) / 108878236822083163267942209477342853235642355637653)
def q11EdgeS005G034082P01LogH4 : Rat := ((4417450848861721613006804 : Rat) / 39240914226619267846004211)
def q11EdgeS005G034082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G034082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G034082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G034082P01LogP1 : Rat := ((6372140902916378655025 : Rat) / 396372870975952200464689)
def q11EdgeS005G034082P01LogP2 : Rat := ((40604179686619961423648850504485427957750625 : Rat) / 157111452845718850314490922766728503947535866721)
def q11EdgeS005G034082P01LogP3 : Rat := ((258735554210477401886913216622635647805744734680198800261853140625 : Rat) / 62274717627660516035238706103318872408500363559994874746143230570714769)
def q11EdgeS005G034082P01LogP4 : Rat := ((1648699408023321108684836943469768841023799902333680617074598757777295942570009687890625 : Rat) / 24684008615292537828601024810665448264307621429358957706229769171939336681423916048716675291841)
def q11EdgeS005G034082P01LogP5 : Rat := ((10505744934479424352595561606094678557241149640409094310780914932303830942352495945077800784534180966806640625 : Rat) / 9784071362038641633090249505982737535618439784609033425469774143608399972708852398384576825799649306189969124890302449)
def q11EdgeS005G034082P01LogP6 : Rat := ((66944087012602890407683009610624465831516248280247734052565415836407596422161067037027358494940104907574821627279567255176025390625 : Rat) / 3878140455604851410294628289682855993201649014942671397825094952084802895696387268418466312774505151849141947452744838691034626443087554723361)
theorem q11EdgeS005G034082P01LogH6_exact : hsum (q11EdgeS005G034082P01LogY ^ 2) 6 0 = q11EdgeS005G034082P01LogH6 := by
  have hBridge1 : q11EdgeS005G034082P01LogY = N3.frac (79825690745) (629581504633) := by simp only [q11EdgeS005G034082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (629581504633 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (629581504633 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (396372870975952200464689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (79825690745 : Int) * (79825690745 : Int) * (396372870975952200464689 : Int) = (6372140902916378655025 : Int) * 629581504633 * 629581504633 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082P01LogY * q11EdgeS005G034082P01LogY) = N3.frac (6372140902916378655025) (396372870975952200464689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P01LogY ^ 2) = (q11EdgeS005G034082P01LogY * q11EdgeS005G034082P01LogY) := pow_two q11EdgeS005G034082P01LogY
  have hBridge8 : (q11EdgeS005G034082P01LogY ^ 2) = N3.frac (6372140902916378655025) (396372870975952200464689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082P01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G034082P01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G034082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G034082P01LogH5_exact : hsum (q11EdgeS005G034082P01LogY ^ 2) 5 1 = q11EdgeS005G034082P01LogH5 := by
  have hBridge1 : q11EdgeS005G034082P01LogY = N3.frac (79825690745) (629581504633) := by simp only [q11EdgeS005G034082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (629581504633 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (629581504633 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (396372870975952200464689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (79825690745 : Int) * (79825690745 : Int) * (396372870975952200464689 : Int) = (6372140902916378655025 : Int) * 629581504633 * 629581504633 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082P01LogY * q11EdgeS005G034082P01LogY) = N3.frac (6372140902916378655025) (396372870975952200464689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P01LogY ^ 2) = (q11EdgeS005G034082P01LogY * q11EdgeS005G034082P01LogY) := pow_two q11EdgeS005G034082P01LogY
  have hBridge8 : (q11EdgeS005G034082P01LogY ^ 2) = N3.frac (6372140902916378655025) (396372870975952200464689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082P01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G034082P01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G034082P01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G034082P01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (396372870975952200464689 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (6372140902916378655025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 396372870975952200464689 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G034082P01LogY ^ 2) * q11EdgeS005G034082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G034082P01LogY ^ 2) * q11EdgeS005G034082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G034082P01LogY ^ 2) * q11EdgeS005G034082P01LogH6)) = q11EdgeS005G034082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G034082P01LogY ^ 2) 5 0 q11EdgeS005G034082P01LogH6 q11EdgeS005G034082P01LogH5 q11EdgeS005G034082P01LogH6_exact hBridge32
theorem q11EdgeS005G034082P01LogH4_exact : hsum (q11EdgeS005G034082P01LogY ^ 2) 4 2 = q11EdgeS005G034082P01LogH4 := by
  have hBridge1 : q11EdgeS005G034082P01LogY = N3.frac (79825690745) (629581504633) := by simp only [q11EdgeS005G034082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (629581504633 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (629581504633 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (396372870975952200464689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (79825690745 : Int) * (79825690745 : Int) * (396372870975952200464689 : Int) = (6372140902916378655025 : Int) * 629581504633 * 629581504633 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082P01LogY * q11EdgeS005G034082P01LogY) = N3.frac (6372140902916378655025) (396372870975952200464689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P01LogY ^ 2) = (q11EdgeS005G034082P01LogY * q11EdgeS005G034082P01LogY) := pow_two q11EdgeS005G034082P01LogY
  have hBridge8 : (q11EdgeS005G034082P01LogY ^ 2) = N3.frac (6372140902916378655025) (396372870975952200464689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082P01LogH4 = N3.frac (4417450848861721613006804) (39240914226619267846004211) := by simp only [q11EdgeS005G034082P01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G034082P01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G034082P01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (396372870975952200464689 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4360101580735474205111579 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (6372140902916378655025 : Int) * (1 : Int) * (4360101580735474205111579 : Int) = (6372140902916378655025 : Int) * 396372870975952200464689 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G034082P01LogY ^ 2) * q11EdgeS005G034082P01LogH5) = N3.frac (6372140902916378655025) (4360101580735474205111579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4360101580735474205111579 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (39240914226619267846004211 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4360101580735474205111579 + (6372140902916378655025 : Int) * 9) * (39240914226619267846004211 : Int) = (4417450848861721613006804 : Int) * 9 * 4360101580735474205111579 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G034082P01LogY ^ 2) * q11EdgeS005G034082P01LogH5)) = N3.frac (4417450848861721613006804) (39240914226619267846004211) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (39240914226619267846004211 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (39240914226619267846004211 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4417450848861721613006804 : Int) * 39240914226619267846004211 = (4417450848861721613006804 : Int) * 39240914226619267846004211 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G034082P01LogY ^ 2) * q11EdgeS005G034082P01LogH5)) = q11EdgeS005G034082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G034082P01LogY ^ 2) 4 1 q11EdgeS005G034082P01LogH5 q11EdgeS005G034082P01LogH4 q11EdgeS005G034082P01LogH5_exact hBridge32
theorem q11EdgeS005G034082P01LogH3_exact : hsum (q11EdgeS005G034082P01LogY ^ 2) 3 3 = q11EdgeS005G034082P01LogH3 := by
  have hBridge1 : q11EdgeS005G034082P01LogY = N3.frac (79825690745) (629581504633) := by simp only [q11EdgeS005G034082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (629581504633 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (629581504633 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (396372870975952200464689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (79825690745 : Int) * (79825690745 : Int) * (396372870975952200464689 : Int) = (6372140902916378655025 : Int) * 629581504633 * 629581504633 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082P01LogY * q11EdgeS005G034082P01LogY) = N3.frac (6372140902916378655025) (396372870975952200464689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P01LogY ^ 2) = (q11EdgeS005G034082P01LogY * q11EdgeS005G034082P01LogY) := pow_two q11EdgeS005G034082P01LogY
  have hBridge8 : (q11EdgeS005G034082P01LogY ^ 2) = N3.frac (6372140902916378655025) (396372870975952200464689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082P01LogH3 = N3.frac (15751074166410747359833880493742534386975907336079) (108878236822083163267942209477342853235642355637653) := by simp only [q11EdgeS005G034082P01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G034082P01LogH4 = N3.frac (4417450848861721613006804) (39240914226619267846004211) := by simp only [q11EdgeS005G034082P01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (396372870975952200464689 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (39240914226619267846004211 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (15554033831726166181134601353906121890806050805379 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (6372140902916378655025 : Int) * (4417450848861721613006804 : Int) * (15554033831726166181134601353906121890806050805379 : Int) = (28148619240654454099897019976630356595693790100 : Int) * 396372870975952200464689 * 39240914226619267846004211 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G034082P01LogY ^ 2) * q11EdgeS005G034082P01LogH4) = N3.frac (28148619240654454099897019976630356595693790100) (15554033831726166181134601353906121890806050805379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (15554033831726166181134601353906121890806050805379 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (108878236822083163267942209477342853235642355637653 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 15554033831726166181134601353906121890806050805379 + (28148619240654454099897019976630356595693790100 : Int) * 7) * (108878236822083163267942209477342853235642355637653 : Int) = (15751074166410747359833880493742534386975907336079 : Int) * 7 * 15554033831726166181134601353906121890806050805379 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G034082P01LogY ^ 2) * q11EdgeS005G034082P01LogH4)) = N3.frac (15751074166410747359833880493742534386975907336079) (108878236822083163267942209477342853235642355637653) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (108878236822083163267942209477342853235642355637653 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (108878236822083163267942209477342853235642355637653 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (15751074166410747359833880493742534386975907336079 : Int) * 108878236822083163267942209477342853235642355637653 = (15751074166410747359833880493742534386975907336079 : Int) * 108878236822083163267942209477342853235642355637653 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G034082P01LogY ^ 2) * q11EdgeS005G034082P01LogH4)) = q11EdgeS005G034082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G034082P01LogY ^ 2) 3 2 q11EdgeS005G034082P01LogH4 q11EdgeS005G034082P01LogH3 q11EdgeS005G034082P01LogH4_exact hBridge32
theorem q11EdgeS005G034082P01LogH2_exact : hsum (q11EdgeS005G034082P01LogY ^ 2) 2 4 = q11EdgeS005G034082P01LogH2 := by
  have hBridge1 : q11EdgeS005G034082P01LogY = N3.frac (79825690745) (629581504633) := by simp only [q11EdgeS005G034082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (629581504633 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (629581504633 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (396372870975952200464689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (79825690745 : Int) * (79825690745 : Int) * (396372870975952200464689 : Int) = (6372140902916378655025 : Int) * 629581504633 * 629581504633 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082P01LogY * q11EdgeS005G034082P01LogY) = N3.frac (6372140902916378655025) (396372870975952200464689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P01LogY ^ 2) = (q11EdgeS005G034082P01LogY * q11EdgeS005G034082P01LogY) := pow_two q11EdgeS005G034082P01LogY
  have hBridge8 : (q11EdgeS005G034082P01LogY ^ 2) = N3.frac (6372140902916378655025) (396372870975952200464689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082P01LogH2 = N3.frac (43658219635772014742139425757184310576784117156151261454302124308891069792) (215781896579843688062102116647999892895453759735382240995386293927526674585) := by simp only [q11EdgeS005G034082P01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G034082P01LogH3 = N3.frac (15751074166410747359833880493742534386975907336079) (108878236822083163267942209477342853235642355637653) := by simp only [q11EdgeS005G034082P01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (396372870975952200464689 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (108878236822083163267942209477342853235642355637653 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (43156379315968737612420423329599978579090751947076448199077258785505334917 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (6372140902916378655025 : Int) * (15751074166410747359833880493742534386975907336079 : Int) * (43156379315968737612420423329599978579090751947076448199077258785505334917 : Int) = (100368063960655425943800485516866399538673041814962651044973104677146975 : Int) * 396372870975952200464689 * 108878236822083163267942209477342853235642355637653 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G034082P01LogY ^ 2) * q11EdgeS005G034082P01LogH3) = N3.frac (100368063960655425943800485516866399538673041814962651044973104677146975) (43156379315968737612420423329599978579090751947076448199077258785505334917) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (43156379315968737612420423329599978579090751947076448199077258785505334917 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (215781896579843688062102116647999892895453759735382240995386293927526674585 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 43156379315968737612420423329599978579090751947076448199077258785505334917 + (100368063960655425943800485516866399538673041814962651044973104677146975 : Int) * 5) * (215781896579843688062102116647999892895453759735382240995386293927526674585 : Int) = (43658219635772014742139425757184310576784117156151261454302124308891069792 : Int) * 5 * 43156379315968737612420423329599978579090751947076448199077258785505334917 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G034082P01LogY ^ 2) * q11EdgeS005G034082P01LogH3)) = N3.frac (43658219635772014742139425757184310576784117156151261454302124308891069792) (215781896579843688062102116647999892895453759735382240995386293927526674585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (215781896579843688062102116647999892895453759735382240995386293927526674585 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (215781896579843688062102116647999892895453759735382240995386293927526674585 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (43658219635772014742139425757184310576784117156151261454302124308891069792 : Int) * 215781896579843688062102116647999892895453759735382240995386293927526674585 = (43658219635772014742139425757184310576784117156151261454302124308891069792 : Int) * 215781896579843688062102116647999892895453759735382240995386293927526674585 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G034082P01LogY ^ 2) * q11EdgeS005G034082P01LogH3)) = q11EdgeS005G034082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G034082P01LogY ^ 2) 2 3 q11EdgeS005G034082P01LogH3 q11EdgeS005G034082P01LogH2 q11EdgeS005G034082P01LogH3_exact hBridge32
theorem q11EdgeS005G034082P01LogH1_exact : hsum (q11EdgeS005G034082P01LogY ^ 2) 1 5 = q11EdgeS005G034082P01LogH1 := by
  have hBridge1 : q11EdgeS005G034082P01LogY = N3.frac (79825690745) (629581504633) := by simp only [q11EdgeS005G034082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (629581504633 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (629581504633 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (396372870975952200464689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (79825690745 : Int) * (79825690745 : Int) * (396372870975952200464689 : Int) = (6372140902916378655025 : Int) * 629581504633 * 629581504633 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082P01LogY * q11EdgeS005G034082P01LogY) = N3.frac (6372140902916378655025) (396372870975952200464689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P01LogY ^ 2) = (q11EdgeS005G034082P01LogY * q11EdgeS005G034082P01LogY) := pow_two q11EdgeS005G034082P01LogY
  have hBridge8 : (q11EdgeS005G034082P01LogY ^ 2) = N3.frac (6372140902916378655025) (396372870975952200464689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082P01LogH1 = N3.frac (5757645255550498210022026415683935082044138887244330567195314776928211528260588964967397265716231) (17106017970397728715220510193791155647165181650545757690417230036153960320226773821760655977245813) := by simp only [q11EdgeS005G034082P01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G034082P01LogH2 = N3.frac (43658219635772014742139425757184310576784117156151261454302124308891069792) (215781896579843688062102116647999892895453759735382240995386293927526674585) := by simp only [q11EdgeS005G034082P01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (396372870975952200464689 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (215781896579843688062102116647999892895453759735382240995386293927526674585 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (17106017970397728715220510193791155647165181650545757690417230036153960320226773821760655977245813 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (6372140902916378655025 : Int) * (43658219635772014742139425757184310576784117156151261454302124308891069792 : Int) * (17106017970397728715220510193791155647165181650545757690417230036153960320226773821760655977245813 : Int) = (55639265417921971615189684420216532989078337062411337056238098210224754851664357713845273300960 : Int) * 396372870975952200464689 * 215781896579843688062102116647999892895453759735382240995386293927526674585 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G034082P01LogY ^ 2) * q11EdgeS005G034082P01LogH2) = N3.frac (55639265417921971615189684420216532989078337062411337056238098210224754851664357713845273300960) (17106017970397728715220510193791155647165181650545757690417230036153960320226773821760655977245813) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (17106017970397728715220510193791155647165181650545757690417230036153960320226773821760655977245813 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (17106017970397728715220510193791155647165181650545757690417230036153960320226773821760655977245813 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 17106017970397728715220510193791155647165181650545757690417230036153960320226773821760655977245813 + (55639265417921971615189684420216532989078337062411337056238098210224754851664357713845273300960 : Int) * 3) * (17106017970397728715220510193791155647165181650545757690417230036153960320226773821760655977245813 : Int) = (5757645255550498210022026415683935082044138887244330567195314776928211528260588964967397265716231 : Int) * 3 * 17106017970397728715220510193791155647165181650545757690417230036153960320226773821760655977245813 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G034082P01LogY ^ 2) * q11EdgeS005G034082P01LogH2)) = N3.frac (5757645255550498210022026415683935082044138887244330567195314776928211528260588964967397265716231) (17106017970397728715220510193791155647165181650545757690417230036153960320226773821760655977245813) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17106017970397728715220510193791155647165181650545757690417230036153960320226773821760655977245813 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (17106017970397728715220510193791155647165181650545757690417230036153960320226773821760655977245813 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5757645255550498210022026415683935082044138887244330567195314776928211528260588964967397265716231 : Int) * 17106017970397728715220510193791155647165181650545757690417230036153960320226773821760655977245813 = (5757645255550498210022026415683935082044138887244330567195314776928211528260588964967397265716231 : Int) * 17106017970397728715220510193791155647165181650545757690417230036153960320226773821760655977245813 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G034082P01LogY ^ 2) * q11EdgeS005G034082P01LogH2)) = q11EdgeS005G034082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G034082P01LogY ^ 2) 1 4 q11EdgeS005G034082P01LogH2 q11EdgeS005G034082P01LogH1 q11EdgeS005G034082P01LogH2_exact hBridge32
theorem q11EdgeS005G034082P01LogH0_exact : hsum (q11EdgeS005G034082P01LogY ^ 2) 0 6 = q11EdgeS005G034082P01LogH0 := by
  have hBridge1 : q11EdgeS005G034082P01LogY = N3.frac (79825690745) (629581504633) := by simp only [q11EdgeS005G034082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (629581504633 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (629581504633 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (396372870975952200464689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (79825690745 : Int) * (79825690745 : Int) * (396372870975952200464689 : Int) = (6372140902916378655025 : Int) * 629581504633 * 629581504633 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082P01LogY * q11EdgeS005G034082P01LogY) = N3.frac (6372140902916378655025) (396372870975952200464689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P01LogY ^ 2) = (q11EdgeS005G034082P01LogY * q11EdgeS005G034082P01LogY) := pow_two q11EdgeS005G034082P01LogY
  have hBridge8 : (q11EdgeS005G034082P01LogY ^ 2) = N3.frac (6372140902916378655025) (396372870975952200464689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082P01LogH0 = N3.frac (6817049980730154407117494486456009823766614419902821549746564866007173381625934922320036475785941507419360867856071807932) (6780361453892778651731542907646037112183578770734060163850553481520621181087234712080511740279156969189648603548979597157) := by simp only [q11EdgeS005G034082P01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G034082P01LogH1 = N3.frac (5757645255550498210022026415683935082044138887244330567195314776928211528260588964967397265716231) (17106017970397728715220510193791155647165181650545757690417230036153960320226773821760655977245813) := by simp only [q11EdgeS005G034082P01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (396372870975952200464689 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (17106017970397728715220510193791155647165181650545757690417230036153960320226773821760655977245813 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (6780361453892778651731542907646037112183578770734060163850553481520621181087234712080511740279156969189648603548979597157 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (6372140902916378655025 : Int) * (5757645255550498210022026415683935082044138887244330567195314776928211528260588964967397265716231 : Int) * (6780361453892778651731542907646037112183578770734060163850553481520621181087234712080511740279156969189648603548979597157 : Int) = (36688526837375755385951578809972711583035649168761385896011384486552200538700210239524735506784538229712264307092210775 : Int) * 396372870975952200464689 * 17106017970397728715220510193791155647165181650545757690417230036153960320226773821760655977245813 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G034082P01LogY ^ 2) * q11EdgeS005G034082P01LogH1) = N3.frac (36688526837375755385951578809972711583035649168761385896011384486552200538700210239524735506784538229712264307092210775) (6780361453892778651731542907646037112183578770734060163850553481520621181087234712080511740279156969189648603548979597157) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (6780361453892778651731542907646037112183578770734060163850553481520621181087234712080511740279156969189648603548979597157 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (6780361453892778651731542907646037112183578770734060163850553481520621181087234712080511740279156969189648603548979597157 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 6780361453892778651731542907646037112183578770734060163850553481520621181087234712080511740279156969189648603548979597157 + (36688526837375755385951578809972711583035649168761385896011384486552200538700210239524735506784538229712264307092210775 : Int) * 1) * (6780361453892778651731542907646037112183578770734060163850553481520621181087234712080511740279156969189648603548979597157 : Int) = (6817049980730154407117494486456009823766614419902821549746564866007173381625934922320036475785941507419360867856071807932 : Int) * 1 * 6780361453892778651731542907646037112183578770734060163850553481520621181087234712080511740279156969189648603548979597157 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G034082P01LogY ^ 2) * q11EdgeS005G034082P01LogH1)) = N3.frac (6817049980730154407117494486456009823766614419902821549746564866007173381625934922320036475785941507419360867856071807932) (6780361453892778651731542907646037112183578770734060163850553481520621181087234712080511740279156969189648603548979597157) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6780361453892778651731542907646037112183578770734060163850553481520621181087234712080511740279156969189648603548979597157 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (6780361453892778651731542907646037112183578770734060163850553481520621181087234712080511740279156969189648603548979597157 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (6817049980730154407117494486456009823766614419902821549746564866007173381625934922320036475785941507419360867856071807932 : Int) * 6780361453892778651731542907646037112183578770734060163850553481520621181087234712080511740279156969189648603548979597157 = (6817049980730154407117494486456009823766614419902821549746564866007173381625934922320036475785941507419360867856071807932 : Int) * 6780361453892778651731542907646037112183578770734060163850553481520621181087234712080511740279156969189648603548979597157 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G034082P01LogY ^ 2) * q11EdgeS005G034082P01LogH1)) = q11EdgeS005G034082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G034082P01LogY ^ 2) 0 5 q11EdgeS005G034082P01LogH1 q11EdgeS005G034082P01LogH0 q11EdgeS005G034082P01LogH1_exact hBridge32
theorem q11EdgeS005G034082P01LogP0_exact : (q11EdgeS005G034082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G034082P01LogP0 := by
  have hBridge1 : q11EdgeS005G034082P01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G034082P01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G034082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G034082P01LogP1_exact : (q11EdgeS005G034082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G034082P01LogP1 := by
  have hBridge1 : q11EdgeS005G034082P01LogP1 = N3.frac (6372140902916378655025) (396372870975952200464689) := by simp only [q11EdgeS005G034082P01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082P01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G034082P01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082P01LogY = N3.frac (79825690745) (629581504633) := by simp only [q11EdgeS005G034082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (629581504633 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (629581504633 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (396372870975952200464689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (79825690745 : Int) * (79825690745 : Int) * (396372870975952200464689 : Int) = (6372140902916378655025 : Int) * 629581504633 * 629581504633 := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082P01LogY * q11EdgeS005G034082P01LogY) = N3.frac (6372140902916378655025) (396372870975952200464689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P01LogY ^ 2) = (q11EdgeS005G034082P01LogY * q11EdgeS005G034082P01LogY) := pow_two q11EdgeS005G034082P01LogY
  have hBridge10 : (q11EdgeS005G034082P01LogY ^ 2) = N3.frac (6372140902916378655025) (396372870975952200464689) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (396372870975952200464689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (396372870975952200464689 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (6372140902916378655025 : Int) * (396372870975952200464689 : Int) = (6372140902916378655025 : Int) * 1 * 396372870975952200464689 := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082P01LogP0 * (q11EdgeS005G034082P01LogY ^ 2)) = N3.frac (6372140902916378655025) (396372870975952200464689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (396372870975952200464689 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (396372870975952200464689 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6372140902916378655025 : Int) * 396372870975952200464689 = (6372140902916378655025 : Int) * 396372870975952200464689 := by decide +kernel
  have hBridge19 : (q11EdgeS005G034082P01LogP0 * (q11EdgeS005G034082P01LogY ^ 2)) = q11EdgeS005G034082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P01LogY ^ 2) 0 q11EdgeS005G034082P01LogP0 q11EdgeS005G034082P01LogP1 q11EdgeS005G034082P01LogP0_exact hBridge19
theorem q11EdgeS005G034082P01LogP2_exact : (q11EdgeS005G034082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G034082P01LogP2 := by
  have hBridge1 : q11EdgeS005G034082P01LogP2 = N3.frac (40604179686619961423648850504485427957750625) (157111452845718850314490922766728503947535866721) := by simp only [q11EdgeS005G034082P01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082P01LogP1 = N3.frac (6372140902916378655025) (396372870975952200464689) := by simp only [q11EdgeS005G034082P01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082P01LogY = N3.frac (79825690745) (629581504633) := by simp only [q11EdgeS005G034082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (629581504633 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (629581504633 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (396372870975952200464689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (79825690745 : Int) * (79825690745 : Int) * (396372870975952200464689 : Int) = (6372140902916378655025 : Int) * 629581504633 * 629581504633 := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082P01LogY * q11EdgeS005G034082P01LogY) = N3.frac (6372140902916378655025) (396372870975952200464689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P01LogY ^ 2) = (q11EdgeS005G034082P01LogY * q11EdgeS005G034082P01LogY) := pow_two q11EdgeS005G034082P01LogY
  have hBridge10 : (q11EdgeS005G034082P01LogY ^ 2) = N3.frac (6372140902916378655025) (396372870975952200464689) := hBridge9.trans hBridge8
  have hInt11 : (396372870975952200464689 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (396372870975952200464689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (157111452845718850314490922766728503947535866721 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6372140902916378655025 : Int) * (6372140902916378655025 : Int) * (157111452845718850314490922766728503947535866721 : Int) = (40604179686619961423648850504485427957750625 : Int) * 396372870975952200464689 * 396372870975952200464689 := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082P01LogP1 * (q11EdgeS005G034082P01LogY ^ 2)) = N3.frac (40604179686619961423648850504485427957750625) (157111452845718850314490922766728503947535866721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (157111452845718850314490922766728503947535866721 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (157111452845718850314490922766728503947535866721 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (40604179686619961423648850504485427957750625 : Int) * 157111452845718850314490922766728503947535866721 = (40604179686619961423648850504485427957750625 : Int) * 157111452845718850314490922766728503947535866721 := by decide +kernel
  have hBridge19 : (q11EdgeS005G034082P01LogP1 * (q11EdgeS005G034082P01LogY ^ 2)) = q11EdgeS005G034082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P01LogY ^ 2) 1 q11EdgeS005G034082P01LogP1 q11EdgeS005G034082P01LogP2 q11EdgeS005G034082P01LogP1_exact hBridge19
theorem q11EdgeS005G034082P01LogP3_exact : (q11EdgeS005G034082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G034082P01LogP3 := by
  have hBridge1 : q11EdgeS005G034082P01LogP3 = N3.frac (258735554210477401886913216622635647805744734680198800261853140625) (62274717627660516035238706103318872408500363559994874746143230570714769) := by simp only [q11EdgeS005G034082P01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082P01LogP2 = N3.frac (40604179686619961423648850504485427957750625) (157111452845718850314490922766728503947535866721) := by simp only [q11EdgeS005G034082P01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082P01LogY = N3.frac (79825690745) (629581504633) := by simp only [q11EdgeS005G034082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (629581504633 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (629581504633 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (396372870975952200464689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (79825690745 : Int) * (79825690745 : Int) * (396372870975952200464689 : Int) = (6372140902916378655025 : Int) * 629581504633 * 629581504633 := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082P01LogY * q11EdgeS005G034082P01LogY) = N3.frac (6372140902916378655025) (396372870975952200464689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P01LogY ^ 2) = (q11EdgeS005G034082P01LogY * q11EdgeS005G034082P01LogY) := pow_two q11EdgeS005G034082P01LogY
  have hBridge10 : (q11EdgeS005G034082P01LogY ^ 2) = N3.frac (6372140902916378655025) (396372870975952200464689) := hBridge9.trans hBridge8
  have hInt11 : (157111452845718850314490922766728503947535866721 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (396372870975952200464689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (62274717627660516035238706103318872408500363559994874746143230570714769 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (40604179686619961423648850504485427957750625 : Int) * (6372140902916378655025 : Int) * (62274717627660516035238706103318872408500363559994874746143230570714769 : Int) = (258735554210477401886913216622635647805744734680198800261853140625 : Int) * 157111452845718850314490922766728503947535866721 * 396372870975952200464689 := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082P01LogP2 * (q11EdgeS005G034082P01LogY ^ 2)) = N3.frac (258735554210477401886913216622635647805744734680198800261853140625) (62274717627660516035238706103318872408500363559994874746143230570714769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (62274717627660516035238706103318872408500363559994874746143230570714769 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (62274717627660516035238706103318872408500363559994874746143230570714769 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (258735554210477401886913216622635647805744734680198800261853140625 : Int) * 62274717627660516035238706103318872408500363559994874746143230570714769 = (258735554210477401886913216622635647805744734680198800261853140625 : Int) * 62274717627660516035238706103318872408500363559994874746143230570714769 := by decide +kernel
  have hBridge19 : (q11EdgeS005G034082P01LogP2 * (q11EdgeS005G034082P01LogY ^ 2)) = q11EdgeS005G034082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P01LogY ^ 2) 2 q11EdgeS005G034082P01LogP2 q11EdgeS005G034082P01LogP3 q11EdgeS005G034082P01LogP2_exact hBridge19
theorem q11EdgeS005G034082P01LogP4_exact : (q11EdgeS005G034082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G034082P01LogP4 := by
  have hBridge1 : q11EdgeS005G034082P01LogP4 = N3.frac (1648699408023321108684836943469768841023799902333680617074598757777295942570009687890625) (24684008615292537828601024810665448264307621429358957706229769171939336681423916048716675291841) := by simp only [q11EdgeS005G034082P01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082P01LogP3 = N3.frac (258735554210477401886913216622635647805744734680198800261853140625) (62274717627660516035238706103318872408500363559994874746143230570714769) := by simp only [q11EdgeS005G034082P01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082P01LogY = N3.frac (79825690745) (629581504633) := by simp only [q11EdgeS005G034082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (629581504633 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (629581504633 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (396372870975952200464689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (79825690745 : Int) * (79825690745 : Int) * (396372870975952200464689 : Int) = (6372140902916378655025 : Int) * 629581504633 * 629581504633 := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082P01LogY * q11EdgeS005G034082P01LogY) = N3.frac (6372140902916378655025) (396372870975952200464689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P01LogY ^ 2) = (q11EdgeS005G034082P01LogY * q11EdgeS005G034082P01LogY) := pow_two q11EdgeS005G034082P01LogY
  have hBridge10 : (q11EdgeS005G034082P01LogY ^ 2) = N3.frac (6372140902916378655025) (396372870975952200464689) := hBridge9.trans hBridge8
  have hInt11 : (62274717627660516035238706103318872408500363559994874746143230570714769 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (396372870975952200464689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (24684008615292537828601024810665448264307621429358957706229769171939336681423916048716675291841 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (258735554210477401886913216622635647805744734680198800261853140625 : Int) * (6372140902916378655025 : Int) * (24684008615292537828601024810665448264307621429358957706229769171939336681423916048716675291841 : Int) = (1648699408023321108684836943469768841023799902333680617074598757777295942570009687890625 : Int) * 62274717627660516035238706103318872408500363559994874746143230570714769 * 396372870975952200464689 := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082P01LogP3 * (q11EdgeS005G034082P01LogY ^ 2)) = N3.frac (1648699408023321108684836943469768841023799902333680617074598757777295942570009687890625) (24684008615292537828601024810665448264307621429358957706229769171939336681423916048716675291841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24684008615292537828601024810665448264307621429358957706229769171939336681423916048716675291841 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (24684008615292537828601024810665448264307621429358957706229769171939336681423916048716675291841 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1648699408023321108684836943469768841023799902333680617074598757777295942570009687890625 : Int) * 24684008615292537828601024810665448264307621429358957706229769171939336681423916048716675291841 = (1648699408023321108684836943469768841023799902333680617074598757777295942570009687890625 : Int) * 24684008615292537828601024810665448264307621429358957706229769171939336681423916048716675291841 := by decide +kernel
  have hBridge19 : (q11EdgeS005G034082P01LogP3 * (q11EdgeS005G034082P01LogY ^ 2)) = q11EdgeS005G034082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P01LogY ^ 2) 3 q11EdgeS005G034082P01LogP3 q11EdgeS005G034082P01LogP4 q11EdgeS005G034082P01LogP3_exact hBridge19
theorem q11EdgeS005G034082P01LogP5_exact : (q11EdgeS005G034082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G034082P01LogP5 := by
  have hBridge1 : q11EdgeS005G034082P01LogP5 = N3.frac (10505744934479424352595561606094678557241149640409094310780914932303830942352495945077800784534180966806640625) (9784071362038641633090249505982737535618439784609033425469774143608399972708852398384576825799649306189969124890302449) := by simp only [q11EdgeS005G034082P01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082P01LogP4 = N3.frac (1648699408023321108684836943469768841023799902333680617074598757777295942570009687890625) (24684008615292537828601024810665448264307621429358957706229769171939336681423916048716675291841) := by simp only [q11EdgeS005G034082P01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082P01LogY = N3.frac (79825690745) (629581504633) := by simp only [q11EdgeS005G034082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (629581504633 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (629581504633 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (396372870975952200464689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (79825690745 : Int) * (79825690745 : Int) * (396372870975952200464689 : Int) = (6372140902916378655025 : Int) * 629581504633 * 629581504633 := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082P01LogY * q11EdgeS005G034082P01LogY) = N3.frac (6372140902916378655025) (396372870975952200464689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P01LogY ^ 2) = (q11EdgeS005G034082P01LogY * q11EdgeS005G034082P01LogY) := pow_two q11EdgeS005G034082P01LogY
  have hBridge10 : (q11EdgeS005G034082P01LogY ^ 2) = N3.frac (6372140902916378655025) (396372870975952200464689) := hBridge9.trans hBridge8
  have hInt11 : (24684008615292537828601024810665448264307621429358957706229769171939336681423916048716675291841 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (396372870975952200464689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (9784071362038641633090249505982737535618439784609033425469774143608399972708852398384576825799649306189969124890302449 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1648699408023321108684836943469768841023799902333680617074598757777295942570009687890625 : Int) * (6372140902916378655025 : Int) * (9784071362038641633090249505982737535618439784609033425469774143608399972708852398384576825799649306189969124890302449 : Int) = (10505744934479424352595561606094678557241149640409094310780914932303830942352495945077800784534180966806640625 : Int) * 24684008615292537828601024810665448264307621429358957706229769171939336681423916048716675291841 * 396372870975952200464689 := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082P01LogP4 * (q11EdgeS005G034082P01LogY ^ 2)) = N3.frac (10505744934479424352595561606094678557241149640409094310780914932303830942352495945077800784534180966806640625) (9784071362038641633090249505982737535618439784609033425469774143608399972708852398384576825799649306189969124890302449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9784071362038641633090249505982737535618439784609033425469774143608399972708852398384576825799649306189969124890302449 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (9784071362038641633090249505982737535618439784609033425469774143608399972708852398384576825799649306189969124890302449 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (10505744934479424352595561606094678557241149640409094310780914932303830942352495945077800784534180966806640625 : Int) * 9784071362038641633090249505982737535618439784609033425469774143608399972708852398384576825799649306189969124890302449 = (10505744934479424352595561606094678557241149640409094310780914932303830942352495945077800784534180966806640625 : Int) * 9784071362038641633090249505982737535618439784609033425469774143608399972708852398384576825799649306189969124890302449 := by decide +kernel
  have hBridge19 : (q11EdgeS005G034082P01LogP4 * (q11EdgeS005G034082P01LogY ^ 2)) = q11EdgeS005G034082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P01LogY ^ 2) 4 q11EdgeS005G034082P01LogP4 q11EdgeS005G034082P01LogP5 q11EdgeS005G034082P01LogP4_exact hBridge19
theorem q11EdgeS005G034082P01LogP6_exact : (q11EdgeS005G034082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G034082P01LogP6 := by
  have hBridge1 : q11EdgeS005G034082P01LogP6 = N3.frac (66944087012602890407683009610624465831516248280247734052565415836407596422161067037027358494940104907574821627279567255176025390625) (3878140455604851410294628289682855993201649014942671397825094952084802895696387268418466312774505151849141947452744838691034626443087554723361) := by simp only [q11EdgeS005G034082P01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082P01LogP5 = N3.frac (10505744934479424352595561606094678557241149640409094310780914932303830942352495945077800784534180966806640625) (9784071362038641633090249505982737535618439784609033425469774143608399972708852398384576825799649306189969124890302449) := by simp only [q11EdgeS005G034082P01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082P01LogY = N3.frac (79825690745) (629581504633) := by simp only [q11EdgeS005G034082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (629581504633 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (629581504633 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (396372870975952200464689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (79825690745 : Int) * (79825690745 : Int) * (396372870975952200464689 : Int) = (6372140902916378655025 : Int) * 629581504633 * 629581504633 := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082P01LogY * q11EdgeS005G034082P01LogY) = N3.frac (6372140902916378655025) (396372870975952200464689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P01LogY ^ 2) = (q11EdgeS005G034082P01LogY * q11EdgeS005G034082P01LogY) := pow_two q11EdgeS005G034082P01LogY
  have hBridge10 : (q11EdgeS005G034082P01LogY ^ 2) = N3.frac (6372140902916378655025) (396372870975952200464689) := hBridge9.trans hBridge8
  have hInt11 : (9784071362038641633090249505982737535618439784609033425469774143608399972708852398384576825799649306189969124890302449 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (396372870975952200464689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3878140455604851410294628289682855993201649014942671397825094952084802895696387268418466312774505151849141947452744838691034626443087554723361 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (10505744934479424352595561606094678557241149640409094310780914932303830942352495945077800784534180966806640625 : Int) * (6372140902916378655025 : Int) * (3878140455604851410294628289682855993201649014942671397825094952084802895696387268418466312774505151849141947452744838691034626443087554723361 : Int) = (66944087012602890407683009610624465831516248280247734052565415836407596422161067037027358494940104907574821627279567255176025390625 : Int) * 9784071362038641633090249505982737535618439784609033425469774143608399972708852398384576825799649306189969124890302449 * 396372870975952200464689 := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082P01LogP5 * (q11EdgeS005G034082P01LogY ^ 2)) = N3.frac (66944087012602890407683009610624465831516248280247734052565415836407596422161067037027358494940104907574821627279567255176025390625) (3878140455604851410294628289682855993201649014942671397825094952084802895696387268418466312774505151849141947452744838691034626443087554723361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3878140455604851410294628289682855993201649014942671397825094952084802895696387268418466312774505151849141947452744838691034626443087554723361 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3878140455604851410294628289682855993201649014942671397825094952084802895696387268418466312774505151849141947452744838691034626443087554723361 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (66944087012602890407683009610624465831516248280247734052565415836407596422161067037027358494940104907574821627279567255176025390625 : Int) * 3878140455604851410294628289682855993201649014942671397825094952084802895696387268418466312774505151849141947452744838691034626443087554723361 = (66944087012602890407683009610624465831516248280247734052565415836407596422161067037027358494940104907574821627279567255176025390625 : Int) * 3878140455604851410294628289682855993201649014942671397825094952084802895696387268418466312774505151849141947452744838691034626443087554723361 := by decide +kernel
  have hBridge19 : (q11EdgeS005G034082P01LogP5 * (q11EdgeS005G034082P01LogY ^ 2)) = q11EdgeS005G034082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P01LogY ^ 2) 5 q11EdgeS005G034082P01LogP5 q11EdgeS005G034082P01LogP6 q11EdgeS005G034082P01LogP5_exact hBridge19
def q11EdgeS005G034082P01LogPositive : QI := ⟨((-1243920254419 : Rat) / 1099511627776), ((-1243920254407 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G034082P01LogPositive_exact : logPos q11EdgeS005G034082P01LogArgument q11EdgeS005G034082P01LogK = q11EdgeS005G034082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G034082P01LogArgument q11EdgeS005G034082P01LogK q11EdgeS005G034082P01LogDown q11EdgeS005G034082P01LogUp q11EdgeS005G034082P01LogY q11EdgeS005G034082P01LogH0 q11EdgeS005G034082P01LogP6 q11EdgeS005G034082P01LogPositive
    q11EdgeS005G034082P01LogDown_exact q11EdgeS005G034082P01LogUp_exact q11EdgeS005G034082P01LogY_exact q11EdgeS005G034082P01LogH0_exact q11EdgeS005G034082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G034082P01LogDown = N3.frac (354703597689) (274877906944) := by simp only [q11EdgeS005G034082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G034082P01LogUp = N3.frac (1418814390757) (1099511627776) := by simp only [q11EdgeS005G034082P01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G034082P01LogY = N3.frac (79825690745) (629581504633) := by simp only [q11EdgeS005G034082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G034082P01LogH0 = N3.frac (6817049980730154407117494486456009823766614419902821549746564866007173381625934922320036475785941507419360867856071807932) (6780361453892778651731542907646037112183578770734060163850553481520621181087234712080511740279156969189648603548979597157) := by simp only [q11EdgeS005G034082P01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G034082P01LogP6 = N3.frac (66944087012602890407683009610624465831516248280247734052565415836407596422161067037027358494940104907574821627279567255176025390625) (3878140455604851410294628289682855993201649014942671397825094952084802895696387268418466312774505151849141947452744838691034626443087554723361) := by simp only [q11EdgeS005G034082P01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 274877906944 < (354703597689 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G034082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (629581504633 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 629581504633 ≤ (79825690745 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G034082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (629581504633 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6780361453892778651731542907646037112183578770734060163850553481520621181087234712080511740279156969189648603548979597157 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4268790166097411038610365874582391805268295738593426143858177975845589244005710792860875123281572956111206990550913878489922269128381 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (79825690745 : Int) * (6817049980730154407117494486456009823766614419902821549746564866007173381625934922320036475785941507419360867856071807932 : Int) * (4268790166097411038610365874582391805268295738593426143858177975845589244005710792860875123281572956111206990550913878489922269128381 : Int) = (544175723554973514998659941755080031238675713738820205982990920119970985313267746380614829633208247589917023663033599310492869989340 : Int) * 629581504633 * 6780361453892778651731542907646037112183578770734060163850553481520621181087234712080511740279156969189648603548979597157 := by decide +kernel
  have hBridge21 : (q11EdgeS005G034082P01LogY * q11EdgeS005G034082P01LogH0) = N3.frac (544175723554973514998659941755080031238675713738820205982990920119970985313267746380614829633208247589917023663033599310492869989340) (4268790166097411038610365874582391805268295738593426143858177975845589244005710792860875123281572956111206990550913878489922269128381) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (4268790166097411038610365874582391805268295738593426143858177975845589244005710792860875123281572956111206990550913878489922269128381 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (4268790166097411038610365874582391805268295738593426143858177975845589244005710792860875123281572956111206990550913878489922269128381 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (544175723554973514998659941755080031238675713738820205982990920119970985313267746380614829633208247589917023663033599310492869989340 : Int) * (4268790166097411038610365874582391805268295738593426143858177975845589244005710792860875123281572956111206990550913878489922269128381 : Int) = (1088351447109947029997319883510160062477351427477640411965981840239941970626535492761229659266416495179834047326067198620985739978680 : Int) * 1 * 4268790166097411038610365874582391805268295738593426143858177975845589244005710792860875123281572956111206990550913878489922269128381 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G034082P01LogY * q11EdgeS005G034082P01LogH0)) = N3.frac (1088351447109947029997319883510160062477351427477640411965981840239941970626535492761229659266416495179834047326067198620985739978680) (4268790166097411038610365874582391805268295738593426143858177975845589244005710792860875123281572956111206990550913878489922269128381) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (629581504633 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (3878140455604851410294628289682855993201649014942671397825094952084802895696387268418466312774505151849141947452744838691034626443087554723361 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (2441605503217810488987684104455979866584555805804369358879216603699643247285766856793162863478796542343192929507294917208926454323542151644890344454831513 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (79825690745 : Int) * (66944087012602890407683009610624465831516248280247734052565415836407596422161067037027358494940104907574821627279567255176025390625 : Int) * (2441605503217810488987684104455979866584555805804369358879216603699643247285766856793162863478796542343192929507294917208926454323542151644890344454831513 : Int) = (5343857987074409247176830897168571475797435309661693710467092458439398303764197801876959383321337461649924519167756391369109903370299072265625 : Int) * 629581504633 * 3878140455604851410294628289682855993201649014942671397825094952084802895696387268418466312774505151849141947452744838691034626443087554723361 := by decide +kernel
  have hBridge31 : (q11EdgeS005G034082P01LogY * q11EdgeS005G034082P01LogP6) = N3.frac (5343857987074409247176830897168571475797435309661693710467092458439398303764197801876959383321337461649924519167756391369109903370299072265625) (2441605503217810488987684104455979866584555805804369358879216603699643247285766856793162863478796542343192929507294917208926454323542151644890344454831513) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (629581504633 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (629581504633 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (396372870975952200464689 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (79825690745 : Int) * (79825690745 : Int) * (396372870975952200464689 : Int) = (6372140902916378655025 : Int) * 629581504633 * 629581504633 := by decide +kernel
  have hBridge36 : (q11EdgeS005G034082P01LogY * q11EdgeS005G034082P01LogY) = N3.frac (6372140902916378655025) (396372870975952200464689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G034082P01LogY ^ 2) = (q11EdgeS005G034082P01LogY * q11EdgeS005G034082P01LogY) := pow_two q11EdgeS005G034082P01LogY
  have hBridge38 : (q11EdgeS005G034082P01LogY ^ 2) = N3.frac (6372140902916378655025) (396372870975952200464689) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (396372870975952200464689 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (396372870975952200464689 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 396372870975952200464689 - (6372140902916378655025 : Int) * 1) * (396372870975952200464689 : Int) = (390000730073035821809664 : Int) * 1 * 396372870975952200464689 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G034082P01LogY ^ 2)) = N3.frac (390000730073035821809664) (396372870975952200464689) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (2441605503217810488987684104455979866584555805804369358879216603699643247285766856793162863478796542343192929507294917208926454323542151644890344454831513 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (396372870975952200464689 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (2402353941279345099685479623198681430197091597441046396054106914230528273900669445432019729613922402929122912458282785816523112289388025084803297038041088 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (390000730073035821809664 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (5343857987074409247176830897168571475797435309661693710467092458439398303764197801876959383321337461649924519167756391369109903370299072265625 : Int) * 396372870975952200464689 * (2402353941279345099685479623198681430197091597441046396054106914230528273900669445432019729613922402929122912458282785816523112289388025084803297038041088 : Int) = (5343857987074409247176830897168571475797435309661693710467092458439398303764197801876959383321337461649924519167756391369109903370299072265625 : Int) * 2441605503217810488987684104455979866584555805804369358879216603699643247285766856793162863478796542343192929507294917208926454323542151644890344454831513 * (390000730073035821809664 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G034082P01LogY * q11EdgeS005G034082P01LogP6) / ((1 : Rat) - (q11EdgeS005G034082P01LogY ^ 2))) = N3.frac (5343857987074409247176830897168571475797435309661693710467092458439398303764197801876959383321337461649924519167756391369109903370299072265625) (2402353941279345099685479623198681430197091597441046396054106914230528273900669445432019729613922402929122912458282785816523112289388025084803297038041088) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (2402353941279345099685479623198681430197091597441046396054106914230528273900669445432019729613922402929122912458282785816523112289388025084803297038041088 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (1201176970639672549842739811599340715098545798720523198027053457115264136950334722716009864806961201464561456229141392908261556144694012542401648519020544 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (5343857987074409247176830897168571475797435309661693710467092458439398303764197801876959383321337461649924519167756391369109903370299072265625 : Int) * (1201176970639672549842739811599340715098545798720523198027053457115264136950334722716009864806961201464561456229141392908261556144694012542401648519020544 : Int) = (5343857987074409247176830897168571475797435309661693710467092458439398303764197801876959383321337461649924519167756391369109903370299072265625 : Int) * 1 * 2402353941279345099685479623198681430197091597441046396054106914230528273900669445432019729613922402929122912458282785816523112289388025084803297038041088 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G034082P01LogY * q11EdgeS005G034082P01LogP6) / ((1 : Rat) - (q11EdgeS005G034082P01LogY ^ 2)))) = N3.frac (5343857987074409247176830897168571475797435309661693710467092458439398303764197801876959383321337461649924519167756391369109903370299072265625) (1201176970639672549842739811599340715098545798720523198027053457115264136950334722716009864806961201464561456229141392908261556144694012542401648519020544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge60 : (q11EdgeS005G034082P01LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS005G034082P01LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge61 : (q11EdgeS005G034082P01LogK : Rat) = N3.frac (-2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (-2 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (q11EdgeS005G034082P01LogK : Rat) < (0 : Rat) := by simpa only [hBridge61, hBridge1] using N3.lt hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1418814390757 : Int) * 274877906944 - (354703597689 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge70 : (q11EdgeS005G034082P01LogUp - q11EdgeS005G034082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1418814390756 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (354703597689 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 274877906944 * (1418814390756 : Int) = (1 : Int) * 1099511627776 * (354703597689 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G034082P01LogUp - q11EdgeS005G034082P01LogDown) / q11EdgeS005G034082P01LogDown) = N3.frac (1) (1418814390756) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (4268790166097411038610365874582391805268295738593426143858177975845589244005710792860875123281572956111206990550913878489922269128381 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (1201176970639672549842739811599340715098545798720523198027053457115264136950334722716009864806961201464561456229141392908261556144694012542401648519020544 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (39638840031109194144810413782778243598252011357777265534892764084803716519361045849628325538629719648330528055561665965972631352774902413899254401127677952 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((1088351447109947029997319883510160062477351427477640411965981840239941970626535492761229659266416495179834047326067198620985739978680 : Int) * 1201176970639672549842739811599340715098545798720523198027053457115264136950334722716009864806961201464561456229141392908261556144694012542401648519020544 - (5343857987074409247176830897168571475797435309661693710467092458439398303764197801876959383321337461649924519167756391369109903370299072265625 : Int) * 4268790166097411038610365874582391805268295738593426143858177975845589244005710792860875123281572956111206990550913878489922269128381) * (39638840031109194144810413782778243598252011357777265534892764084803716519361045849628325538629719648330528055561665965972631352774902413899254401127677952 : Int) = (10106139498607566360657465858835341351120855554385273005763243766323412091467383643139794868165986434380824364472845894075482099988200756267285237052804935 : Int) * 4268790166097411038610365874582391805268295738593426143858177975845589244005710792860875123281572956111206990550913878489922269128381 * 1201176970639672549842739811599340715098545798720523198027053457115264136950334722716009864806961201464561456229141392908261556144694012542401648519020544 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G034082P01LogY * q11EdgeS005G034082P01LogH0)) - ((2 : Rat) * ((q11EdgeS005G034082P01LogY * q11EdgeS005G034082P01LogP6) / ((1 : Rat) - (q11EdgeS005G034082P01LogY ^ 2))))) = N3.frac (10106139498607566360657465858835341351120855554385273005763243766323412091467383643139794868165986434380824364472845894075482099988200756267285237052804935) (39638840031109194144810413782778243598252011357777265534892764084803716519361045849628325538629719648330528055561665965972631352774902413899254401127677952) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G034082P01LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (39638840031109194144810413782778243598252011357777265534892764084803716519361045849628325538629719648330528055561665965972631352774902413899254401127677952 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (18901271834902379105000693217648622321249013594521172301718122522737367877655527996839678544344768356480850246220429404245677639377070624303462219776000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((10106139498607566360657465858835341351120855554385273005763243766323412091467383643139794868165986434380824364472845894075482099988200756267285237052804935 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 39638840031109194144810413782778243598252011357777265534892764084803716519361045849628325538629719648330528055561665965972631352774902413899254401127677952) * (18901271834902379105000693217648622321249013594521172301718122522737367877655527996839678544344768356480850246220429404245677639377070624303462219776000000000000000000000 : Int) = (-21383743723798989829453620414646818623034841800766416887676172633444544767470862530880603091303248849168524673082409679970713877160561873421677607320222315212165144878861 : Int) * 39638840031109194144810413782778243598252011357777265534892764084803716519361045849628325538629719648330528055561665965972631352774902413899254401127677952 * 250000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G034082P01LogY * q11EdgeS005G034082P01LogH0)) - ((2 : Rat) * ((q11EdgeS005G034082P01LogY * q11EdgeS005G034082P01LogP6) / ((1 : Rat) - (q11EdgeS005G034082P01LogY ^ 2))))) + ((q11EdgeS005G034082P01LogK : Rat) * L2.hi)) = N3.frac (-21383743723798989829453620414646818623034841800766416887676172633444544767470862530880603091303248849168524673082409679970713877160561873421677607320222315212165144878861) (18901271834902379105000693217648622321249013594521172301718122522737367877655527996839678544344768356480850246220429404245677639377070624303462219776000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (4268790166097411038610365874582391805268295738593426143858177975845589244005710792860875123281572956111206990550913878489922269128381 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1201176970639672549842739811599340715098545798720523198027053457115264136950334722716009864806961201464561456229141392908261556144694012542401648519020544 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (39638840031109194144810413782778243598252011357777265534892764084803716519361045849628325538629719648330528055561665965972631352774902413899254401127677952 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((1088351447109947029997319883510160062477351427477640411965981840239941970626535492761229659266416495179834047326067198620985739978680 : Int) * 1201176970639672549842739811599340715098545798720523198027053457115264136950334722716009864806961201464561456229141392908261556144694012542401648519020544 + (5343857987074409247176830897168571475797435309661693710467092458439398303764197801876959383321337461649924519167756391369109903370299072265625 : Int) * 4268790166097411038610365874582391805268295738593426143858177975845589244005710792860875123281572956111206990550913878489922269128381) * (39638840031109194144810413782778243598252011357777265534892764084803716519361045849628325538629719648330528055561665965972631352774902413899254401127677952 : Int) = (10106139498960260987804376869149012190333981271787903736200915551214240193724383931188231923089865753680032636941740912340554021818562009889724975822336185 : Int) * 4268790166097411038610365874582391805268295738593426143858177975845589244005710792860875123281572956111206990550913878489922269128381 * 1201176970639672549842739811599340715098545798720523198027053457115264136950334722716009864806961201464561456229141392908261556144694012542401648519020544 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G034082P01LogY * q11EdgeS005G034082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G034082P01LogY * q11EdgeS005G034082P01LogP6) / ((1 : Rat) - (q11EdgeS005G034082P01LogY ^ 2))))) = N3.frac (10106139498960260987804376869149012190333981271787903736200915551214240193724383931188231923089865753680032636941740912340554021818562009889724975822336185) (39638840031109194144810413782778243598252011357777265534892764084803716519361045849628325538629719648330528055561665965972631352774902413899254401127677952) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (39638840031109194144810413782778243598252011357777265534892764084803716519361045849628325538629719648330528055561665965972631352774902413899254401127677952 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1418814390756 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (39638840031109194144810413782778243598252011357777265534892764084803716519361045849628325538629719648330528055561665965972631352774902413899254401127677952 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((10106139498960260987804376869149012190333981271787903736200915551214240193724383931188231923089865753680032636941740912340554021818562009889724975822336185 : Int) * 1418814390756 + (1 : Int) * 39638840031109194144810413782778243598252011357777265534892764084803716519361045849628325538629719648330528055561665965972631352774902413899254401127677952) * (39638840031109194144810413782778243598252011357777265534892764084803716519361045849628325538629719648330528055561665965972631352774902413899254401127677952 : Int) = (10106139498988198990329138451413546917523201554395272468700595445048087455695285696900771186926165470148503987868880992132558221637269414097707462405845177 : Int) * 39638840031109194144810413782778243598252011357777265534892764084803716519361045849628325538629719648330528055561665965972631352774902413899254401127677952 * 1418814390756 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G034082P01LogY * q11EdgeS005G034082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G034082P01LogY * q11EdgeS005G034082P01LogP6) / ((1 : Rat) - (q11EdgeS005G034082P01LogY ^ 2))))) + ((q11EdgeS005G034082P01LogUp - q11EdgeS005G034082P01LogDown) / q11EdgeS005G034082P01LogDown)) = N3.frac (10106139498988198990329138451413546917523201554395272468700595445048087455695285696900771186926165470148503987868880992132558221637269414097707462405845177) (39638840031109194144810413782778243598252011357777265534892764084803716519361045849628325538629719648330528055561665965972631352774902413899254401127677952) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G034082P01LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (39638840031109194144810413782778243598252011357777265534892764084803716519361045849628325538629719648330528055561665965972631352774902413899254401127677952 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (18901271834902379105000693217648622321249013594521172301718122522737367877655527996839678544344768356480850246220429404245677639377070624303462219776000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((10106139498988198990329138451413546917523201554395272468700595445048087455695285696900771186926165470148503987868880992132558221637269414097707462405845177 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 39638840031109194144810413782778243598252011357777265534892764084803716519361045849628325538629719648330528055561665965972631352774902413899254401127677952) * (18901271834902379105000693217648622321249013594521172301718122522737367877655527996839678544344768356480850246220429404245677639377070624303462219776000000000000000000000 : Int) = (-21383743723617490047963795035923471934434317457478206996293070358816749597975428922858588591734833623440043249478734535129645047738473255256486201042284403783809685283059 : Int) * 39638840031109194144810413782778243598252011357777265534892764084803716519361045849628325538629719648330528055561665965972631352774902413899254401127677952 * 500000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G034082P01LogY * q11EdgeS005G034082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G034082P01LogY * q11EdgeS005G034082P01LogP6) / ((1 : Rat) - (q11EdgeS005G034082P01LogY ^ 2))))) + ((q11EdgeS005G034082P01LogUp - q11EdgeS005G034082P01LogDown) / q11EdgeS005G034082P01LogDown)) + ((q11EdgeS005G034082P01LogK : Rat) * L2.lo)) = N3.frac (-21383743723617490047963795035923471934434317457478206996293070358816749597975428922858588591734833623440043249478734535129645047738473255256486201042284403783809685283059) (18901271834902379105000693217648622321249013594521172301718122522737367877655527996839678544344768356480850246220429404245677639377070624303462219776000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (18901271834902379105000693217648622321249013594521172301718122522737367877655527996839678544344768356480850246220429404245677639377070624303462219776000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (-1243920254419 : Int) * 18901271834902379105000693217648622321249013594521172301718122522737367877655527996839678544344768356480850246220429404245677639377070624303462219776000000000000000000000 ≤ (-21383743723798989829453620414646818623034841800766416887676172633444544767470862530880603091303248849168524673082409679970713877160561873421677607320222315212165144878861 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (-21383743723798989829453620414646818623034841800766416887676172633444544767470862530880603091303248849168524673082409679970713877160561873421677607320222315212165144878861 : Int) * 1099511627776 < ((-1243920254419 : Int)+1) * 18901271834902379105000693217648622321249013594521172301718122522737367877655527996839678544344768356480850246220429404245677639377070624303462219776000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G034082P01LogY * q11EdgeS005G034082P01LogH0)) - ((2 : Rat) * ((q11EdgeS005G034082P01LogY * q11EdgeS005G034082P01LogP6) / ((1 : Rat) - (q11EdgeS005G034082P01LogY ^ 2))))) + ((q11EdgeS005G034082P01LogK : Rat) * L2.hi))) = N3.frac (-1243920254419) 1099511627776 := root129_rdn_cert (-1243920254419 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (18901271834902379105000693217648622321249013594521172301718122522737367877655527996839678544344768356480850246220429404245677639377070624303462219776000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((-1243920254407 : Int)-1) * 18901271834902379105000693217648622321249013594521172301718122522737367877655527996839678544344768356480850246220429404245677639377070624303462219776000000000000000000000 < (-21383743723617490047963795035923471934434317457478206996293070358816749597975428922858588591734833623440043249478734535129645047738473255256486201042284403783809685283059 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (-21383743723617490047963795035923471934434317457478206996293070358816749597975428922858588591734833623440043249478734535129645047738473255256486201042284403783809685283059 : Int) * 1099511627776 ≤ (-1243920254407 : Int) * 18901271834902379105000693217648622321249013594521172301718122522737367877655527996839678544344768356480850246220429404245677639377070624303462219776000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G034082P01LogY * q11EdgeS005G034082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G034082P01LogY * q11EdgeS005G034082P01LogP6) / ((1 : Rat) - (q11EdgeS005G034082P01LogY ^ 2))))) + ((q11EdgeS005G034082P01LogUp - q11EdgeS005G034082P01LogDown) / q11EdgeS005G034082P01LogDown)) + ((q11EdgeS005G034082P01LogK : Rat) * L2.lo))) = N3.frac (-1243920254407) 1099511627776 := root129_rup_cert (-1243920254407 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G034082P01LogPositive.lo = N3.frac (-1243920254419) (1099511627776) := by simp only [q11EdgeS005G034082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G034082P01LogPositive.hi = N3.frac (-1243920254407) (1099511627776) := by simp only [q11EdgeS005G034082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (-1243920254419 : Int) * 1099511627776 = (-1243920254419 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G034082P01LogY * q11EdgeS005G034082P01LogH0)) - ((2 : Rat) * ((q11EdgeS005G034082P01LogY * q11EdgeS005G034082P01LogP6) / ((1 : Rat) - (q11EdgeS005G034082P01LogY ^ 2))))) + ((q11EdgeS005G034082P01LogK : Rat) * L2.hi))) = q11EdgeS005G034082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (-1243920254407 : Int) * 1099511627776 = (-1243920254407 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G034082P01LogY * q11EdgeS005G034082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G034082P01LogY * q11EdgeS005G034082P01LogP6) / ((1 : Rat) - (q11EdgeS005G034082P01LogY ^ 2))))) + ((q11EdgeS005G034082P01LogUp - q11EdgeS005G034082P01LogDown) / q11EdgeS005G034082P01LogDown)) + ((q11EdgeS005G034082P01LogK : Rat) * L2.lo))) = q11EdgeS005G034082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge65), abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G034082P01LogValue : QI := ⟨((-1243920254419 : Rat) / 1099511627776), ((-1243920254407 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G034082P01LogValue_exact : logI q11EdgeS005G034082P01LogArgument = q11EdgeS005G034082P01LogValue := by
  refine q11LogI082_exact q11EdgeS005G034082P01LogArgument q11EdgeS005G034082P01LogK q11EdgeS005G034082P01LogPositive q11EdgeS005G034082P01LogValue q11EdgeS005G034082P01LogK_exact q11EdgeS005G034082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G034082P01LogArgument = N3.frac (6146311159535289082304850252535497738839135009) (19052359862897390557324675742920470651006250000) := by simp only [q11EdgeS005G034082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (19052359862897390557324675742920470651006250000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 19052359862897390557324675742920470651006250000 < (6146311159535289082304850252535497738839135009 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G034082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G034082P01LogPositive.lo = N3.frac (-1243920254419) (1099511627776) := by simp only [q11EdgeS005G034082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G034082P01LogPositive.hi = N3.frac (-1243920254407) (1099511627776) := by simp only [q11EdgeS005G034082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G034082P01LogValue.lo = N3.frac (-1243920254419) (1099511627776) := by simp only [q11EdgeS005G034082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G034082P01LogValue.hi = N3.frac (-1243920254407) (1099511627776) := by simp only [q11EdgeS005G034082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-1243920254419 : Int) * 1099511627776 = (-1243920254419 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G034082P01LogPositive.lo = q11EdgeS005G034082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-1243920254407 : Int) * 1099511627776 = (-1243920254407 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G034082P01LogPositive.hi = q11EdgeS005G034082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G034082P01AtanMagnitude : Rat := ((66102006225569585428753 : Rat) / 42152531744725000000000)
def q11EdgeS005G034082P01AtanReduced : Rat := ((42152531744725000000000 : Rat) / 66102006225569585428753)
def q11EdgeS005G034082P01AtanRatio : Rat := ((-29695891697808756286259 : Rat) / 390865620136453341715012)
def q11EdgeS005G034082P01AtanDown : Rat := ((-20883761923 : Rat) / 274877906944)
def q11EdgeS005G034082P01AtanUp : Rat := ((-83535047691 : Rat) / 1099511627776)
def q11EdgeS005G034082P01AtanIndex : Nat := 3
theorem q11EdgeS005G034082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G034082P01AtanArgument = q11EdgeS005G034082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS005G034082P01AtanArgument = N3.frac (-66102006225569585428753) (42152531744725000000000) := by simp only [q11EdgeS005G034082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (42152531744725000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-66102006225569585428753 : Int) * 1 < (0 : Int) * 42152531744725000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G034082P01AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G034082P01AtanArgument) = N3.frac (66102006225569585428753) (42152531744725000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-66102006225569585428753) (42152531744725000000000))
  have hBridge8 : q11EdgeS005G034082P01AtanMagnitude = N3.frac (66102006225569585428753) (42152531744725000000000) := by simp only [q11EdgeS005G034082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (42152531744725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (42152531744725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (66102006225569585428753 : Int) * 42152531744725000000000 = (66102006225569585428753 : Int) * 42152531744725000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G034082P01AtanArgument) = q11EdgeS005G034082P01AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G034082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS005G034082P01AtanMagnitude = q11EdgeS005G034082P01AtanReduced := by
  have hBridge1 : q11EdgeS005G034082P01AtanMagnitude = N3.frac (66102006225569585428753) (42152531744725000000000) := by simp only [q11EdgeS005G034082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (42152531744725000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 42152531744725000000000 < (66102006225569585428753 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G034082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (42152531744725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (66102006225569585428753 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (66102006225569585428753 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 42152531744725000000000 * (66102006225569585428753 : Int) = (42152531744725000000000 : Int) * 1 * (66102006225569585428753 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G034082P01AtanMagnitude) = N3.frac (42152531744725000000000) (66102006225569585428753) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G034082P01AtanReduced = N3.frac (42152531744725000000000) (66102006225569585428753) := by simp only [q11EdgeS005G034082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (66102006225569585428753 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (66102006225569585428753 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (42152531744725000000000 : Int) * 66102006225569585428753 = (42152531744725000000000 : Int) * 66102006225569585428753 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G034082P01AtanMagnitude) = q11EdgeS005G034082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G034082P01AtanIndex_exact : atIdx q11EdgeS005G034082P01AtanReduced = q11EdgeS005G034082P01AtanIndex := by
  have hBridge1 : q11EdgeS005G034082P01AtanReduced = N3.frac (42152531744725000000000) (66102006225569585428753) := by simp only [q11EdgeS005G034082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (66102006225569585428753 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 66102006225569585428753 ≤ (42152531744725000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G034082P01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (66102006225569585428753 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 66102006225569585428753 ≤ (42152531744725000000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G034082P01AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (66102006225569585428753 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 66102006225569585428753 ≤ (42152531744725000000000 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G034082P01AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G034082P01AtanIndex]
theorem q11EdgeS005G034082P01AtanRatio_exact : (q11EdgeS005G034082P01AtanReduced - (q11EdgeS005G034082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS005G034082P01AtanReduced * ((q11EdgeS005G034082P01AtanIndex : Rat) / 4)) = q11EdgeS005G034082P01AtanRatio := by
  have hBridge1 : q11EdgeS005G034082P01AtanReduced = N3.frac (42152531744725000000000) (66102006225569585428753) := by simp only [q11EdgeS005G034082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G034082P01AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G034082P01AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G034082P01AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G034082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (66102006225569585428753 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (264408024902278341715012 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((42152531744725000000000 : Int) * 4 - (3 : Int) * 66102006225569585428753) * (264408024902278341715012 : Int) = (-29695891697808756286259 : Int) * 66102006225569585428753 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G034082P01AtanReduced - ((q11EdgeS005G034082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-29695891697808756286259) (264408024902278341715012) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (66102006225569585428753 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (66102006225569585428753 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (42152531744725000000000 : Int) * (3 : Int) * (66102006225569585428753 : Int) = (31614398808543750000000 : Int) * 66102006225569585428753 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G034082P01AtanReduced * ((q11EdgeS005G034082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (31614398808543750000000) (66102006225569585428753) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (66102006225569585428753 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (66102006225569585428753 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 66102006225569585428753 + (31614398808543750000000 : Int) * 1) * (66102006225569585428753 : Int) = (97716405034113335428753 : Int) * 1 * 66102006225569585428753 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G034082P01AtanReduced * ((q11EdgeS005G034082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (97716405034113335428753) (66102006225569585428753) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (264408024902278341715012 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (66102006225569585428753 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (390865620136453341715012 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (97716405034113335428753 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-29695891697808756286259 : Int) * 66102006225569585428753 * (390865620136453341715012 : Int) = (-29695891697808756286259 : Int) * 264408024902278341715012 * (97716405034113335428753 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G034082P01AtanReduced - ((q11EdgeS005G034082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G034082P01AtanReduced * ((q11EdgeS005G034082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-29695891697808756286259) (390865620136453341715012) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G034082P01AtanRatio = N3.frac (-29695891697808756286259) (390865620136453341715012) := by simp only [q11EdgeS005G034082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (390865620136453341715012 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (390865620136453341715012 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-29695891697808756286259 : Int) * 390865620136453341715012 = (-29695891697808756286259 : Int) * 390865620136453341715012 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G034082P01AtanReduced - ((q11EdgeS005G034082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G034082P01AtanReduced * ((q11EdgeS005G034082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G034082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G034082P01AtanDown_exact : rdn q11EdgeS005G034082P01AtanRatio = q11EdgeS005G034082P01AtanDown := by
  have hBridge1 : q11EdgeS005G034082P01AtanRatio = N3.frac (-29695891697808756286259) (390865620136453341715012) := by simp only [q11EdgeS005G034082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (390865620136453341715012 : Nat) := by decide +kernel
  have hInt3 : (-83535047692 : Int) * 390865620136453341715012 ≤ (-29695891697808756286259 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-29695891697808756286259 : Int) * 1099511627776 < ((-83535047692 : Int)+1) * 390865620136453341715012 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G034082P01AtanRatio) = N3.frac (-83535047692) 1099511627776 := root129_rdn_cert (-83535047692 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G034082P01AtanDown = N3.frac (-20883761923) (274877906944) := by simp only [q11EdgeS005G034082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-83535047692 : Int) * 274877906944 = (-20883761923 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G034082P01AtanRatio) = q11EdgeS005G034082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G034082P01AtanUp_exact : rup q11EdgeS005G034082P01AtanRatio = q11EdgeS005G034082P01AtanUp := by
  have hBridge1 : q11EdgeS005G034082P01AtanRatio = N3.frac (-29695891697808756286259) (390865620136453341715012) := by simp only [q11EdgeS005G034082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (390865620136453341715012 : Nat) := by decide +kernel
  have hInt3 : ((-83535047691 : Int)-1) * 390865620136453341715012 < (-29695891697808756286259 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-29695891697808756286259 : Int) * 1099511627776 ≤ (-83535047691 : Int) * 390865620136453341715012 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G034082P01AtanRatio) = N3.frac (-83535047691) 1099511627776 := root129_rup_cert (-83535047691 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G034082P01AtanUp = N3.frac (-83535047691) (1099511627776) := by simp only [q11EdgeS005G034082P01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-83535047691 : Int) * 1099511627776 = (-83535047691 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G034082P01AtanRatio) = q11EdgeS005G034082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G034082P01AtanH0 : Rat := ((8516635673637563833542374913974016026749955119114975600253250884999357636089183800979963333084804939777777901593927693 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS005G034082P01AtanH1 : Rat := ((37514586350261985688117879345229286585512839845306022826920185993198348761165449340635953602843 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS005G034082P01AtanH2 : Rat := ((297704909666063212240773802695954587336924142063356234051932556458982653 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS005G034082P01AtanH3 : Rat := ((562664675853096069962417974173387265439209353199 : Rat) / (693 * 2 ^ 152))
def q11EdgeS005G034082P01AtanH4 : Rat := ((827211317376548655689135 : Rat) / (99 * 2 ^ 76))
def q11EdgeS005G034082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G034082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G034082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G034082P01AtanP1 : Rat := ((436131512056544657929 : Rat) / (1 * 2 ^ 76))
def q11EdgeS005G034082P01AtanP2 : Rat := ((190210695808727958319392415636307622569041 : Rat) / (1 * 2 ^ 152))
def q11EdgeS005G034082P01AtanP3 : Rat := ((82956878372387985987451189568583899397433181110773663530576089 : Rat) / (1 * 2 ^ 228))
def q11EdgeS005G034082P01AtanP4 : Rat := ((36180108800040439689766237279274796543798131873176365811912408987495135384811659681 : Rat) / (1 * 2 ^ 304))
def q11EdgeS005G034082P01AtanP5 : Rat := ((15779285557331934498974849314785470049069094488383937497412456158800600007530868640789686750752906260649 : Rat) / (1 * 2 ^ 380))
def q11EdgeS005G034082P01AtanP6 : Rat := ((6881843669291173583126207835781917863810082817633839889991439601980721443914738357326778747813918159603501038999000218535921 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS005G034082P01AtanH6_exact : hsum (-q11EdgeS005G034082P01AtanDown ^ 2) 6 0 = q11EdgeS005G034082P01AtanH6 := by
  have hBridge1 : q11EdgeS005G034082P01AtanDown = N3.frac (-20883761923) (274877906944) := by simp only [q11EdgeS005G034082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-20883761923 : Int) * (-20883761923 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (436131512056544657929 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G034082P01AtanDown * q11EdgeS005G034082P01AtanDown) = N3.frac (436131512056544657929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P01AtanDown ^ 2) = (q11EdgeS005G034082P01AtanDown * q11EdgeS005G034082P01AtanDown) := pow_two q11EdgeS005G034082P01AtanDown
  have hBridge8 : (q11EdgeS005G034082P01AtanDown ^ 2) = N3.frac (436131512056544657929) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082P01AtanDown ^ 2)) = N3.frac (-436131512056544657929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (436131512056544657929) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082P01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G034082P01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G034082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G034082P01AtanH5_exact : hsum (-q11EdgeS005G034082P01AtanDown ^ 2) 5 1 = q11EdgeS005G034082P01AtanH5 := by
  have hBridge1 : q11EdgeS005G034082P01AtanDown = N3.frac (-20883761923) (274877906944) := by simp only [q11EdgeS005G034082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-20883761923 : Int) * (-20883761923 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (436131512056544657929 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G034082P01AtanDown * q11EdgeS005G034082P01AtanDown) = N3.frac (436131512056544657929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P01AtanDown ^ 2) = (q11EdgeS005G034082P01AtanDown * q11EdgeS005G034082P01AtanDown) := pow_two q11EdgeS005G034082P01AtanDown
  have hBridge8 : (q11EdgeS005G034082P01AtanDown ^ 2) = N3.frac (436131512056544657929) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082P01AtanDown ^ 2)) = N3.frac (-436131512056544657929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (436131512056544657929) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082P01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G034082P01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G034082P01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G034082P01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-436131512056544657929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G034082P01AtanDown ^ 2)) * q11EdgeS005G034082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G034082P01AtanDown ^ 2)) * q11EdgeS005G034082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G034082P01AtanDown ^ 2)) * q11EdgeS005G034082P01AtanH6)) = q11EdgeS005G034082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G034082P01AtanDown ^ 2) 5 0 q11EdgeS005G034082P01AtanH6 q11EdgeS005G034082P01AtanH5 q11EdgeS005G034082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7305095920bbb015 : q11EdgeS005G034082P01AtanH4 = N3.frac (827211317376548655689135) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G034082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P01AtanH4_exact : hsum (-q11EdgeS005G034082P01AtanDown ^ 2) 4 2 = q11EdgeS005G034082P01AtanH4 := by
  have hBridge1 : q11EdgeS005G034082P01AtanDown = N3.frac (-20883761923) (274877906944) := by simp only [q11EdgeS005G034082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-20883761923 : Int) * (-20883761923 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (436131512056544657929 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G034082P01AtanDown * q11EdgeS005G034082P01AtanDown) = N3.frac (436131512056544657929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P01AtanDown ^ 2) = (q11EdgeS005G034082P01AtanDown * q11EdgeS005G034082P01AtanDown) := pow_two q11EdgeS005G034082P01AtanDown
  have hBridge8 : (q11EdgeS005G034082P01AtanDown ^ 2) = N3.frac (436131512056544657929) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082P01AtanDown ^ 2)) = N3.frac (-436131512056544657929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (436131512056544657929) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082P01AtanH4 = N3.frac (827211317376548655689135) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_7305095920bbb015
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G034082P01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G034082P01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-436131512056544657929 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-436131512056544657929 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G034082P01AtanDown ^ 2)) * q11EdgeS005G034082P01AtanH5) = N3.frac (-436131512056544657929) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-436131512056544657929 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (827211317376548655689135 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G034082P01AtanDown ^ 2)) * q11EdgeS005G034082P01AtanH5)) = N3.frac (827211317376548655689135) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (827211317376548655689135 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (827211317376548655689135 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G034082P01AtanDown ^ 2)) * q11EdgeS005G034082P01AtanH5)) = q11EdgeS005G034082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G034082P01AtanDown ^ 2) 4 1 q11EdgeS005G034082P01AtanH5 q11EdgeS005G034082P01AtanH4 q11EdgeS005G034082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_862f283cfc213ce1 : q11EdgeS005G034082P01AtanH3 = N3.frac (562664675853096069962417974173387265439209353199) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G034082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P01AtanH3_exact : hsum (-q11EdgeS005G034082P01AtanDown ^ 2) 3 3 = q11EdgeS005G034082P01AtanH3 := by
  have hBridge1 : q11EdgeS005G034082P01AtanDown = N3.frac (-20883761923) (274877906944) := by simp only [q11EdgeS005G034082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-20883761923 : Int) * (-20883761923 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (436131512056544657929 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G034082P01AtanDown * q11EdgeS005G034082P01AtanDown) = N3.frac (436131512056544657929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P01AtanDown ^ 2) = (q11EdgeS005G034082P01AtanDown * q11EdgeS005G034082P01AtanDown) := pow_two q11EdgeS005G034082P01AtanDown
  have hBridge8 : (q11EdgeS005G034082P01AtanDown ^ 2) = N3.frac (436131512056544657929) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082P01AtanDown ^ 2)) = N3.frac (-436131512056544657929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (436131512056544657929) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082P01AtanH3 = N3.frac (562664675853096069962417974173387265439209353199) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_862f283cfc213ce1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G034082P01AtanH4 = N3.frac (827211317376548655689135) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_7305095920bbb015
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-436131512056544657929 : Int) * (827211317376548655689135 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-360772922637720419523324246944686938336901415 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G034082P01AtanDown ^ 2)) * q11EdgeS005G034082P01AtanH4) = N3.frac (-360772922637720419523324246944686938336901415) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-360772922637720419523324246944686938336901415 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (562664675853096069962417974173387265439209353199 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G034082P01AtanDown ^ 2)) * q11EdgeS005G034082P01AtanH4)) = N3.frac (562664675853096069962417974173387265439209353199) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (562664675853096069962417974173387265439209353199 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (562664675853096069962417974173387265439209353199 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G034082P01AtanDown ^ 2)) * q11EdgeS005G034082P01AtanH4)) = q11EdgeS005G034082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G034082P01AtanDown ^ 2) 3 2 q11EdgeS005G034082P01AtanH4 q11EdgeS005G034082P01AtanH3 q11EdgeS005G034082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_dc41aa47cea33cb8 : q11EdgeS005G034082P01AtanH2 = N3.frac (297704909666063212240773802695954587336924142063356234051932556458982653) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G034082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P01AtanH2_exact : hsum (-q11EdgeS005G034082P01AtanDown ^ 2) 2 4 = q11EdgeS005G034082P01AtanH2 := by
  have hBridge1 : q11EdgeS005G034082P01AtanDown = N3.frac (-20883761923) (274877906944) := by simp only [q11EdgeS005G034082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-20883761923 : Int) * (-20883761923 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (436131512056544657929 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G034082P01AtanDown * q11EdgeS005G034082P01AtanDown) = N3.frac (436131512056544657929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P01AtanDown ^ 2) = (q11EdgeS005G034082P01AtanDown * q11EdgeS005G034082P01AtanDown) := pow_two q11EdgeS005G034082P01AtanDown
  have hBridge8 : (q11EdgeS005G034082P01AtanDown ^ 2) = N3.frac (436131512056544657929) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082P01AtanDown ^ 2)) = N3.frac (-436131512056544657929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (436131512056544657929) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082P01AtanH2 = N3.frac (297704909666063212240773802695954587336924142063356234051932556458982653) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_dc41aa47cea33cb8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G034082P01AtanH3 = N3.frac (562664675853096069962417974173387265439209353199) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_862f283cfc213ce1
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-436131512056544657929 : Int) * (562664675853096069962417974173387265439209353199 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-245395795860616360498812117783815514472903058754726723708854796864871 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G034082P01AtanDown ^ 2)) * q11EdgeS005G034082P01AtanH3) = N3.frac (-245395795860616360498812117783815514472903058754726723708854796864871) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-245395795860616360498812117783815514472903058754726723708854796864871 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (297704909666063212240773802695954587336924142063356234051932556458982653 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G034082P01AtanDown ^ 2)) * q11EdgeS005G034082P01AtanH3)) = N3.frac (297704909666063212240773802695954587336924142063356234051932556458982653) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (297704909666063212240773802695954587336924142063356234051932556458982653 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (297704909666063212240773802695954587336924142063356234051932556458982653 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G034082P01AtanDown ^ 2)) * q11EdgeS005G034082P01AtanH3)) = q11EdgeS005G034082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G034082P01AtanDown ^ 2) 2 3 q11EdgeS005G034082P01AtanH3 q11EdgeS005G034082P01AtanH2 q11EdgeS005G034082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_940137fc83e594e7 : q11EdgeS005G034082P01AtanH1 = N3.frac (37514586350261985688117879345229286585512839845306022826920185993198348761165449340635953602843) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G034082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P01AtanH1_exact : hsum (-q11EdgeS005G034082P01AtanDown ^ 2) 1 5 = q11EdgeS005G034082P01AtanH1 := by
  have hBridge1 : q11EdgeS005G034082P01AtanDown = N3.frac (-20883761923) (274877906944) := by simp only [q11EdgeS005G034082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-20883761923 : Int) * (-20883761923 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (436131512056544657929 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G034082P01AtanDown * q11EdgeS005G034082P01AtanDown) = N3.frac (436131512056544657929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P01AtanDown ^ 2) = (q11EdgeS005G034082P01AtanDown * q11EdgeS005G034082P01AtanDown) := pow_two q11EdgeS005G034082P01AtanDown
  have hBridge8 : (q11EdgeS005G034082P01AtanDown ^ 2) = N3.frac (436131512056544657929) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082P01AtanDown ^ 2)) = N3.frac (-436131512056544657929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (436131512056544657929) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082P01AtanH1 = N3.frac (37514586350261985688117879345229286585512839845306022826920185993198348761165449340635953602843) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_940137fc83e594e7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G034082P01AtanH2 = N3.frac (297704909666063212240773802695954587336924142063356234051932556458982653) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_dc41aa47cea33cb8
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-436131512056544657929 : Int) * (297704909666063212240773802695954587336924142063356234051932556458982653 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-129838492399317186122996976576021830718296069640479084835689510870617658461012989633229905637 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G034082P01AtanDown ^ 2)) * q11EdgeS005G034082P01AtanH2) = N3.frac (-129838492399317186122996976576021830718296069640479084835689510870617658461012989633229905637) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-129838492399317186122996976576021830718296069640479084835689510870617658461012989633229905637 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37514586350261985688117879345229286585512839845306022826920185993198348761165449340635953602843 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G034082P01AtanDown ^ 2)) * q11EdgeS005G034082P01AtanH2)) = N3.frac (37514586350261985688117879345229286585512839845306022826920185993198348761165449340635953602843) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37514586350261985688117879345229286585512839845306022826920185993198348761165449340635953602843 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37514586350261985688117879345229286585512839845306022826920185993198348761165449340635953602843 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G034082P01AtanDown ^ 2)) * q11EdgeS005G034082P01AtanH2)) = q11EdgeS005G034082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G034082P01AtanDown ^ 2) 1 4 q11EdgeS005G034082P01AtanH2 q11EdgeS005G034082P01AtanH1 q11EdgeS005G034082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_bcab17aeadaba34b : q11EdgeS005G034082P01AtanH0 = N3.frac (8516635673637563833542374913974016026749955119114975600253250884999357636089183800979963333084804939777777901593927693) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G034082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P01AtanH0_exact : hsum (-q11EdgeS005G034082P01AtanDown ^ 2) 0 6 = q11EdgeS005G034082P01AtanH0 := by
  have hBridge1 : q11EdgeS005G034082P01AtanDown = N3.frac (-20883761923) (274877906944) := by simp only [q11EdgeS005G034082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-20883761923 : Int) * (-20883761923 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (436131512056544657929 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G034082P01AtanDown * q11EdgeS005G034082P01AtanDown) = N3.frac (436131512056544657929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P01AtanDown ^ 2) = (q11EdgeS005G034082P01AtanDown * q11EdgeS005G034082P01AtanDown) := pow_two q11EdgeS005G034082P01AtanDown
  have hBridge8 : (q11EdgeS005G034082P01AtanDown ^ 2) = N3.frac (436131512056544657929) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082P01AtanDown ^ 2)) = N3.frac (-436131512056544657929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (436131512056544657929) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082P01AtanH0 = N3.frac (8516635673637563833542374913974016026749955119114975600253250884999357636089183800979963333084804939777777901593927693) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_bcab17aeadaba34b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G034082P01AtanH1 = N3.frac (37514586350261985688117879345229286585512839845306022826920185993198348761165449340635953602843) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_940137fc83e594e7
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-436131512056544657929 : Int) * (37514586350261985688117879345229286585512839845306022826920185993198348761165449340635953602843 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-16361293269115570866804707713335337912625916645197693774301405357606485050680872054438702738709603684407472556892147 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G034082P01AtanDown ^ 2)) * q11EdgeS005G034082P01AtanH1) = N3.frac (-16361293269115570866804707713335337912625916645197693774301405357606485050680872054438702738709603684407472556892147) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-16361293269115570866804707713335337912625916645197693774301405357606485050680872054438702738709603684407472556892147 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8516635673637563833542374913974016026749955119114975600253250884999357636089183800979963333084804939777777901593927693 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G034082P01AtanDown ^ 2)) * q11EdgeS005G034082P01AtanH1)) = N3.frac (8516635673637563833542374913974016026749955119114975600253250884999357636089183800979963333084804939777777901593927693) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8516635673637563833542374913974016026749955119114975600253250884999357636089183800979963333084804939777777901593927693 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8516635673637563833542374913974016026749955119114975600253250884999357636089183800979963333084804939777777901593927693 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G034082P01AtanDown ^ 2)) * q11EdgeS005G034082P01AtanH1)) = q11EdgeS005G034082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G034082P01AtanDown ^ 2) 0 5 q11EdgeS005G034082P01AtanH1 q11EdgeS005G034082P01AtanH0 q11EdgeS005G034082P01AtanH1_exact hBridge33
theorem q11EdgeS005G034082P01AtanP0_exact : (q11EdgeS005G034082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G034082P01AtanP0 := by
  have hBridge1 : q11EdgeS005G034082P01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G034082P01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G034082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0fcb73ce5795c286 : q11EdgeS005G034082P01AtanP1 = N3.frac (436131512056544657929) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G034082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P01AtanP1_exact : (q11EdgeS005G034082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G034082P01AtanP1 := by
  have hBridge1 : q11EdgeS005G034082P01AtanP1 = N3.frac (436131512056544657929) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_0fcb73ce5795c286
  have hBridge2 : q11EdgeS005G034082P01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G034082P01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082P01AtanDown = N3.frac (-20883761923) (274877906944) := by simp only [q11EdgeS005G034082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-20883761923 : Int) * (-20883761923 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (436131512056544657929 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G034082P01AtanDown * q11EdgeS005G034082P01AtanDown) = N3.frac (436131512056544657929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P01AtanDown ^ 2) = (q11EdgeS005G034082P01AtanDown * q11EdgeS005G034082P01AtanDown) := pow_two q11EdgeS005G034082P01AtanDown
  have hBridge10 : (q11EdgeS005G034082P01AtanDown ^ 2) = N3.frac (436131512056544657929) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (436131512056544657929 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (436131512056544657929 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G034082P01AtanP0 * (q11EdgeS005G034082P01AtanDown ^ 2)) = N3.frac (436131512056544657929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (436131512056544657929 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (436131512056544657929 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G034082P01AtanP0 * (q11EdgeS005G034082P01AtanDown ^ 2)) = q11EdgeS005G034082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P01AtanDown ^ 2) 0 q11EdgeS005G034082P01AtanP0 q11EdgeS005G034082P01AtanP1 q11EdgeS005G034082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_bc75f438a44bd4d9 : q11EdgeS005G034082P01AtanP2 = N3.frac (190210695808727958319392415636307622569041) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G034082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P01AtanP2_exact : (q11EdgeS005G034082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G034082P01AtanP2 := by
  have hBridge1 : q11EdgeS005G034082P01AtanP2 = N3.frac (190210695808727958319392415636307622569041) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_bc75f438a44bd4d9
  have hBridge2 : q11EdgeS005G034082P01AtanP1 = N3.frac (436131512056544657929) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_0fcb73ce5795c286
  have hBridge3 : q11EdgeS005G034082P01AtanDown = N3.frac (-20883761923) (274877906944) := by simp only [q11EdgeS005G034082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-20883761923 : Int) * (-20883761923 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (436131512056544657929 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G034082P01AtanDown * q11EdgeS005G034082P01AtanDown) = N3.frac (436131512056544657929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P01AtanDown ^ 2) = (q11EdgeS005G034082P01AtanDown * q11EdgeS005G034082P01AtanDown) := pow_two q11EdgeS005G034082P01AtanDown
  have hBridge10 : (q11EdgeS005G034082P01AtanDown ^ 2) = N3.frac (436131512056544657929) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (436131512056544657929 : Int) * (436131512056544657929 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (190210695808727958319392415636307622569041 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G034082P01AtanP1 * (q11EdgeS005G034082P01AtanDown ^ 2)) = N3.frac (190210695808727958319392415636307622569041) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (190210695808727958319392415636307622569041 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (190210695808727958319392415636307622569041 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G034082P01AtanP1 * (q11EdgeS005G034082P01AtanDown ^ 2)) = q11EdgeS005G034082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P01AtanDown ^ 2) 1 q11EdgeS005G034082P01AtanP1 q11EdgeS005G034082P01AtanP2 q11EdgeS005G034082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9714f6c40156f1b7 : q11EdgeS005G034082P01AtanP3 = N3.frac (82956878372387985987451189568583899397433181110773663530576089) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G034082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P01AtanP3_exact : (q11EdgeS005G034082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G034082P01AtanP3 := by
  have hBridge1 : q11EdgeS005G034082P01AtanP3 = N3.frac (82956878372387985987451189568583899397433181110773663530576089) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_9714f6c40156f1b7
  have hBridge2 : q11EdgeS005G034082P01AtanP2 = N3.frac (190210695808727958319392415636307622569041) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_bc75f438a44bd4d9
  have hBridge3 : q11EdgeS005G034082P01AtanDown = N3.frac (-20883761923) (274877906944) := by simp only [q11EdgeS005G034082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-20883761923 : Int) * (-20883761923 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (436131512056544657929 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G034082P01AtanDown * q11EdgeS005G034082P01AtanDown) = N3.frac (436131512056544657929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P01AtanDown ^ 2) = (q11EdgeS005G034082P01AtanDown * q11EdgeS005G034082P01AtanDown) := pow_two q11EdgeS005G034082P01AtanDown
  have hBridge10 : (q11EdgeS005G034082P01AtanDown ^ 2) = N3.frac (436131512056544657929) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (190210695808727958319392415636307622569041 : Int) * (436131512056544657929 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (82956878372387985987451189568583899397433181110773663530576089 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G034082P01AtanP2 * (q11EdgeS005G034082P01AtanDown ^ 2)) = N3.frac (82956878372387985987451189568583899397433181110773663530576089) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (82956878372387985987451189568583899397433181110773663530576089 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (82956878372387985987451189568583899397433181110773663530576089 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G034082P01AtanP2 * (q11EdgeS005G034082P01AtanDown ^ 2)) = q11EdgeS005G034082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P01AtanDown ^ 2) 2 q11EdgeS005G034082P01AtanP2 q11EdgeS005G034082P01AtanP3 q11EdgeS005G034082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ad86dc6d30d4804b : q11EdgeS005G034082P01AtanP4 = N3.frac (36180108800040439689766237279274796543798131873176365811912408987495135384811659681) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G034082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P01AtanP4_exact : (q11EdgeS005G034082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G034082P01AtanP4 := by
  have hBridge1 : q11EdgeS005G034082P01AtanP4 = N3.frac (36180108800040439689766237279274796543798131873176365811912408987495135384811659681) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_ad86dc6d30d4804b
  have hBridge2 : q11EdgeS005G034082P01AtanP3 = N3.frac (82956878372387985987451189568583899397433181110773663530576089) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_9714f6c40156f1b7
  have hBridge3 : q11EdgeS005G034082P01AtanDown = N3.frac (-20883761923) (274877906944) := by simp only [q11EdgeS005G034082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-20883761923 : Int) * (-20883761923 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (436131512056544657929 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G034082P01AtanDown * q11EdgeS005G034082P01AtanDown) = N3.frac (436131512056544657929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P01AtanDown ^ 2) = (q11EdgeS005G034082P01AtanDown * q11EdgeS005G034082P01AtanDown) := pow_two q11EdgeS005G034082P01AtanDown
  have hBridge10 : (q11EdgeS005G034082P01AtanDown ^ 2) = N3.frac (436131512056544657929) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (82956878372387985987451189568583899397433181110773663530576089 : Int) * (436131512056544657929 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (36180108800040439689766237279274796543798131873176365811912408987495135384811659681 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G034082P01AtanP3 * (q11EdgeS005G034082P01AtanDown ^ 2)) = N3.frac (36180108800040439689766237279274796543798131873176365811912408987495135384811659681) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (36180108800040439689766237279274796543798131873176365811912408987495135384811659681 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (36180108800040439689766237279274796543798131873176365811912408987495135384811659681 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G034082P01AtanP3 * (q11EdgeS005G034082P01AtanDown ^ 2)) = q11EdgeS005G034082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P01AtanDown ^ 2) 3 q11EdgeS005G034082P01AtanP3 q11EdgeS005G034082P01AtanP4 q11EdgeS005G034082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7d8f666006f5f5ab : q11EdgeS005G034082P01AtanP5 = N3.frac (15779285557331934498974849314785470049069094488383937497412456158800600007530868640789686750752906260649) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G034082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P01AtanP5_exact : (q11EdgeS005G034082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G034082P01AtanP5 := by
  have hBridge1 : q11EdgeS005G034082P01AtanP5 = N3.frac (15779285557331934498974849314785470049069094488383937497412456158800600007530868640789686750752906260649) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_7d8f666006f5f5ab
  have hBridge2 : q11EdgeS005G034082P01AtanP4 = N3.frac (36180108800040439689766237279274796543798131873176365811912408987495135384811659681) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_ad86dc6d30d4804b
  have hBridge3 : q11EdgeS005G034082P01AtanDown = N3.frac (-20883761923) (274877906944) := by simp only [q11EdgeS005G034082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-20883761923 : Int) * (-20883761923 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (436131512056544657929 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G034082P01AtanDown * q11EdgeS005G034082P01AtanDown) = N3.frac (436131512056544657929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P01AtanDown ^ 2) = (q11EdgeS005G034082P01AtanDown * q11EdgeS005G034082P01AtanDown) := pow_two q11EdgeS005G034082P01AtanDown
  have hBridge10 : (q11EdgeS005G034082P01AtanDown ^ 2) = N3.frac (436131512056544657929) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (36180108800040439689766237279274796543798131873176365811912408987495135384811659681 : Int) * (436131512056544657929 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (15779285557331934498974849314785470049069094488383937497412456158800600007530868640789686750752906260649 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G034082P01AtanP4 * (q11EdgeS005G034082P01AtanDown ^ 2)) = N3.frac (15779285557331934498974849314785470049069094488383937497412456158800600007530868640789686750752906260649) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15779285557331934498974849314785470049069094488383937497412456158800600007530868640789686750752906260649 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (15779285557331934498974849314785470049069094488383937497412456158800600007530868640789686750752906260649 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G034082P01AtanP4 * (q11EdgeS005G034082P01AtanDown ^ 2)) = q11EdgeS005G034082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P01AtanDown ^ 2) 4 q11EdgeS005G034082P01AtanP4 q11EdgeS005G034082P01AtanP5 q11EdgeS005G034082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_4dc94e9a73f412cb : q11EdgeS005G034082P01AtanP6 = N3.frac (6881843669291173583126207835781917863810082817633839889991439601980721443914738357326778747813918159603501038999000218535921) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS005G034082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P01AtanP6_exact : (q11EdgeS005G034082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G034082P01AtanP6 := by
  have hBridge1 : q11EdgeS005G034082P01AtanP6 = N3.frac (6881843669291173583126207835781917863810082817633839889991439601980721443914738357326778747813918159603501038999000218535921) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_4dc94e9a73f412cb
  have hBridge2 : q11EdgeS005G034082P01AtanP5 = N3.frac (15779285557331934498974849314785470049069094488383937497412456158800600007530868640789686750752906260649) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_7d8f666006f5f5ab
  have hBridge3 : q11EdgeS005G034082P01AtanDown = N3.frac (-20883761923) (274877906944) := by simp only [q11EdgeS005G034082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-20883761923 : Int) * (-20883761923 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (436131512056544657929 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G034082P01AtanDown * q11EdgeS005G034082P01AtanDown) = N3.frac (436131512056544657929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P01AtanDown ^ 2) = (q11EdgeS005G034082P01AtanDown * q11EdgeS005G034082P01AtanDown) := pow_two q11EdgeS005G034082P01AtanDown
  have hBridge10 : (q11EdgeS005G034082P01AtanDown ^ 2) = N3.frac (436131512056544657929) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15779285557331934498974849314785470049069094488383937497412456158800600007530868640789686750752906260649 : Int) * (436131512056544657929 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (6881843669291173583126207835781917863810082817633839889991439601980721443914738357326778747813918159603501038999000218535921 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G034082P01AtanP5 * (q11EdgeS005G034082P01AtanDown ^ 2)) = N3.frac (6881843669291173583126207835781917863810082817633839889991439601980721443914738357326778747813918159603501038999000218535921) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6881843669291173583126207835781917863810082817633839889991439601980721443914738357326778747813918159603501038999000218535921 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (6881843669291173583126207835781917863810082817633839889991439601980721443914738357326778747813918159603501038999000218535921 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G034082P01AtanP5 * (q11EdgeS005G034082P01AtanDown ^ 2)) = q11EdgeS005G034082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P01AtanDown ^ 2) 5 q11EdgeS005G034082P01AtanP5 q11EdgeS005G034082P01AtanP6 q11EdgeS005G034082P01AtanP5_exact hBridge19
def q11EdgeS005G034082P01AtanSeries : QI := ⟨((-174702783937276471190163343036848597189330945500868038954918309607860026145246902239984468786607881068869687431452576786164202402343029531712530109434347 : Rat) / (45045 * 2 ^ 494)), ((-174702783935180086397487493027627904917245460282363825426004808997736259069408391160155633642792022240135925559038557534661723897168524720389121864889877 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS005G034082P01AtanShifted : QI := ⟨((124727462315755545453278127178048581092323735505369936454859121391352740494810849637356590695627823254292904663399883510509375086586146244405541776063003253715475736581 : Rat) / (4295825958251953125 * 2 ^ 494)), ((124727462315955472286905804559866288535483874803626972767770129212930424996065318151061331392867555296789820810189847925426337941176702644411520597239227437051505956859 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS005G034082P01AtanPositive : QI := ⟨((220403889906911792013276189697485444566859100543592830534037845463449392045461441303674870783046007351009981403685402509601577528525363768262426200289858201225501976581 : Rat) / (4295825958251953125 * 2 ^ 494)), ((220403889907111718848002454293748338494883177710725126036342959561092261120860056108366524526966492068181266209947984079525527915243762053645947631344781922152327829499 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS005G034082P01AtanValue : QI := ⟨((-1102946750943 : Rat) / 1099511627776), ((-1102946750941 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_40e88c76de8c006d : q11EdgeS005G034082P01AtanSeries.lo = N3.frac (-174702783937276471190163343036848597189330945500868038954918309607860026145246902239984468786607881068869687431452576786164202402343029531712530109434347) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G034082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d9fe41feead53c46 : q11EdgeS005G034082P01AtanSeries.hi = N3.frac (-174702783935180086397487493027627904917245460282363825426004808997736259069408391160155633642792022240135925559038557534661723897168524720389121864889877) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G034082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P01AtanSeries_exact : atser q11EdgeS005G034082P01AtanRatio = q11EdgeS005G034082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G034082P01AtanRatio q11EdgeS005G034082P01AtanDown q11EdgeS005G034082P01AtanUp q11EdgeS005G034082P01AtanH0 q11EdgeS005G034082P01AtanP6 q11EdgeS005G034082P01AtanSeries
    q11EdgeS005G034082P01AtanDown_exact q11EdgeS005G034082P01AtanUp_exact q11EdgeS005G034082P01AtanH0_exact q11EdgeS005G034082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G034082P01AtanDown = N3.frac (-20883761923) (274877906944) := by simp only [q11EdgeS005G034082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G034082P01AtanUp = N3.frac (-83535047691) (1099511627776) := by simp only [q11EdgeS005G034082P01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G034082P01AtanH0 = N3.frac (8516635673637563833542374913974016026749955119114975600253250884999357636089183800979963333084804939777777901593927693) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_bcab17aeadaba34b
  have hBridge7 : q11EdgeS005G034082P01AtanP6 = N3.frac (6881843669291173583126207835781917863810082817633839889991439601980721443914738357326778747813918159603501038999000218535921) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_4dc94e9a73f412cb
  have hInt8 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-20883761923 : Int) * 1 < (0 : Int) * 274877906944 := by decide +kernel
  have hBridge11 : q11EdgeS005G034082P01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-20883761923 : Int) * (8516635673637563833542374913974016026749955119114975600253250884999357636089183800979963333084804939777777901593927693 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (-177859391793175610489414159435440956510832462158532256899642909989115636880018587295053768341412615531213466222858108163088633639 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G034082P01AtanDown * q11EdgeS005G034082P01AtanH0) = N3.frac (-177859391793175610489414159435440956510832462158532256899642909989115636880018587295053768341412615531213466222858108163088633639) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G034082P01AtanDown) = N3.frac (20883761923) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-20883761923) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (20883761923 : Int) * (6881843669291173583126207835781917863810082817633839889991439601980721443914738357326778747813918159603501038999000218535921 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (143718784780781615275274574504286653216150507250378138450881735155799265870496192965248550081841923550965831775738258798929145787536083 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G034082P01AtanDown) * q11EdgeS005G034082P01AtanP6) = N3.frac (143718784780781615275274574504286653216150507250378138450881735155799265870496192965248550081841923550965831775738258798929145787536083) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (143718784780781615275274574504286653216150507250378138450881735155799265870496192965248550081841923550965831775738258798929145787536083 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (143718784780781615275274574504286653216150507250378138450881735155799265870496192965248550081841923550965831775738258798929145787536083 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G034082P01AtanDown) * q11EdgeS005G034082P01AtanP6) / (13 : Rat)) = N3.frac (143718784780781615275274574504286653216150507250378138450881735155799265870496192965248550081841923550965831775738258798929145787536083) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-177859391793175610489414159435440956510832462158532256899642909989115636880018587295053768341412615531213466222858108163088633639 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (143718784780781615275274574504286653216150507250378138450881735155799265870496192965248550081841923550965831775738258798929145787536083 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-174702783937276471190163343036848597189330945500868038954918309607860026145246902239984468786607881068869687431452576786164202402343029531712530109434347 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G034082P01AtanDown * q11EdgeS005G034082P01AtanH0) - (((-q11EdgeS005G034082P01AtanDown) * q11EdgeS005G034082P01AtanP6) / (13 : Rat))) = N3.frac (-174702783937276471190163343036848597189330945500868038954918309607860026145246902239984468786607881068869687431452576786164202402343029531712530109434347) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-177859391793175610489414159435440956510832462158532256899642909989115636880018587295053768341412615531213466222858108163088633639 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (143718784780781615275274574504286653216150507250378138450881735155799265870496192965248550081841923550965831775738258798929145787536083 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-174702783937275475218984812220254739536529630794361251031903064487360561534822272551071986247990631896417620266922368592949996536209552952732222484379157 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G034082P01AtanDown * q11EdgeS005G034082P01AtanH0) + (((-q11EdgeS005G034082P01AtanDown) * q11EdgeS005G034082P01AtanP6) / (13 : Rat))) = N3.frac (-174702783937275475218984812220254739536529630794361251031903064487360561534822272551071986247990631896417620266922368592949996536209552952732222484379157) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-83535047691 : Int) * 274877906944 - (-20883761923 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge44 : (q11EdgeS005G034082P01AtanUp - q11EdgeS005G034082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-174702783937275475218984812220254739536529630794361251031903064487360561534822272551071986247990631896417620266922368592949996536209552952732222484379157 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-174702783935180086397487493027627904917245460282363825426004808997736259069408391160155633642792022240135925559038557534661723897168524720389121864889877 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G034082P01AtanDown * q11EdgeS005G034082P01AtanH0) + (((-q11EdgeS005G034082P01AtanDown) * q11EdgeS005G034082P01AtanP6) / (13 : Rat))) + (q11EdgeS005G034082P01AtanUp - q11EdgeS005G034082P01AtanDown)) = N3.frac (-174702783935180086397487493027627904917245460282363825426004808997736259069408391160155633642792022240135925559038557534661723897168524720389121864889877) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G034082P01AtanSeries.lo = N3.frac (-174702783937276471190163343036848597189330945500868038954918309607860026145246902239984468786607881068869687431452576786164202402343029531712530109434347) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_40e88c76de8c006d
  have hBridge53 : q11EdgeS005G034082P01AtanSeries.hi = N3.frac (-174702783935180086397487493027627904917245460282363825426004808997736259069408391160155633642792022240135925559038557534661723897168524720389121864889877) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d9fe41feead53c46
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-174702783937276471190163343036848597189330945500868038954918309607860026145246902239984468786607881068869687431452576786164202402343029531712530109434347 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-174702783937276471190163343036848597189330945500868038954918309607860026145246902239984468786607881068869687431452576786164202402343029531712530109434347 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G034082P01AtanDown * q11EdgeS005G034082P01AtanH0) - (((-q11EdgeS005G034082P01AtanDown) * q11EdgeS005G034082P01AtanP6) / (13 : Rat))) = q11EdgeS005G034082P01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-174702783935180086397487493027627904917245460282363825426004808997736259069408391160155633642792022240135925559038557534661723897168524720389121864889877 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-174702783935180086397487493027627904917245460282363825426004808997736259069408391160155633642792022240135925559038557534661723897168524720389121864889877 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G034082P01AtanDown * q11EdgeS005G034082P01AtanH0) + (((-q11EdgeS005G034082P01AtanDown) * q11EdgeS005G034082P01AtanP6) / (13 : Rat))) + (q11EdgeS005G034082P01AtanUp - q11EdgeS005G034082P01AtanDown)) = q11EdgeS005G034082P01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_715d6c078a42bf2e : q11EdgeS005G034082P01AtanShifted.lo = N3.frac (124727462315755545453278127178048581092323735505369936454859121391352740494810849637356590695627823254292904663399883510509375086586146244405541776063003253715475736581) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G034082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1d49a95d214be3f4 : q11EdgeS005G034082P01AtanShifted.hi = N3.frac (124727462315955472286905804559866288535483874803626972767770129212930424996065318151061331392867555296789820810189847925426337941176702644411520597239227437051505956859) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G034082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P01AtanShifted_exact : atanS q11EdgeS005G034082P01AtanReduced = q11EdgeS005G034082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G034082P01AtanReduced q11EdgeS005G034082P01AtanRatio q11EdgeS005G034082P01AtanIndex q11EdgeS005G034082P01AtanSeries q11EdgeS005G034082P01AtanShifted
    q11EdgeS005G034082P01AtanIndex_exact q11EdgeS005G034082P01AtanRatio_exact q11EdgeS005G034082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G034082P01AtanSeries.lo = N3.frac (-174702783937276471190163343036848597189330945500868038954918309607860026145246902239984468786607881068869687431452576786164202402343029531712530109434347) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_40e88c76de8c006d
  have hBridge9 : q11EdgeS005G034082P01AtanSeries.hi = N3.frac (-174702783935180086397487493027627904917245460282363825426004808997736259069408391160155633642792022240135925559038557534661723897168524720389121864889877) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d9fe41feead53c46
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-174702783937276471190163343036848597189330945500868038954918309607860026145246902239984468786607881068869687431452576786164202402343029531712530109434347 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (124727462315755545453278127178048581092323735505369936454859121391352740494810849637356590695627823254292904663399883510509375086586146244405541776063003253715475736581 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G034082P01AtanSeries.lo) = N3.frac (124727462315755545453278127178048581092323735505369936454859121391352740494810849637356590695627823254292904663399883510509375086586146244405541776063003253715475736581) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-174702783935180086397487493027627904917245460282363825426004808997736259069408391160155633642792022240135925559038557534661723897168524720389121864889877 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (124727462315955472286905804559866288535483874803626972767770129212930424996065318151061331392867555296789820810189847925426337941176702644411520597239227437051505956859 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G034082P01AtanSeries.hi) = N3.frac (124727462315955472286905804559866288535483874803626972767770129212930424996065318151061331392867555296789820810189847925426337941176702644411520597239227437051505956859) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G034082P01AtanShifted.lo = N3.frac (124727462315755545453278127178048581092323735505369936454859121391352740494810849637356590695627823254292904663399883510509375086586146244405541776063003253715475736581) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_715d6c078a42bf2e
  have hBridge21 : q11EdgeS005G034082P01AtanShifted.hi = N3.frac (124727462315955472286905804559866288535483874803626972767770129212930424996065318151061331392867555296789820810189847925426337941176702644411520597239227437051505956859) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1d49a95d214be3f4
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (124727462315755545453278127178048581092323735505369936454859121391352740494810849637356590695627823254292904663399883510509375086586146244405541776063003253715475736581 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (124727462315755545453278127178048581092323735505369936454859121391352740494810849637356590695627823254292904663399883510509375086586146244405541776063003253715475736581 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G034082P01AtanSeries.lo) = q11EdgeS005G034082P01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (124727462315955472286905804559866288535483874803626972767770129212930424996065318151061331392867555296789820810189847925426337941176702644411520597239227437051505956859 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (124727462315955472286905804559866288535483874803626972767770129212930424996065318151061331392867555296789820810189847925426337941176702644411520597239227437051505956859 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G034082P01AtanSeries.hi) = q11EdgeS005G034082P01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G034082P01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_ed757757ac2ff6ce : q11EdgeS005G034082P01AtanPositive.lo = N3.frac (220403889906911792013276189697485444566859100543592830534037845463449392045461441303674870783046007351009981403685402509601577528525363768262426200289858201225501976581) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G034082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_34f53c73b8d7c46b : q11EdgeS005G034082P01AtanPositive.hi = N3.frac (220403889907111718848002454293748338494883177710725126036342959561092261120860056108366524526966492068181266209947984079525527915243762053645947631344781922152327829499) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G034082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P01AtanPositive_exact : atanP q11EdgeS005G034082P01AtanMagnitude = q11EdgeS005G034082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G034082P01AtanMagnitude q11EdgeS005G034082P01AtanReduced q11EdgeS005G034082P01AtanShifted q11EdgeS005G034082P01AtanPositive
    q11EdgeS005G034082P01AtanReduced_exact q11EdgeS005G034082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G034082P01AtanMagnitude = N3.frac (66102006225569585428753) (42152531744725000000000) := by simp only [q11EdgeS005G034082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (42152531744725000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 42152531744725000000000 < (66102006225569585428753 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G034082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G034082P01AtanShifted.lo = N3.frac (124727462315755545453278127178048581092323735505369936454859121391352740494810849637356590695627823254292904663399883510509375086586146244405541776063003253715475736581) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_715d6c078a42bf2e
  have hBridge24 : q11EdgeS005G034082P01AtanShifted.hi = N3.frac (124727462315955472286905804559866288535483874803626972767770129212930424996065318151061331392867555296789820810189847925426337941176702644411520597239227437051505956859) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1d49a95d214be3f4
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (124727462315955472286905804559866288535483874803626972767770129212930424996065318151061331392867555296789820810189847925426337941176702644411520597239227437051505956859 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (220403889906911792013276189697485444566859100543592830534037845463449392045461441303674870783046007351009981403685402509601577528525363768262426200289858201225501976581 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G034082P01AtanShifted.hi) = N3.frac (220403889906911792013276189697485444566859100543592830534037845463449392045461441303674870783046007351009981403685402509601577528525363768262426200289858201225501976581) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (124727462315755545453278127178048581092323735505369936454859121391352740494810849637356590695627823254292904663399883510509375086586146244405541776063003253715475736581 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (220403889907111718848002454293748338494883177710725126036342959561092261120860056108366524526966492068181266209947984079525527915243762053645947631344781922152327829499 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G034082P01AtanShifted.lo) = N3.frac (220403889907111718848002454293748338494883177710725126036342959561092261120860056108366524526966492068181266209947984079525527915243762053645947631344781922152327829499) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G034082P01AtanPositive.lo = N3.frac (220403889906911792013276189697485444566859100543592830534037845463449392045461441303674870783046007351009981403685402509601577528525363768262426200289858201225501976581) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ed757757ac2ff6ce
  have hBridge46 : q11EdgeS005G034082P01AtanPositive.hi = N3.frac (220403889907111718848002454293748338494883177710725126036342959561092261120860056108366524526966492068181266209947984079525527915243762053645947631344781922152327829499) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_34f53c73b8d7c46b
  have hInt47 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (220403889906911792013276189697485444566859100543592830534037845463449392045461441303674870783046007351009981403685402509601577528525363768262426200289858201225501976581 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (220403889906911792013276189697485444566859100543592830534037845463449392045461441303674870783046007351009981403685402509601577528525363768262426200289858201225501976581 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G034082P01AtanShifted.hi) = q11EdgeS005G034082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (220403889907111718848002454293748338494883177710725126036342959561092261120860056108366524526966492068181266209947984079525527915243762053645947631344781922152327829499 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (220403889907111718848002454293748338494883177710725126036342959561092261120860056108366524526966492068181266209947984079525527915243762053645947631344781922152327829499 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G034082P01AtanShifted.lo) = q11EdgeS005G034082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G034082P01AtanValue_exact : atanI q11EdgeS005G034082P01AtanArgument = q11EdgeS005G034082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G034082P01AtanArgument q11EdgeS005G034082P01AtanMagnitude q11EdgeS005G034082P01AtanPositive q11EdgeS005G034082P01AtanValue
    q11EdgeS005G034082P01AtanMagnitude_exact q11EdgeS005G034082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G034082P01AtanArgument = N3.frac (-66102006225569585428753) (42152531744725000000000) := by simp only [q11EdgeS005G034082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (42152531744725000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-66102006225569585428753 : Int) * 1 < (0 : Int) * 42152531744725000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G034082P01AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G034082P01AtanPositive.lo = N3.frac (220403889906911792013276189697485444566859100543592830534037845463449392045461441303674870783046007351009981403685402509601577528525363768262426200289858201225501976581) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ed757757ac2ff6ce
  have hBridge10 : q11EdgeS005G034082P01AtanPositive.hi = N3.frac (220403889907111718848002454293748338494883177710725126036342959561092261120860056108366524526966492068181266209947984079525527915243762053645947631344781922152327829499) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_34f53c73b8d7c46b
  have hBridge11 : (-q11EdgeS005G034082P01AtanPositive.hi) = N3.frac (-220403889907111718848002454293748338494883177710725126036342959561092261120860056108366524526966492068181266209947984079525527915243762053645947631344781922152327829499) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (220403889907111718848002454293748338494883177710725126036342959561092261120860056108366524526966492068181266209947984079525527915243762053645947631344781922152327829499) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-1102946750943 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) ≤ (-220403889907111718848002454293748338494883177710725126036342959561092261120860056108366524526966492068181266209947984079525527915243762053645947631344781922152327829499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 37142540030625934355061620842235816189201924855640916086103412445412060361629461949134097081643818173912817948762260815049486142630860794487584794555914759969519435776 rfl
  have hInt14 : (-220403889907111718848002454293748338494883177710725126036342959561092261120860056108366524526966492068181266209947984079525527915243762053645947631344781922152327829499 : Int) * 1099511627776 < ((-1102946750943 : Int)+1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 182574902858411362617725952932816021689619330357395998742725845751970548974521072985739634812879612827484688476806116260459035833109046723671541733444085240030480564223 rfl
  have hBridge15 : (rdn (-q11EdgeS005G034082P01AtanPositive.hi)) = N3.frac (-1102946750943) 1099511627776 := root129_rdn_cert (-1102946750943 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G034082P01AtanPositive.lo) = N3.frac (-220403889906911792013276189697485444566859100543592830534037845463449392045461441303674870783046007351009981403685402509601577528525363768262426200289858201225501976581) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (220403889906911792013276189697485444566859100543592830534037845463449392045461441303674870783046007351009981403685402509601577528525363768262426200289858201225501976581) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-1102946750941 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (-220403889906911792013276189697485444566859100543592830534037845463449392045461441303674870783046007351009981403685402509601577528525363768262426200289858201225501976581 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 37246976627567146999367996297363647664245703321543562965990536058412490987611456753637180475050722711583172350254137968551753856413990382508595522324963686719258886143 rfl
  have hInt19 : (-220403889906911792013276189697485444566859100543592830534037845463449392045461441303674870783046007351009981403685402509601577528525363768262426200289858201225501976581 : Int) * 1099511627776 ≤ (-1102946750941 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 182470466261470149973419577477688190214575551891493351862838722138970118348539078181236551419472708289814334075314239106956768119325917135650531005675036313280741113856 rfl
  have hBridge20 : (rup (-q11EdgeS005G034082P01AtanPositive.lo)) = N3.frac (-1102946750941) 1099511627776 := root129_rup_cert (-1102946750941 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G034082P01AtanValue.lo = N3.frac (-1102946750943) (1099511627776) := by simp only [q11EdgeS005G034082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G034082P01AtanValue.hi = N3.frac (-1102946750941) (1099511627776) := by simp only [q11EdgeS005G034082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1102946750943 : Int) * 1099511627776 = (-1102946750943 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G034082P01AtanPositive.hi)) = q11EdgeS005G034082P01AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1102946750941 : Int) * 1099511627776 = (-1102946750941 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G034082P01AtanPositive.lo)) = q11EdgeS005G034082P01AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G034082P01 : EV := ⟨⟨((243789753199 : Rat) / 549755813888), ((243789753201 : Rat) / 549755813888)⟩, ⟨((-1243920254419 : Rat) / 2199023255552), ((-1243920254407 : Rat) / 2199023255552)⟩, ⟨((-1102946750943 : Rat) / 1099511627776), ((-1102946750941 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G034082P01AtU_exact : edge q11EdgeS005G034082P01U q11EdgeS005G034082Y = q11EdgeS005G034082P01 := by
  refine q11Edge082_exact q11EdgeS005G034082P01U q11EdgeS005G034082Y q11EdgeS005G034082P01LogArgument q11EdgeS005G034082P01AtanArgument q11EdgeS005G034082P01LogValue q11EdgeS005G034082P01AtanValue q11EdgeS005G034082P01
    q11EdgeS005G034082P01LogArgument_exact q11EdgeS005G034082P01AtanArgument_exact q11EdgeS005G034082P01LogValue_exact q11EdgeS005G034082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G034082P01U = N3.frac (-66102006225569585428753) (138030286034976362202500) := by simp only [q11EdgeS005G034082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G034082Y = N3.frac (16861012697890000000) (55212114413990544881) := by simp only [q11EdgeS005G034082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (138030286034976362202500 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-66102006225569585428753 : Int) * 1 < (0 : Int) * 138030286034976362202500 := by decide +kernel
  have hBridge19 : q11EdgeS005G034082P01U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (55212114413990544881 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 55212114413990544881 ≤ (16861012697890000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G034082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G034082P01LogValue.lo = N3.frac (-1243920254419) (1099511627776) := by simp only [q11EdgeS005G034082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G034082P01LogValue.hi = N3.frac (-1243920254407) (1099511627776) := by simp only [q11EdgeS005G034082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-1243920254419 : Int) * (2199023255552 : Int) = (-1243920254419 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P01LogValue.lo) = N3.frac (-1243920254419) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-1243920254407 : Int) * (2199023255552 : Int) = (-1243920254407 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P01LogValue.hi) = N3.frac (-1243920254407) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G034082P01AtanValue.lo = N3.frac (-1102946750943) (1099511627776) := by simp only [q11EdgeS005G034082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G034082P01AtanValue.hi = N3.frac (-1102946750941) (1099511627776) := by simp only [q11EdgeS005G034082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-1243920254407 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-3442943509959 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P01LogValue.hi) - (1 : Rat)) = N3.frac (-3442943509959) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (138030286034976362202500 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (303531808961407481749907471073280000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-66102006225569585428753 : Int) * (-3442943509959 : Int) * (303531808961407481749907471073280000 : Int) = (227585473329594217950067355740451127 : Int) * 138030286034976362202500 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G034082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P01LogValue.hi) - (1 : Rat))) = N3.frac (227585473329594217950067355740451127) (303531808961407481749907471073280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (474268451502199190234230423552 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (16861012697890000000 : Int) * (-1102946750943 : Int) * (474268451502199190234230423552 : Int) = (-145287493537081580715705234375 : Int) * 55212114413990544881 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G034082Y * q11EdgeS005G034082P01AtanValue.lo) = N3.frac (-145287493537081580715705234375) (474268451502199190234230423552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (303531808961407481749907471073280000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (474268451502199190234230423552 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (303531808961407481749907471073280000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((227585473329594217950067355740451127 : Int) * 474268451502199190234230423552 + (-145287493537081580715705234375 : Int) * 303531808961407481749907471073280000) * (303531808961407481749907471073280000 : Int) = (134601477465862006292016005740451127 : Int) * 303531808961407481749907471073280000 * 474268451502199190234230423552 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G034082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G034082Y * q11EdgeS005G034082P01AtanValue.lo)) = N3.frac (134601477465862006292016005740451127) (303531808961407481749907471073280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-1243920254419 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-3442943509971 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P01LogValue.lo) - (1 : Rat)) = N3.frac (-3442943509971) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (138030286034976362202500 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (303531808961407481749907471073280000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-66102006225569585428753 : Int) * (-3442943509971 : Int) * (303531808961407481749907471073280000 : Int) = (227585473330387442024774190765596163 : Int) * 138030286034976362202500 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G034082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P01LogValue.lo) - (1 : Rat))) = N3.frac (227585473330387442024774190765596163) (303531808961407481749907471073280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (474268451502199190234230423552 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (16861012697890000000 : Int) * (-1102946750941 : Int) * (474268451502199190234230423552 : Int) = (-145287493536818127392300703125 : Int) * 55212114413990544881 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G034082Y * q11EdgeS005G034082P01AtanValue.hi) = N3.frac (-145287493536818127392300703125) (474268451502199190234230423552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (303531808961407481749907471073280000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (474268451502199190234230423552 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (23348600689339037057685190082560000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((227585473330387442024774190765596163 : Int) * 474268451502199190234230423552 + (-145287493536818127392300703125 : Int) * 303531808961407481749907471073280000) * (23348600689339037057685190082560000 : Int) = (10353959805140295422592441597353551 : Int) * 303531808961407481749907471073280000 * 474268451502199190234230423552 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G034082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G034082Y * q11EdgeS005G034082P01AtanValue.hi)) = N3.frac (10353959805140295422592441597353551) (23348600689339037057685190082560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (303531808961407481749907471073280000 : Nat) := by decide +kernel
  have hInt79 : (487579506398 : Int) * 303531808961407481749907471073280000 ≤ (134601477465862006292016005740451127 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (134601477465862006292016005740451127 : Int) * 1099511627776 < ((487579506398 : Int)+1) * 303531808961407481749907471073280000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G034082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G034082Y * q11EdgeS005G034082P01AtanValue.lo))) = N3.frac (487579506398) 1099511627776 := root129_rdn_cert (487579506398 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (23348600689339037057685190082560000 : Nat) := by decide +kernel
  have hInt83 : ((487579506402 : Int)-1) * 23348600689339037057685190082560000 < (10353959805140295422592441597353551 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (10353959805140295422592441597353551 : Int) * 1099511627776 ≤ (487579506402 : Int) * 23348600689339037057685190082560000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G034082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G034082Y * q11EdgeS005G034082P01AtanValue.hi))) = N3.frac (487579506402) 1099511627776 := root129_rup_cert (487579506402 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G034082P01.g.lo = N3.frac (243789753199) (549755813888) := by simp only [q11EdgeS005G034082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (487579506398 : Int) * 549755813888 = (243789753199 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G034082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G034082Y * q11EdgeS005G034082P01AtanValue.lo))) = q11EdgeS005G034082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G034082P01.g.hi = N3.frac (243789753201) (549755813888) := by simp only [q11EdgeS005G034082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (487579506402 : Int) * 549755813888 = (243789753201 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G034082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G034082Y * q11EdgeS005G034082P01AtanValue.hi))) = q11EdgeS005G034082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G034082P01.l.lo = N3.frac (-1243920254419) (2199023255552) := by simp only [q11EdgeS005G034082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-1243920254419 : Int) * 2199023255552 = (-1243920254419 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P01LogValue.lo) = q11EdgeS005G034082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G034082P01.l.hi = N3.frac (-1243920254407) (2199023255552) := by simp only [q11EdgeS005G034082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-1243920254407 : Int) * 2199023255552 = (-1243920254407 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P01LogValue.hi) = q11EdgeS005G034082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G034082P01.a.lo = N3.frac (-1102946750943) (1099511627776) := by simp only [q11EdgeS005G034082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-1102946750943 : Int) * 1099511627776 = (-1102946750943 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G034082P01AtanValue.lo = q11EdgeS005G034082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G034082P01.a.hi = N3.frac (-1102946750941) (1099511627776) := by simp only [q11EdgeS005G034082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-1102946750941 : Int) * 1099511627776 = (-1102946750941 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G034082P01AtanValue.hi = q11EdgeS005G034082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G034082P01_exact : edge (q11EdgeS005G034082X - pinnedEdge 1) q11EdgeS005G034082Y = q11EdgeS005G034082P01 := by
  rw [q11EdgeS005G034082P01U_exact]
  exact q11EdgeS005G034082P01AtU_exact

end Li2Lean.P0.Q11Data
end
