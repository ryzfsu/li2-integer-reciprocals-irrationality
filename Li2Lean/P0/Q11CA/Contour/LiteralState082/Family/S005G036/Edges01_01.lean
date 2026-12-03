/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G036.Coordinates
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

def q11EdgeS005G036082P01U : Rat := ((-171976670994030729782473 : Rat) / 339619518267385243302500)
def q11EdgeS005G036082P01LogArgument : Rat := ((33995696530554077945422754186695854837897995729 : Rat) / 115341417188170818972910424725937121106506250000)
def q11EdgeS005G036082P01AtanArgument : Rat := ((-24568095856290104254639 : Rat) / 9497283354175000000000)
theorem q11EdgeS005G036082P01U_exact : q11EdgeS005G036082X - pinnedEdge 1 = q11EdgeS005G036082P01U := by
  have hBridge1 : q11EdgeS005G036082X = N3.frac (-89238703287522527088071) (679239036534770486605000) := by simp only [q11EdgeS005G036082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (339619518267385243302500 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-89238703287522527088071 : Int) * 32 - (12 : Int) * 679239036534770486605000) * (339619518267385243302500 : Int) = (-171976670994030729782473 : Int) * 679239036534770486605000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G036082X - pinnedEdge 1) = N3.frac (-171976670994030729782473) (339619518267385243302500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G036082P01U = N3.frac (-171976670994030729782473) (339619518267385243302500) := by simp only [q11EdgeS005G036082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (339619518267385243302500 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (339619518267385243302500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-171976670994030729782473 : Int) * 339619518267385243302500 = (-171976670994030729782473 : Int) * 339619518267385243302500 := by decide +kernel
  have hBridge12 : (q11EdgeS005G036082X - pinnedEdge 1) = q11EdgeS005G036082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G036082P01LogArgument_exact : q11EdgeS005G036082P01U ^ 2 + q11EdgeS005G036082Y ^ 2 = q11EdgeS005G036082P01LogArgument := by
  have hBridge1 : q11EdgeS005G036082P01U = N3.frac (-171976670994030729782473) (339619518267385243302500) := by simp only [q11EdgeS005G036082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (339619518267385243302500 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (339619518267385243302500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (115341417188170818972910424725937121106506250000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-171976670994030729782473 : Int) * (-171976670994030729782473 : Int) * (115341417188170818972910424725937121106506250000 : Int) = (29575975366189090559416153561695854837897995729 : Int) * 339619518267385243302500 * 339619518267385243302500 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082P01U * q11EdgeS005G036082P01U) = N3.frac (29575975366189090559416153561695854837897995729) (115341417188170818972910424725937121106506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P01U ^ 2) = (q11EdgeS005G036082P01U * q11EdgeS005G036082P01U) := pow_two q11EdgeS005G036082P01U
  have hBridge8 : (q11EdgeS005G036082P01U ^ 2) = N3.frac (29575975366189090559416153561695854837897995729) (115341417188170818972910424725937121106506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082Y = N3.frac (26592393391690000000) (135847807306954097321) := by simp only [q11EdgeS005G036082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (135847807306954097321 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (135847807306954097321 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (18454626750107331035665667956149939377041 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (26592393391690000000 : Int) * (26592393391690000000 : Int) * (18454626750107331035665667956149939377041 : Int) = (707155386298397981761056100000000000000 : Int) * 135847807306954097321 * 135847807306954097321 := by decide +kernel
  have hBridge14 : (q11EdgeS005G036082Y * q11EdgeS005G036082Y) = N3.frac (707155386298397981761056100000000000000) (18454626750107331035665667956149939377041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G036082Y ^ 2) = (q11EdgeS005G036082Y * q11EdgeS005G036082Y) := pow_two q11EdgeS005G036082Y
  have hBridge16 : (q11EdgeS005G036082Y ^ 2) = N3.frac (707155386298397981761056100000000000000) (18454626750107331035665667956149939377041) := hBridge15.trans hBridge14
  have hInt17 : (115341417188170818972910424725937121106506250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (18454626750107331035665667956149939377041 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (115341417188170818972910424725937121106506250000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((29575975366189090559416153561695854837897995729 : Int) * 18454626750107331035665667956149939377041 + (707155386298397981761056100000000000000 : Int) * 115341417188170818972910424725937121106506250000) * (115341417188170818972910424725937121106506250000 : Int) = (33995696530554077945422754186695854837897995729 : Int) * 115341417188170818972910424725937121106506250000 * 18454626750107331035665667956149939377041 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G036082P01U ^ 2) + (q11EdgeS005G036082Y ^ 2)) = N3.frac (33995696530554077945422754186695854837897995729) (115341417188170818972910424725937121106506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G036082P01LogArgument = N3.frac (33995696530554077945422754186695854837897995729) (115341417188170818972910424725937121106506250000) := by simp only [q11EdgeS005G036082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (115341417188170818972910424725937121106506250000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (115341417188170818972910424725937121106506250000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (33995696530554077945422754186695854837897995729 : Int) * 115341417188170818972910424725937121106506250000 = (33995696530554077945422754186695854837897995729 : Int) * 115341417188170818972910424725937121106506250000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G036082P01U ^ 2) + (q11EdgeS005G036082Y ^ 2)) = q11EdgeS005G036082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G036082P01AtanArgument_exact : q11EdgeS005G036082P01U / q11EdgeS005G036082Y = q11EdgeS005G036082P01AtanArgument := by
  have hBridge1 : q11EdgeS005G036082P01U = N3.frac (-171976670994030729782473) (339619518267385243302500) := by simp only [q11EdgeS005G036082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082Y = N3.frac (26592393391690000000) (135847807306954097321) := by simp only [q11EdgeS005G036082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (339619518267385243302500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (135847807306954097321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (9497283354175000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (26592393391690000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-171976670994030729782473 : Int) * 135847807306954097321 * (9497283354175000000000 : Int) = (-24568095856290104254639 : Int) * 339619518267385243302500 * (26592393391690000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082P01U / q11EdgeS005G036082Y) = N3.frac (-24568095856290104254639) (9497283354175000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G036082P01AtanArgument = N3.frac (-24568095856290104254639) (9497283354175000000000) := by simp only [q11EdgeS005G036082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (9497283354175000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (9497283354175000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-24568095856290104254639 : Int) * 9497283354175000000000 = (-24568095856290104254639 : Int) * 9497283354175000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G036082P01U / q11EdgeS005G036082Y) = q11EdgeS005G036082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G036082P01LogK : Int := -2
def q11EdgeS005G036082P01LogDown : Rat := ((1296278979083 : Rat) / 1099511627776)
def q11EdgeS005G036082P01LogUp : Rat := ((324069744771 : Rat) / 274877906944)
def q11EdgeS005G036082P01LogY : Rat := ((196767351307 : Rat) / 2395790606859)
theorem q11EdgeS005G036082P01LogK_exact : logRed q11EdgeS005G036082P01LogArgument = q11EdgeS005G036082P01LogK := by
  have hBridge1 : q11EdgeS005G036082P01LogArgument = N3.frac (33995696530554077945422754186695854837897995729) (115341417188170818972910424725937121106506250000) := by simp only [q11EdgeS005G036082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (115341417188170818972910424725937121106506250000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (38178748830228704794323178315883969820028794369 : Int) * 33995696530554077945422754186695854837897995729 + (-11252793582649103029601576937625635467801759501 : Int) * 115341417188170818972910424725937121106506250000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G036082P01LogArgument.num = (33995696530554077945422754186695854837897995729 : Int) ∧ q11EdgeS005G036082P01LogArgument.den = (115341417188170818972910424725937121106506250000 : Nat) := N3.canonical hInt2 (38178748830228704794323178315883969820028794369) (-11252793582649103029601576937625635467801759501) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 154 ≤ 33995696530554077945422754186695854837897995729 := by decide +kernel
  have hInt6 : (33995696530554077945422754186695854837897995729 : Nat) < 2 ^ (154 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 33995696530554077945422754186695854837897995729 = 154 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 156 ≤ 115341417188170818972910424725937121106506250000 := by decide +kernel
  have hInt9 : (115341417188170818972910424725937121106506250000 : Nat) < 2 ^ (156 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 115341417188170818972910424725937121106506250000 = 156 := N3.log2 hInt8 hInt9
  have hInt11 : (-2 : Int) < 0 := by decide +kernel
  have hInt12 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge13 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge13]
  have hBridge16 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge15
  have hBridge17 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge16.trans hBridge14
  have hInt18 : (115341417188170818972910424725937121106506250000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (28835354297042704743227606181484280276626562500 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (33995696530554077945422754186695854837897995729 : Int) * 4 * (28835354297042704743227606181484280276626562500 : Int) = (33995696530554077945422754186695854837897995729 : Int) * 115341417188170818972910424725937121106506250000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G036082P01LogArgument / pow2z (-2 : Int)) = N3.frac (33995696530554077945422754186695854837897995729) (28835354297042704743227606181484280276626562500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (28835354297042704743227606181484280276626562500 : Int) := by decide +kernel
  have hInt41 : 0 < (3 : Int) := by decide +kernel
  have hInt42 : (33995696530554077945422754186695854837897995729 : Int) * 3 ≤ (4 : Int) * 28835354297042704743227606181484280276626562500 := by decide +kernel
  have hBridge43 : (q11EdgeS005G036082P01LogArgument / pow2z (-2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : 0 < (28835354297042704743227606181484280276626562500 : Int) := by decide +kernel
  have hInt46 : (2 : Int) * 28835354297042704743227606181484280276626562500 ≤ (33995696530554077945422754186695854837897995729 : Int) * 3 := by decide +kernel
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G036082P01LogArgument / pow2z (-2 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (154 : Int) - 156 = -2 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G036082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G036082P01LogArgument.den : Int) = -2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 33995696530554077945422754186695854837897995729 : Int) - (Nat.log2 115341417188170818972910424725937121106506250000 : Int)) = -2
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS005G036082P01LogArgument (-2) he hBridge43 hBridge47
theorem q11EdgeS005G036082P01LogDown_exact : rdn (q11EdgeS005G036082P01LogArgument / pow2z q11EdgeS005G036082P01LogK) = q11EdgeS005G036082P01LogDown := by
  have hInt1 : (-2 : Int) < 0 := by decide +kernel
  have hInt2 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS005G036082P01LogK = pow2z (-2 : Int) := by simp only [q11EdgeS005G036082P01LogK]
  have hBridge9 : pow2z q11EdgeS005G036082P01LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G036082P01LogArgument = N3.frac (33995696530554077945422754186695854837897995729) (115341417188170818972910424725937121106506250000) := by simp only [q11EdgeS005G036082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (115341417188170818972910424725937121106506250000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (28835354297042704743227606181484280276626562500 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (33995696530554077945422754186695854837897995729 : Int) * 4 * (28835354297042704743227606181484280276626562500 : Int) = (33995696530554077945422754186695854837897995729 : Int) * 115341417188170818972910424725937121106506250000 * (1 : Int) := by decide +kernel
  have hBridge16 : (q11EdgeS005G036082P01LogArgument / pow2z q11EdgeS005G036082P01LogK) = N3.frac (33995696530554077945422754186695854837897995729) (28835354297042704743227606181484280276626562500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (28835354297042704743227606181484280276626562500 : Nat) := by decide +kernel
  have hInt18 : (1296278979083 : Int) * 28835354297042704743227606181484280276626562500 ≤ (33995696530554077945422754186695854837897995729 : Int) * 1099511627776 := by decide +kernel
  have hInt19 : (33995696530554077945422754186695854837897995729 : Int) * 1099511627776 < ((1296278979083 : Int)+1) * 28835354297042704743227606181484280276626562500 := by decide +kernel
  have hBridge20 : (rdn (q11EdgeS005G036082P01LogArgument / pow2z q11EdgeS005G036082P01LogK)) = N3.frac (1296278979083) 1099511627776 := root129_rdn_cert (1296278979083 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G036082P01LogDown = N3.frac (1296278979083) (1099511627776) := by simp only [q11EdgeS005G036082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1296278979083 : Int) * 1099511627776 = (1296278979083 : Int) * 1099511627776 := by decide +kernel
  have hBridge25 : (rdn (q11EdgeS005G036082P01LogArgument / pow2z q11EdgeS005G036082P01LogK)) = q11EdgeS005G036082P01LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS005G036082P01LogUp_exact : rup (q11EdgeS005G036082P01LogArgument / pow2z q11EdgeS005G036082P01LogK) = q11EdgeS005G036082P01LogUp := by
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
  have hBridge15 : pow2z q11EdgeS005G036082P01LogK = pow2z (-2 : Int) := by simp only [q11EdgeS005G036082P01LogK]
  have hBridge16 : pow2z q11EdgeS005G036082P01LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS005G036082P01LogArgument = N3.frac (33995696530554077945422754186695854837897995729) (115341417188170818972910424725937121106506250000) := by simp only [q11EdgeS005G036082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (115341417188170818972910424725937121106506250000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (28835354297042704743227606181484280276626562500 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (33995696530554077945422754186695854837897995729 : Int) * 4 * (28835354297042704743227606181484280276626562500 : Int) = (33995696530554077945422754186695854837897995729 : Int) * 115341417188170818972910424725937121106506250000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G036082P01LogArgument / pow2z q11EdgeS005G036082P01LogK) = N3.frac (33995696530554077945422754186695854837897995729) (28835354297042704743227606181484280276626562500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (28835354297042704743227606181484280276626562500 : Nat) := by decide +kernel
  have hInt25 : ((1296278979084 : Int)-1) * 28835354297042704743227606181484280276626562500 < (33995696530554077945422754186695854837897995729 : Int) * 1099511627776 := by decide +kernel
  have hInt26 : (33995696530554077945422754186695854837897995729 : Int) * 1099511627776 ≤ (1296278979084 : Int) * 28835354297042704743227606181484280276626562500 := by decide +kernel
  have hBridge27 : (rup (q11EdgeS005G036082P01LogArgument / pow2z q11EdgeS005G036082P01LogK)) = N3.frac (1296278979084) 1099511627776 := root129_rup_cert (1296278979084 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS005G036082P01LogUp = N3.frac (324069744771) (274877906944) := by simp only [q11EdgeS005G036082P01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt29 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1296278979084 : Int) * 274877906944 = (324069744771 : Int) * 1099511627776 := by decide +kernel
  have hBridge32 : (rup (q11EdgeS005G036082P01LogArgument / pow2z q11EdgeS005G036082P01LogK)) = q11EdgeS005G036082P01LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS005G036082P01LogY_exact : logCoordinate q11EdgeS005G036082P01LogDown = q11EdgeS005G036082P01LogY := by
  have hBridge1 : q11EdgeS005G036082P01LogDown = N3.frac (1296278979083) (1099511627776) := by simp only [q11EdgeS005G036082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1296278979083 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (196767351307 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G036082P01LogDown - (1 : Rat)) = N3.frac (196767351307) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1296278979083 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2395790606859 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G036082P01LogDown + (1 : Rat)) = N3.frac (2395790606859) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2395790606859 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2395790606859 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (196767351307 : Int) * 1099511627776 * (2395790606859 : Int) = (196767351307 : Int) * 1099511627776 * (2395790606859 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G036082P01LogDown - (1 : Rat)) / (q11EdgeS005G036082P01LogDown + (1 : Rat))) = N3.frac (196767351307) (2395790606859) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G036082P01LogDown = ((q11EdgeS005G036082P01LogDown - (1 : Rat)) / (q11EdgeS005G036082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G036082P01LogDown = N3.frac (196767351307) (2395790606859) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G036082P01LogY = N3.frac (196767351307) (2395790606859) := by simp only [q11EdgeS005G036082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2395790606859 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2395790606859 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (196767351307 : Int) * 2395790606859 = (196767351307 : Int) * 2395790606859 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G036082P01LogDown = q11EdgeS005G036082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G036082P01LogH0 : Rat := ((267107549392782540103393116083384093745002865089363439037213563993589616661963738706878895166050286452906529435391459931823308 : Rat) / 266505881916687776025820112815052556687361408753231885057322150779689273241358842900319030350099009182451686596695135989773265)
def q11EdgeS005G036082P01LogH1 : Rat := ((15539980037326598570762234079101065437288858714303574370696636226680018346026899021659992198442482707 : Rat) / 46431111781400988818751811551353439514725585002036469265004280596882876053979639913561203282977111065)
def q11EdgeS005G036082P01LogH2 : Rat := ((1625697806105219036676328507245940915349108657603273088161039757227845783648 : Rat) / 8089307919781267486257124932205290640343317669305109539255115867073944904865)
def q11EdgeS005G036082P01LogH3 : Rat := ((40479082084803004191013804417271407511005274163215 : Rat) / 281866619645528880661106449702764841708493845254933)
def q11EdgeS005G036082P01LogH4 : Rat := ((783782660073028662565172 : Rat) / 7015326550116885608478299)
def q11EdgeS005G036082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G036082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G036082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G036082P01LogP1 : Rat := ((38717390540372354608249 : Rat) / 5739812631913815497845881)
def q11EdgeS005G036082P01LogP2 : Rat := ((1499036330255714689174029125083204266258846001 : Rat) / 32945449049477401635713740874349137342551228666161)
def q11EdgeS005G036082P01LogP3 : Rat := ((58038775032717096773068980890261839987593158094526688631533175262249 : Rat) / 189100704618263395782634089324279521462571062399340222995574137152377932841)
def q11EdgeS005G036082P01LogP4 : Rat := ((2247109919426520118438444704215045264091480171265366213602728314051231189107481784233692001 : Rat) / 1085402613071711426931860529771898586058520168878774606194905260706352946716407166810521635186477921)
def q11EdgeS005G036082P01LogP5 : Rat := ((87002232337581233992488822416731155793066117935909855514247959407724851872799092707648114644514310469699279916249 : Rat) / 6230007629221272686317872767105124701782474490335290819521816511732995997849946976890574735456859954914455011351314867293401)
def q11EdgeS005G036082P01LogP6 : Rat := ((3368499407298345437601161703996773966705217571104800687434691725526336174185923916603155759730592773488759422846010259442512289924538001 : Rat) / 35759076487123703182103101095914327431951338608779768371093690575349582319651602242472264587192987390072409648198059907953888399264100850896306331281)
theorem q11EdgeS005G036082P01LogH6_exact : hsum (q11EdgeS005G036082P01LogY ^ 2) 6 0 = q11EdgeS005G036082P01LogH6 := by
  have hBridge1 : q11EdgeS005G036082P01LogY = N3.frac (196767351307) (2395790606859) := by simp only [q11EdgeS005G036082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2395790606859 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2395790606859 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5739812631913815497845881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (196767351307 : Int) * (196767351307 : Int) * (5739812631913815497845881 : Int) = (38717390540372354608249 : Int) * 2395790606859 * 2395790606859 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082P01LogY * q11EdgeS005G036082P01LogY) = N3.frac (38717390540372354608249) (5739812631913815497845881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P01LogY ^ 2) = (q11EdgeS005G036082P01LogY * q11EdgeS005G036082P01LogY) := pow_two q11EdgeS005G036082P01LogY
  have hBridge8 : (q11EdgeS005G036082P01LogY ^ 2) = N3.frac (38717390540372354608249) (5739812631913815497845881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082P01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G036082P01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G036082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G036082P01LogH5_exact : hsum (q11EdgeS005G036082P01LogY ^ 2) 5 1 = q11EdgeS005G036082P01LogH5 := by
  have hBridge1 : q11EdgeS005G036082P01LogY = N3.frac (196767351307) (2395790606859) := by simp only [q11EdgeS005G036082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2395790606859 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2395790606859 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5739812631913815497845881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (196767351307 : Int) * (196767351307 : Int) * (5739812631913815497845881 : Int) = (38717390540372354608249 : Int) * 2395790606859 * 2395790606859 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082P01LogY * q11EdgeS005G036082P01LogY) = N3.frac (38717390540372354608249) (5739812631913815497845881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P01LogY ^ 2) = (q11EdgeS005G036082P01LogY * q11EdgeS005G036082P01LogY) := pow_two q11EdgeS005G036082P01LogY
  have hBridge8 : (q11EdgeS005G036082P01LogY ^ 2) = N3.frac (38717390540372354608249) (5739812631913815497845881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082P01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G036082P01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G036082P01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G036082P01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5739812631913815497845881 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (38717390540372354608249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5739812631913815497845881 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G036082P01LogY ^ 2) * q11EdgeS005G036082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G036082P01LogY ^ 2) * q11EdgeS005G036082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G036082P01LogY ^ 2) * q11EdgeS005G036082P01LogH6)) = q11EdgeS005G036082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G036082P01LogY ^ 2) 5 0 q11EdgeS005G036082P01LogH6 q11EdgeS005G036082P01LogH5 q11EdgeS005G036082P01LogH6_exact hBridge32
theorem q11EdgeS005G036082P01LogH4_exact : hsum (q11EdgeS005G036082P01LogY ^ 2) 4 2 = q11EdgeS005G036082P01LogH4 := by
  have hBridge1 : q11EdgeS005G036082P01LogY = N3.frac (196767351307) (2395790606859) := by simp only [q11EdgeS005G036082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2395790606859 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2395790606859 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5739812631913815497845881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (196767351307 : Int) * (196767351307 : Int) * (5739812631913815497845881 : Int) = (38717390540372354608249 : Int) * 2395790606859 * 2395790606859 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082P01LogY * q11EdgeS005G036082P01LogY) = N3.frac (38717390540372354608249) (5739812631913815497845881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P01LogY ^ 2) = (q11EdgeS005G036082P01LogY * q11EdgeS005G036082P01LogY) := pow_two q11EdgeS005G036082P01LogY
  have hBridge8 : (q11EdgeS005G036082P01LogY ^ 2) = N3.frac (38717390540372354608249) (5739812631913815497845881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082P01LogH4 = N3.frac (783782660073028662565172) (7015326550116885608478299) := by simp only [q11EdgeS005G036082P01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G036082P01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G036082P01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5739812631913815497845881 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (63137938951051970476304691 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (38717390540372354608249 : Int) * (1 : Int) * (63137938951051970476304691 : Int) = (38717390540372354608249 : Int) * 5739812631913815497845881 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G036082P01LogY ^ 2) * q11EdgeS005G036082P01LogH5) = N3.frac (38717390540372354608249) (63137938951051970476304691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (63137938951051970476304691 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (7015326550116885608478299 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 63137938951051970476304691 + (38717390540372354608249 : Int) * 9) * (7015326550116885608478299 : Int) = (783782660073028662565172 : Int) * 9 * 63137938951051970476304691 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G036082P01LogY ^ 2) * q11EdgeS005G036082P01LogH5)) = N3.frac (783782660073028662565172) (7015326550116885608478299) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7015326550116885608478299 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (7015326550116885608478299 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (783782660073028662565172 : Int) * 7015326550116885608478299 = (783782660073028662565172 : Int) * 7015326550116885608478299 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G036082P01LogY ^ 2) * q11EdgeS005G036082P01LogH5)) = q11EdgeS005G036082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G036082P01LogY ^ 2) 4 1 q11EdgeS005G036082P01LogH5 q11EdgeS005G036082P01LogH4 q11EdgeS005G036082P01LogH5_exact hBridge32
theorem q11EdgeS005G036082P01LogH3_exact : hsum (q11EdgeS005G036082P01LogY ^ 2) 3 3 = q11EdgeS005G036082P01LogH3 := by
  have hBridge1 : q11EdgeS005G036082P01LogY = N3.frac (196767351307) (2395790606859) := by simp only [q11EdgeS005G036082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2395790606859 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2395790606859 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5739812631913815497845881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (196767351307 : Int) * (196767351307 : Int) * (5739812631913815497845881 : Int) = (38717390540372354608249 : Int) * 2395790606859 * 2395790606859 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082P01LogY * q11EdgeS005G036082P01LogY) = N3.frac (38717390540372354608249) (5739812631913815497845881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P01LogY ^ 2) = (q11EdgeS005G036082P01LogY * q11EdgeS005G036082P01LogY) := pow_two q11EdgeS005G036082P01LogY
  have hBridge8 : (q11EdgeS005G036082P01LogY ^ 2) = N3.frac (38717390540372354608249) (5739812631913815497845881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082P01LogH3 = N3.frac (40479082084803004191013804417271407511005274163215) (281866619645528880661106449702764841708493845254933) := by simp only [q11EdgeS005G036082P01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G036082P01LogH4 = N3.frac (783782660073028662565172) (7015326550116885608478299) := by simp only [q11EdgeS005G036082P01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5739812631913815497845881 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (7015326550116885608478299 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (40266659949361268665872349957537834529784835036419 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (38717390540372354608249 : Int) * (783782660073028662565172 : Int) * (40266659949361268665872349957537834529784835036419 : Int) = (30346019348819360734493494247653283031491303828 : Int) * 5739812631913815497845881 * 7015326550116885608478299 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G036082P01LogY ^ 2) * q11EdgeS005G036082P01LogH4) = N3.frac (30346019348819360734493494247653283031491303828) (40266659949361268665872349957537834529784835036419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (40266659949361268665872349957537834529784835036419 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (281866619645528880661106449702764841708493845254933 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 40266659949361268665872349957537834529784835036419 + (30346019348819360734493494247653283031491303828 : Int) * 7) * (281866619645528880661106449702764841708493845254933 : Int) = (40479082084803004191013804417271407511005274163215 : Int) * 7 * 40266659949361268665872349957537834529784835036419 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G036082P01LogY ^ 2) * q11EdgeS005G036082P01LogH4)) = N3.frac (40479082084803004191013804417271407511005274163215) (281866619645528880661106449702764841708493845254933) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (281866619645528880661106449702764841708493845254933 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (281866619645528880661106449702764841708493845254933 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (40479082084803004191013804417271407511005274163215 : Int) * 281866619645528880661106449702764841708493845254933 = (40479082084803004191013804417271407511005274163215 : Int) * 281866619645528880661106449702764841708493845254933 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G036082P01LogY ^ 2) * q11EdgeS005G036082P01LogH4)) = q11EdgeS005G036082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G036082P01LogY ^ 2) 3 2 q11EdgeS005G036082P01LogH4 q11EdgeS005G036082P01LogH3 q11EdgeS005G036082P01LogH4_exact hBridge32
theorem q11EdgeS005G036082P01LogH2_exact : hsum (q11EdgeS005G036082P01LogY ^ 2) 2 4 = q11EdgeS005G036082P01LogH2 := by
  have hBridge1 : q11EdgeS005G036082P01LogY = N3.frac (196767351307) (2395790606859) := by simp only [q11EdgeS005G036082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2395790606859 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2395790606859 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5739812631913815497845881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (196767351307 : Int) * (196767351307 : Int) * (5739812631913815497845881 : Int) = (38717390540372354608249 : Int) * 2395790606859 * 2395790606859 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082P01LogY * q11EdgeS005G036082P01LogY) = N3.frac (38717390540372354608249) (5739812631913815497845881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P01LogY ^ 2) = (q11EdgeS005G036082P01LogY * q11EdgeS005G036082P01LogY) := pow_two q11EdgeS005G036082P01LogY
  have hBridge8 : (q11EdgeS005G036082P01LogY ^ 2) = N3.frac (38717390540372354608249) (5739812631913815497845881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082P01LogH2 = N3.frac (1625697806105219036676328507245940915349108657603273088161039757227845783648) (8089307919781267486257124932205290640343317669305109539255115867073944904865) := by simp only [q11EdgeS005G036082P01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G036082P01LogH3 = N3.frac (40479082084803004191013804417271407511005274163215) (281866619645528880661106449702764841708493845254933) := by simp only [q11EdgeS005G036082P01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5739812631913815497845881 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (281866619645528880661106449702764841708493845254933 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1617861583956253497251424986441058128068663533861021907851023173414788980973 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (38717390540372354608249 : Int) * (40479082084803004191013804417271407511005274163215 : Int) * (1617861583956253497251424986441058128068663533861021907851023173414788980973 : Int) = (1567244429793107884980704160976557456089024748450236062003316762611360535 : Int) * 5739812631913815497845881 * 281866619645528880661106449702764841708493845254933 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G036082P01LogY ^ 2) * q11EdgeS005G036082P01LogH3) = N3.frac (1567244429793107884980704160976557456089024748450236062003316762611360535) (1617861583956253497251424986441058128068663533861021907851023173414788980973) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1617861583956253497251424986441058128068663533861021907851023173414788980973 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (8089307919781267486257124932205290640343317669305109539255115867073944904865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1617861583956253497251424986441058128068663533861021907851023173414788980973 + (1567244429793107884980704160976557456089024748450236062003316762611360535 : Int) * 5) * (8089307919781267486257124932205290640343317669305109539255115867073944904865 : Int) = (1625697806105219036676328507245940915349108657603273088161039757227845783648 : Int) * 5 * 1617861583956253497251424986441058128068663533861021907851023173414788980973 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G036082P01LogY ^ 2) * q11EdgeS005G036082P01LogH3)) = N3.frac (1625697806105219036676328507245940915349108657603273088161039757227845783648) (8089307919781267486257124932205290640343317669305109539255115867073944904865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8089307919781267486257124932205290640343317669305109539255115867073944904865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8089307919781267486257124932205290640343317669305109539255115867073944904865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1625697806105219036676328507245940915349108657603273088161039757227845783648 : Int) * 8089307919781267486257124932205290640343317669305109539255115867073944904865 = (1625697806105219036676328507245940915349108657603273088161039757227845783648 : Int) * 8089307919781267486257124932205290640343317669305109539255115867073944904865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G036082P01LogY ^ 2) * q11EdgeS005G036082P01LogH3)) = q11EdgeS005G036082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G036082P01LogY ^ 2) 2 3 q11EdgeS005G036082P01LogH3 q11EdgeS005G036082P01LogH2 q11EdgeS005G036082P01LogH3_exact hBridge32
theorem q11EdgeS005G036082P01LogH1_exact : hsum (q11EdgeS005G036082P01LogY ^ 2) 1 5 = q11EdgeS005G036082P01LogH1 := by
  have hBridge1 : q11EdgeS005G036082P01LogY = N3.frac (196767351307) (2395790606859) := by simp only [q11EdgeS005G036082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2395790606859 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2395790606859 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5739812631913815497845881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (196767351307 : Int) * (196767351307 : Int) * (5739812631913815497845881 : Int) = (38717390540372354608249 : Int) * 2395790606859 * 2395790606859 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082P01LogY * q11EdgeS005G036082P01LogY) = N3.frac (38717390540372354608249) (5739812631913815497845881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P01LogY ^ 2) = (q11EdgeS005G036082P01LogY * q11EdgeS005G036082P01LogY) := pow_two q11EdgeS005G036082P01LogY
  have hBridge8 : (q11EdgeS005G036082P01LogY ^ 2) = N3.frac (38717390540372354608249) (5739812631913815497845881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082P01LogH1 = N3.frac (15539980037326598570762234079101065437288858714303574370696636226680018346026899021659992198442482707) (46431111781400988818751811551353439514725585002036469265004280596882876053979639913561203282977111065) := by simp only [q11EdgeS005G036082P01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G036082P01LogH2 = N3.frac (1625697806105219036676328507245940915349108657603273088161039757227845783648) (8089307919781267486257124932205290640343317669305109539255115867073944904865) := by simp only [q11EdgeS005G036082P01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5739812631913815497845881 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (8089307919781267486257124932205290640343317669305109539255115867073944904865 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (46431111781400988818751811551353439514725585002036469265004280596882876053979639913561203282977111065 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (38717390540372354608249 : Int) * (1625697806105219036676328507245940915349108657603273088161039757227845783648 : Int) * (46431111781400988818751811551353439514725585002036469265004280596882876053979639913561203282977111065 : Int) = (62942776859602297844963561983252265713663713624751282361876027719059661367019050472924437450112352 : Int) * 5739812631913815497845881 * 8089307919781267486257124932205290640343317669305109539255115867073944904865 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G036082P01LogY ^ 2) * q11EdgeS005G036082P01LogH2) = N3.frac (62942776859602297844963561983252265713663713624751282361876027719059661367019050472924437450112352) (46431111781400988818751811551353439514725585002036469265004280596882876053979639913561203282977111065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (46431111781400988818751811551353439514725585002036469265004280596882876053979639913561203282977111065 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (46431111781400988818751811551353439514725585002036469265004280596882876053979639913561203282977111065 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 46431111781400988818751811551353439514725585002036469265004280596882876053979639913561203282977111065 + (62942776859602297844963561983252265713663713624751282361876027719059661367019050472924437450112352 : Int) * 3) * (46431111781400988818751811551353439514725585002036469265004280596882876053979639913561203282977111065 : Int) = (15539980037326598570762234079101065437288858714303574370696636226680018346026899021659992198442482707 : Int) * 3 * 46431111781400988818751811551353439514725585002036469265004280596882876053979639913561203282977111065 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G036082P01LogY ^ 2) * q11EdgeS005G036082P01LogH2)) = N3.frac (15539980037326598570762234079101065437288858714303574370696636226680018346026899021659992198442482707) (46431111781400988818751811551353439514725585002036469265004280596882876053979639913561203282977111065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (46431111781400988818751811551353439514725585002036469265004280596882876053979639913561203282977111065 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (46431111781400988818751811551353439514725585002036469265004280596882876053979639913561203282977111065 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (15539980037326598570762234079101065437288858714303574370696636226680018346026899021659992198442482707 : Int) * 46431111781400988818751811551353439514725585002036469265004280596882876053979639913561203282977111065 = (15539980037326598570762234079101065437288858714303574370696636226680018346026899021659992198442482707 : Int) * 46431111781400988818751811551353439514725585002036469265004280596882876053979639913561203282977111065 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G036082P01LogY ^ 2) * q11EdgeS005G036082P01LogH2)) = q11EdgeS005G036082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G036082P01LogY ^ 2) 1 4 q11EdgeS005G036082P01LogH2 q11EdgeS005G036082P01LogH1 q11EdgeS005G036082P01LogH2_exact hBridge32
theorem q11EdgeS005G036082P01LogH0_exact : hsum (q11EdgeS005G036082P01LogY ^ 2) 0 6 = q11EdgeS005G036082P01LogH0 := by
  have hBridge1 : q11EdgeS005G036082P01LogY = N3.frac (196767351307) (2395790606859) := by simp only [q11EdgeS005G036082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2395790606859 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2395790606859 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5739812631913815497845881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (196767351307 : Int) * (196767351307 : Int) * (5739812631913815497845881 : Int) = (38717390540372354608249 : Int) * 2395790606859 * 2395790606859 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082P01LogY * q11EdgeS005G036082P01LogY) = N3.frac (38717390540372354608249) (5739812631913815497845881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P01LogY ^ 2) = (q11EdgeS005G036082P01LogY * q11EdgeS005G036082P01LogY) := pow_two q11EdgeS005G036082P01LogY
  have hBridge8 : (q11EdgeS005G036082P01LogY ^ 2) = N3.frac (38717390540372354608249) (5739812631913815497845881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082P01LogH0 = N3.frac (267107549392782540103393116083384093745002865089363439037213563993589616661963738706878895166050286452906529435391459931823308) (266505881916687776025820112815052556687361408753231885057322150779689273241358842900319030350099009182451686596695135989773265) := by simp only [q11EdgeS005G036082P01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G036082P01LogH1 = N3.frac (15539980037326598570762234079101065437288858714303574370696636226680018346026899021659992198442482707) (46431111781400988818751811551353439514725585002036469265004280596882876053979639913561203282977111065) := by simp only [q11EdgeS005G036082P01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5739812631913815497845881 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (46431111781400988818751811551353439514725585002036469265004280596882876053979639913561203282977111065 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (266505881916687776025820112815052556687361408753231885057322150779689273241358842900319030350099009182451686596695135989773265 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (38717390540372354608249 : Int) * (15539980037326598570762234079101065437288858714303574370696636226680018346026899021659992198442482707 : Int) * (266505881916687776025820112815052556687361408753231885057322150779689273241358842900319030350099009182451686596695135989773265 : Int) = (601667476094764077573003268331537057641456336131553979891413213900343420604895806559864815951277270454842838696323942050043 : Int) * 5739812631913815497845881 * 46431111781400988818751811551353439514725585002036469265004280596882876053979639913561203282977111065 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G036082P01LogY ^ 2) * q11EdgeS005G036082P01LogH1) = N3.frac (601667476094764077573003268331537057641456336131553979891413213900343420604895806559864815951277270454842838696323942050043) (266505881916687776025820112815052556687361408753231885057322150779689273241358842900319030350099009182451686596695135989773265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (266505881916687776025820112815052556687361408753231885057322150779689273241358842900319030350099009182451686596695135989773265 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (266505881916687776025820112815052556687361408753231885057322150779689273241358842900319030350099009182451686596695135989773265 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 266505881916687776025820112815052556687361408753231885057322150779689273241358842900319030350099009182451686596695135989773265 + (601667476094764077573003268331537057641456336131553979891413213900343420604895806559864815951277270454842838696323942050043 : Int) * 1) * (266505881916687776025820112815052556687361408753231885057322150779689273241358842900319030350099009182451686596695135989773265 : Int) = (267107549392782540103393116083384093745002865089363439037213563993589616661963738706878895166050286452906529435391459931823308 : Int) * 1 * 266505881916687776025820112815052556687361408753231885057322150779689273241358842900319030350099009182451686596695135989773265 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G036082P01LogY ^ 2) * q11EdgeS005G036082P01LogH1)) = N3.frac (267107549392782540103393116083384093745002865089363439037213563993589616661963738706878895166050286452906529435391459931823308) (266505881916687776025820112815052556687361408753231885057322150779689273241358842900319030350099009182451686596695135989773265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (266505881916687776025820112815052556687361408753231885057322150779689273241358842900319030350099009182451686596695135989773265 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (266505881916687776025820112815052556687361408753231885057322150779689273241358842900319030350099009182451686596695135989773265 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (267107549392782540103393116083384093745002865089363439037213563993589616661963738706878895166050286452906529435391459931823308 : Int) * 266505881916687776025820112815052556687361408753231885057322150779689273241358842900319030350099009182451686596695135989773265 = (267107549392782540103393116083384093745002865089363439037213563993589616661963738706878895166050286452906529435391459931823308 : Int) * 266505881916687776025820112815052556687361408753231885057322150779689273241358842900319030350099009182451686596695135989773265 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G036082P01LogY ^ 2) * q11EdgeS005G036082P01LogH1)) = q11EdgeS005G036082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G036082P01LogY ^ 2) 0 5 q11EdgeS005G036082P01LogH1 q11EdgeS005G036082P01LogH0 q11EdgeS005G036082P01LogH1_exact hBridge32
theorem q11EdgeS005G036082P01LogP0_exact : (q11EdgeS005G036082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G036082P01LogP0 := by
  have hBridge1 : q11EdgeS005G036082P01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G036082P01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G036082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G036082P01LogP1_exact : (q11EdgeS005G036082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G036082P01LogP1 := by
  have hBridge1 : q11EdgeS005G036082P01LogP1 = N3.frac (38717390540372354608249) (5739812631913815497845881) := by simp only [q11EdgeS005G036082P01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082P01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G036082P01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082P01LogY = N3.frac (196767351307) (2395790606859) := by simp only [q11EdgeS005G036082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2395790606859 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2395790606859 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5739812631913815497845881 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (196767351307 : Int) * (196767351307 : Int) * (5739812631913815497845881 : Int) = (38717390540372354608249 : Int) * 2395790606859 * 2395790606859 := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082P01LogY * q11EdgeS005G036082P01LogY) = N3.frac (38717390540372354608249) (5739812631913815497845881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P01LogY ^ 2) = (q11EdgeS005G036082P01LogY * q11EdgeS005G036082P01LogY) := pow_two q11EdgeS005G036082P01LogY
  have hBridge10 : (q11EdgeS005G036082P01LogY ^ 2) = N3.frac (38717390540372354608249) (5739812631913815497845881) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5739812631913815497845881 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5739812631913815497845881 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (38717390540372354608249 : Int) * (5739812631913815497845881 : Int) = (38717390540372354608249 : Int) * 1 * 5739812631913815497845881 := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082P01LogP0 * (q11EdgeS005G036082P01LogY ^ 2)) = N3.frac (38717390540372354608249) (5739812631913815497845881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5739812631913815497845881 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5739812631913815497845881 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (38717390540372354608249 : Int) * 5739812631913815497845881 = (38717390540372354608249 : Int) * 5739812631913815497845881 := by decide +kernel
  have hBridge19 : (q11EdgeS005G036082P01LogP0 * (q11EdgeS005G036082P01LogY ^ 2)) = q11EdgeS005G036082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P01LogY ^ 2) 0 q11EdgeS005G036082P01LogP0 q11EdgeS005G036082P01LogP1 q11EdgeS005G036082P01LogP0_exact hBridge19
theorem q11EdgeS005G036082P01LogP2_exact : (q11EdgeS005G036082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G036082P01LogP2 := by
  have hBridge1 : q11EdgeS005G036082P01LogP2 = N3.frac (1499036330255714689174029125083204266258846001) (32945449049477401635713740874349137342551228666161) := by simp only [q11EdgeS005G036082P01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082P01LogP1 = N3.frac (38717390540372354608249) (5739812631913815497845881) := by simp only [q11EdgeS005G036082P01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082P01LogY = N3.frac (196767351307) (2395790606859) := by simp only [q11EdgeS005G036082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2395790606859 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2395790606859 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5739812631913815497845881 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (196767351307 : Int) * (196767351307 : Int) * (5739812631913815497845881 : Int) = (38717390540372354608249 : Int) * 2395790606859 * 2395790606859 := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082P01LogY * q11EdgeS005G036082P01LogY) = N3.frac (38717390540372354608249) (5739812631913815497845881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P01LogY ^ 2) = (q11EdgeS005G036082P01LogY * q11EdgeS005G036082P01LogY) := pow_two q11EdgeS005G036082P01LogY
  have hBridge10 : (q11EdgeS005G036082P01LogY ^ 2) = N3.frac (38717390540372354608249) (5739812631913815497845881) := hBridge9.trans hBridge8
  have hInt11 : (5739812631913815497845881 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5739812631913815497845881 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (32945449049477401635713740874349137342551228666161 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (38717390540372354608249 : Int) * (38717390540372354608249 : Int) * (32945449049477401635713740874349137342551228666161 : Int) = (1499036330255714689174029125083204266258846001 : Int) * 5739812631913815497845881 * 5739812631913815497845881 := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082P01LogP1 * (q11EdgeS005G036082P01LogY ^ 2)) = N3.frac (1499036330255714689174029125083204266258846001) (32945449049477401635713740874349137342551228666161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32945449049477401635713740874349137342551228666161 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (32945449049477401635713740874349137342551228666161 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1499036330255714689174029125083204266258846001 : Int) * 32945449049477401635713740874349137342551228666161 = (1499036330255714689174029125083204266258846001 : Int) * 32945449049477401635713740874349137342551228666161 := by decide +kernel
  have hBridge19 : (q11EdgeS005G036082P01LogP1 * (q11EdgeS005G036082P01LogY ^ 2)) = q11EdgeS005G036082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P01LogY ^ 2) 1 q11EdgeS005G036082P01LogP1 q11EdgeS005G036082P01LogP2 q11EdgeS005G036082P01LogP1_exact hBridge19
theorem q11EdgeS005G036082P01LogP3_exact : (q11EdgeS005G036082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G036082P01LogP3 := by
  have hBridge1 : q11EdgeS005G036082P01LogP3 = N3.frac (58038775032717096773068980890261839987593158094526688631533175262249) (189100704618263395782634089324279521462571062399340222995574137152377932841) := by simp only [q11EdgeS005G036082P01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082P01LogP2 = N3.frac (1499036330255714689174029125083204266258846001) (32945449049477401635713740874349137342551228666161) := by simp only [q11EdgeS005G036082P01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082P01LogY = N3.frac (196767351307) (2395790606859) := by simp only [q11EdgeS005G036082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2395790606859 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2395790606859 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5739812631913815497845881 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (196767351307 : Int) * (196767351307 : Int) * (5739812631913815497845881 : Int) = (38717390540372354608249 : Int) * 2395790606859 * 2395790606859 := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082P01LogY * q11EdgeS005G036082P01LogY) = N3.frac (38717390540372354608249) (5739812631913815497845881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P01LogY ^ 2) = (q11EdgeS005G036082P01LogY * q11EdgeS005G036082P01LogY) := pow_two q11EdgeS005G036082P01LogY
  have hBridge10 : (q11EdgeS005G036082P01LogY ^ 2) = N3.frac (38717390540372354608249) (5739812631913815497845881) := hBridge9.trans hBridge8
  have hInt11 : (32945449049477401635713740874349137342551228666161 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5739812631913815497845881 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (189100704618263395782634089324279521462571062399340222995574137152377932841 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1499036330255714689174029125083204266258846001 : Int) * (38717390540372354608249 : Int) * (189100704618263395782634089324279521462571062399340222995574137152377932841 : Int) = (58038775032717096773068980890261839987593158094526688631533175262249 : Int) * 32945449049477401635713740874349137342551228666161 * 5739812631913815497845881 := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082P01LogP2 * (q11EdgeS005G036082P01LogY ^ 2)) = N3.frac (58038775032717096773068980890261839987593158094526688631533175262249) (189100704618263395782634089324279521462571062399340222995574137152377932841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (189100704618263395782634089324279521462571062399340222995574137152377932841 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (189100704618263395782634089324279521462571062399340222995574137152377932841 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (58038775032717096773068980890261839987593158094526688631533175262249 : Int) * 189100704618263395782634089324279521462571062399340222995574137152377932841 = (58038775032717096773068980890261839987593158094526688631533175262249 : Int) * 189100704618263395782634089324279521462571062399340222995574137152377932841 := by decide +kernel
  have hBridge19 : (q11EdgeS005G036082P01LogP2 * (q11EdgeS005G036082P01LogY ^ 2)) = q11EdgeS005G036082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P01LogY ^ 2) 2 q11EdgeS005G036082P01LogP2 q11EdgeS005G036082P01LogP3 q11EdgeS005G036082P01LogP2_exact hBridge19
theorem q11EdgeS005G036082P01LogP4_exact : (q11EdgeS005G036082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G036082P01LogP4 := by
  have hBridge1 : q11EdgeS005G036082P01LogP4 = N3.frac (2247109919426520118438444704215045264091480171265366213602728314051231189107481784233692001) (1085402613071711426931860529771898586058520168878774606194905260706352946716407166810521635186477921) := by simp only [q11EdgeS005G036082P01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082P01LogP3 = N3.frac (58038775032717096773068980890261839987593158094526688631533175262249) (189100704618263395782634089324279521462571062399340222995574137152377932841) := by simp only [q11EdgeS005G036082P01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082P01LogY = N3.frac (196767351307) (2395790606859) := by simp only [q11EdgeS005G036082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2395790606859 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2395790606859 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5739812631913815497845881 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (196767351307 : Int) * (196767351307 : Int) * (5739812631913815497845881 : Int) = (38717390540372354608249 : Int) * 2395790606859 * 2395790606859 := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082P01LogY * q11EdgeS005G036082P01LogY) = N3.frac (38717390540372354608249) (5739812631913815497845881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P01LogY ^ 2) = (q11EdgeS005G036082P01LogY * q11EdgeS005G036082P01LogY) := pow_two q11EdgeS005G036082P01LogY
  have hBridge10 : (q11EdgeS005G036082P01LogY ^ 2) = N3.frac (38717390540372354608249) (5739812631913815497845881) := hBridge9.trans hBridge8
  have hInt11 : (189100704618263395782634089324279521462571062399340222995574137152377932841 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5739812631913815497845881 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1085402613071711426931860529771898586058520168878774606194905260706352946716407166810521635186477921 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (58038775032717096773068980890261839987593158094526688631533175262249 : Int) * (38717390540372354608249 : Int) * (1085402613071711426931860529771898586058520168878774606194905260706352946716407166810521635186477921 : Int) = (2247109919426520118438444704215045264091480171265366213602728314051231189107481784233692001 : Int) * 189100704618263395782634089324279521462571062399340222995574137152377932841 * 5739812631913815497845881 := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082P01LogP3 * (q11EdgeS005G036082P01LogY ^ 2)) = N3.frac (2247109919426520118438444704215045264091480171265366213602728314051231189107481784233692001) (1085402613071711426931860529771898586058520168878774606194905260706352946716407166810521635186477921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1085402613071711426931860529771898586058520168878774606194905260706352946716407166810521635186477921 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1085402613071711426931860529771898586058520168878774606194905260706352946716407166810521635186477921 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2247109919426520118438444704215045264091480171265366213602728314051231189107481784233692001 : Int) * 1085402613071711426931860529771898586058520168878774606194905260706352946716407166810521635186477921 = (2247109919426520118438444704215045264091480171265366213602728314051231189107481784233692001 : Int) * 1085402613071711426931860529771898586058520168878774606194905260706352946716407166810521635186477921 := by decide +kernel
  have hBridge19 : (q11EdgeS005G036082P01LogP3 * (q11EdgeS005G036082P01LogY ^ 2)) = q11EdgeS005G036082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P01LogY ^ 2) 3 q11EdgeS005G036082P01LogP3 q11EdgeS005G036082P01LogP4 q11EdgeS005G036082P01LogP3_exact hBridge19
theorem q11EdgeS005G036082P01LogP5_exact : (q11EdgeS005G036082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G036082P01LogP5 := by
  have hBridge1 : q11EdgeS005G036082P01LogP5 = N3.frac (87002232337581233992488822416731155793066117935909855514247959407724851872799092707648114644514310469699279916249) (6230007629221272686317872767105124701782474490335290819521816511732995997849946976890574735456859954914455011351314867293401) := by simp only [q11EdgeS005G036082P01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082P01LogP4 = N3.frac (2247109919426520118438444704215045264091480171265366213602728314051231189107481784233692001) (1085402613071711426931860529771898586058520168878774606194905260706352946716407166810521635186477921) := by simp only [q11EdgeS005G036082P01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082P01LogY = N3.frac (196767351307) (2395790606859) := by simp only [q11EdgeS005G036082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2395790606859 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2395790606859 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5739812631913815497845881 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (196767351307 : Int) * (196767351307 : Int) * (5739812631913815497845881 : Int) = (38717390540372354608249 : Int) * 2395790606859 * 2395790606859 := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082P01LogY * q11EdgeS005G036082P01LogY) = N3.frac (38717390540372354608249) (5739812631913815497845881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P01LogY ^ 2) = (q11EdgeS005G036082P01LogY * q11EdgeS005G036082P01LogY) := pow_two q11EdgeS005G036082P01LogY
  have hBridge10 : (q11EdgeS005G036082P01LogY ^ 2) = N3.frac (38717390540372354608249) (5739812631913815497845881) := hBridge9.trans hBridge8
  have hInt11 : (1085402613071711426931860529771898586058520168878774606194905260706352946716407166810521635186477921 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5739812631913815497845881 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6230007629221272686317872767105124701782474490335290819521816511732995997849946976890574735456859954914455011351314867293401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2247109919426520118438444704215045264091480171265366213602728314051231189107481784233692001 : Int) * (38717390540372354608249 : Int) * (6230007629221272686317872767105124701782474490335290819521816511732995997849946976890574735456859954914455011351314867293401 : Int) = (87002232337581233992488822416731155793066117935909855514247959407724851872799092707648114644514310469699279916249 : Int) * 1085402613071711426931860529771898586058520168878774606194905260706352946716407166810521635186477921 * 5739812631913815497845881 := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082P01LogP4 * (q11EdgeS005G036082P01LogY ^ 2)) = N3.frac (87002232337581233992488822416731155793066117935909855514247959407724851872799092707648114644514310469699279916249) (6230007629221272686317872767105124701782474490335290819521816511732995997849946976890574735456859954914455011351314867293401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6230007629221272686317872767105124701782474490335290819521816511732995997849946976890574735456859954914455011351314867293401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6230007629221272686317872767105124701782474490335290819521816511732995997849946976890574735456859954914455011351314867293401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (87002232337581233992488822416731155793066117935909855514247959407724851872799092707648114644514310469699279916249 : Int) * 6230007629221272686317872767105124701782474490335290819521816511732995997849946976890574735456859954914455011351314867293401 = (87002232337581233992488822416731155793066117935909855514247959407724851872799092707648114644514310469699279916249 : Int) * 6230007629221272686317872767105124701782474490335290819521816511732995997849946976890574735456859954914455011351314867293401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G036082P01LogP4 * (q11EdgeS005G036082P01LogY ^ 2)) = q11EdgeS005G036082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P01LogY ^ 2) 4 q11EdgeS005G036082P01LogP4 q11EdgeS005G036082P01LogP5 q11EdgeS005G036082P01LogP4_exact hBridge19
theorem q11EdgeS005G036082P01LogP6_exact : (q11EdgeS005G036082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G036082P01LogP6 := by
  have hBridge1 : q11EdgeS005G036082P01LogP6 = N3.frac (3368499407298345437601161703996773966705217571104800687434691725526336174185923916603155759730592773488759422846010259442512289924538001) (35759076487123703182103101095914327431951338608779768371093690575349582319651602242472264587192987390072409648198059907953888399264100850896306331281) := by simp only [q11EdgeS005G036082P01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082P01LogP5 = N3.frac (87002232337581233992488822416731155793066117935909855514247959407724851872799092707648114644514310469699279916249) (6230007629221272686317872767105124701782474490335290819521816511732995997849946976890574735456859954914455011351314867293401) := by simp only [q11EdgeS005G036082P01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082P01LogY = N3.frac (196767351307) (2395790606859) := by simp only [q11EdgeS005G036082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2395790606859 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2395790606859 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5739812631913815497845881 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (196767351307 : Int) * (196767351307 : Int) * (5739812631913815497845881 : Int) = (38717390540372354608249 : Int) * 2395790606859 * 2395790606859 := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082P01LogY * q11EdgeS005G036082P01LogY) = N3.frac (38717390540372354608249) (5739812631913815497845881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P01LogY ^ 2) = (q11EdgeS005G036082P01LogY * q11EdgeS005G036082P01LogY) := pow_two q11EdgeS005G036082P01LogY
  have hBridge10 : (q11EdgeS005G036082P01LogY ^ 2) = N3.frac (38717390540372354608249) (5739812631913815497845881) := hBridge9.trans hBridge8
  have hInt11 : (6230007629221272686317872767105124701782474490335290819521816511732995997849946976890574735456859954914455011351314867293401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5739812631913815497845881 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (35759076487123703182103101095914327431951338608779768371093690575349582319651602242472264587192987390072409648198059907953888399264100850896306331281 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (87002232337581233992488822416731155793066117935909855514247959407724851872799092707648114644514310469699279916249 : Int) * (38717390540372354608249 : Int) * (35759076487123703182103101095914327431951338608779768371093690575349582319651602242472264587192987390072409648198059907953888399264100850896306331281 : Int) = (3368499407298345437601161703996773966705217571104800687434691725526336174185923916603155759730592773488759422846010259442512289924538001 : Int) * 6230007629221272686317872767105124701782474490335290819521816511732995997849946976890574735456859954914455011351314867293401 * 5739812631913815497845881 := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082P01LogP5 * (q11EdgeS005G036082P01LogY ^ 2)) = N3.frac (3368499407298345437601161703996773966705217571104800687434691725526336174185923916603155759730592773488759422846010259442512289924538001) (35759076487123703182103101095914327431951338608779768371093690575349582319651602242472264587192987390072409648198059907953888399264100850896306331281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (35759076487123703182103101095914327431951338608779768371093690575349582319651602242472264587192987390072409648198059907953888399264100850896306331281 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (35759076487123703182103101095914327431951338608779768371093690575349582319651602242472264587192987390072409648198059907953888399264100850896306331281 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3368499407298345437601161703996773966705217571104800687434691725526336174185923916603155759730592773488759422846010259442512289924538001 : Int) * 35759076487123703182103101095914327431951338608779768371093690575349582319651602242472264587192987390072409648198059907953888399264100850896306331281 = (3368499407298345437601161703996773966705217571104800687434691725526336174185923916603155759730592773488759422846010259442512289924538001 : Int) * 35759076487123703182103101095914327431951338608779768371093690575349582319651602242472264587192987390072409648198059907953888399264100850896306331281 := by decide +kernel
  have hBridge19 : (q11EdgeS005G036082P01LogP5 * (q11EdgeS005G036082P01LogY ^ 2)) = q11EdgeS005G036082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P01LogY ^ 2) 5 q11EdgeS005G036082P01LogP5 q11EdgeS005G036082P01LogP6 q11EdgeS005G036082P01LogP5_exact hBridge19
def q11EdgeS005G036082P01LogPositive : QI := ⟨((-1343232268209 : Rat) / 1099511627776), ((-83952016763 : Rat) / 68719476736)⟩
theorem q11EdgeS005G036082P01LogPositive_exact : logPos q11EdgeS005G036082P01LogArgument q11EdgeS005G036082P01LogK = q11EdgeS005G036082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G036082P01LogArgument q11EdgeS005G036082P01LogK q11EdgeS005G036082P01LogDown q11EdgeS005G036082P01LogUp q11EdgeS005G036082P01LogY q11EdgeS005G036082P01LogH0 q11EdgeS005G036082P01LogP6 q11EdgeS005G036082P01LogPositive
    q11EdgeS005G036082P01LogDown_exact q11EdgeS005G036082P01LogUp_exact q11EdgeS005G036082P01LogY_exact q11EdgeS005G036082P01LogH0_exact q11EdgeS005G036082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G036082P01LogDown = N3.frac (1296278979083) (1099511627776) := by simp only [q11EdgeS005G036082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G036082P01LogUp = N3.frac (324069744771) (274877906944) := by simp only [q11EdgeS005G036082P01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G036082P01LogY = N3.frac (196767351307) (2395790606859) := by simp only [q11EdgeS005G036082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G036082P01LogH0 = N3.frac (267107549392782540103393116083384093745002865089363439037213563993589616661963738706878895166050286452906529435391459931823308) (266505881916687776025820112815052556687361408753231885057322150779689273241358842900319030350099009182451686596695135989773265) := by simp only [q11EdgeS005G036082P01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G036082P01LogP6 = N3.frac (3368499407298345437601161703996773966705217571104800687434691725526336174185923916603155759730592773488759422846010259442512289924538001) (35759076487123703182103101095914327431951338608779768371093690575349582319651602242472264587192987390072409648198059907953888399264100850896306331281) := by simp only [q11EdgeS005G036082P01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1296278979083 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G036082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2395790606859 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2395790606859 ≤ (196767351307 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G036082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2395790606859 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (266505881916687776025820112815052556687361408753231885057322150779689273241358842900319030350099009182451686596695135989773265 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (638492288568674401004126639334342607615993088212362572479030369617934863950367772209941373367170144439960539684944316236752422172163824635 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (196767351307 : Int) * (267107549392782540103393116083384093745002865089363439037213563993589616661963738706878895166050286452906529435391459931823308 : Int) * (638492288568674401004126639334342607615993088212362572479030369617934863950367772209941373367170144439960539684944316236752422172163824635 : Int) = (52558045008121496598780169375104669879338800030760301758037079192712173997712079638631593462642240814107041988647807755472691114286863556 : Int) * 2395790606859 * 266505881916687776025820112815052556687361408753231885057322150779689273241358842900319030350099009182451686596695135989773265 := by decide +kernel
  have hBridge21 : (q11EdgeS005G036082P01LogY * q11EdgeS005G036082P01LogH0) = N3.frac (52558045008121496598780169375104669879338800030760301758037079192712173997712079638631593462642240814107041988647807755472691114286863556) (638492288568674401004126639334342607615993088212362572479030369617934863950367772209941373367170144439960539684944316236752422172163824635) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (638492288568674401004126639334342607615993088212362572479030369617934863950367772209941373367170144439960539684944316236752422172163824635 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (638492288568674401004126639334342607615993088212362572479030369617934863950367772209941373367170144439960539684944316236752422172163824635 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (52558045008121496598780169375104669879338800030760301758037079192712173997712079638631593462642240814107041988647807755472691114286863556 : Int) * (638492288568674401004126639334342607615993088212362572479030369617934863950367772209941373367170144439960539684944316236752422172163824635 : Int) = (105116090016242993197560338750209339758677600061520603516074158385424347995424159277263186925284481628214083977295615510945382228573727112 : Int) * 1 * 638492288568674401004126639334342607615993088212362572479030369617934863950367772209941373367170144439960539684944316236752422172163824635 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G036082P01LogY * q11EdgeS005G036082P01LogH0)) = N3.frac (105116090016242993197560338750209339758677600061520603516074158385424347995424159277263186925284481628214083977295615510945382228573727112) (638492288568674401004126639334342607615993088212362572479030369617934863950367772209941373367170144439960539684944316236752422172163824635) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2395790606859 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (35759076487123703182103101095914327431951338608779768371093690575349582319651602242472264587192987390072409648198059907953888399264100850896306331281 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (85671259557803494746054177962486414483667528552085878051264006857062744691670289057944312039827102378610712863008876642703283969061700266581840019501270884856379 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (196767351307 : Int) * (3368499407298345437601161703996773966705217571104800687434691725526336174185923916603155759730592773488759422846010259442512289924538001 : Int) * (85671259557803494746054177962486414483667528552085878051264006857062744691670289057944312039827102378610712863008876642703283969061700266581840019501270884856379 : Int) = (662810706253294816480308432361647969101357467123447568978677087375886609466624036032626519479750031936418201370747462483051029722246605362438517307 : Int) * 2395790606859 * 35759076487123703182103101095914327431951338608779768371093690575349582319651602242472264587192987390072409648198059907953888399264100850896306331281 := by decide +kernel
  have hBridge31 : (q11EdgeS005G036082P01LogY * q11EdgeS005G036082P01LogP6) = N3.frac (662810706253294816480308432361647969101357467123447568978677087375886609466624036032626519479750031936418201370747462483051029722246605362438517307) (85671259557803494746054177962486414483667528552085878051264006857062744691670289057944312039827102378610712863008876642703283969061700266581840019501270884856379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2395790606859 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2395790606859 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (5739812631913815497845881 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (196767351307 : Int) * (196767351307 : Int) * (5739812631913815497845881 : Int) = (38717390540372354608249 : Int) * 2395790606859 * 2395790606859 := by decide +kernel
  have hBridge36 : (q11EdgeS005G036082P01LogY * q11EdgeS005G036082P01LogY) = N3.frac (38717390540372354608249) (5739812631913815497845881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G036082P01LogY ^ 2) = (q11EdgeS005G036082P01LogY * q11EdgeS005G036082P01LogY) := pow_two q11EdgeS005G036082P01LogY
  have hBridge38 : (q11EdgeS005G036082P01LogY ^ 2) = N3.frac (38717390540372354608249) (5739812631913815497845881) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (5739812631913815497845881 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (5739812631913815497845881 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 5739812631913815497845881 - (38717390540372354608249 : Int) * 1) * (5739812631913815497845881 : Int) = (5701095241373443143237632 : Int) * 1 * 5739812631913815497845881 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G036082P01LogY ^ 2)) = N3.frac (5701095241373443143237632) (5739812631913815497845881) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (85671259557803494746054177962486414483667528552085878051264006857062744691670289057944312039827102378610712863008876642703283969061700266581840019501270884856379 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (5739812631913815497845881 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (85093371771720987189020889600984592789843453328141863428810908865588171119096129202899703530871121859198344127151535211224522633467993686581513856178955210457088 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (5701095241373443143237632 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (662810706253294816480308432361647969101357467123447568978677087375886609466624036032626519479750031936418201370747462483051029722246605362438517307 : Int) * 5739812631913815497845881 * (85093371771720987189020889600984592789843453328141863428810908865588171119096129202899703530871121859198344127151535211224522633467993686581513856178955210457088 : Int) = (662810706253294816480308432361647969101357467123447568978677087375886609466624036032626519479750031936418201370747462483051029722246605362438517307 : Int) * 85671259557803494746054177962486414483667528552085878051264006857062744691670289057944312039827102378610712863008876642703283969061700266581840019501270884856379 * (5701095241373443143237632 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G036082P01LogY * q11EdgeS005G036082P01LogP6) / ((1 : Rat) - (q11EdgeS005G036082P01LogY ^ 2))) = N3.frac (662810706253294816480308432361647969101357467123447568978677087375886609466624036032626519479750031936418201370747462483051029722246605362438517307) (85093371771720987189020889600984592789843453328141863428810908865588171119096129202899703530871121859198344127151535211224522633467993686581513856178955210457088) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (85093371771720987189020889600984592789843453328141863428810908865588171119096129202899703530871121859198344127151535211224522633467993686581513856178955210457088 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (42546685885860493594510444800492296394921726664070931714405454432794085559548064601449851765435560929599172063575767605612261316733996843290756928089477605228544 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (662810706253294816480308432361647969101357467123447568978677087375886609466624036032626519479750031936418201370747462483051029722246605362438517307 : Int) * (42546685885860493594510444800492296394921726664070931714405454432794085559548064601449851765435560929599172063575767605612261316733996843290756928089477605228544 : Int) = (662810706253294816480308432361647969101357467123447568978677087375886609466624036032626519479750031936418201370747462483051029722246605362438517307 : Int) * 1 * 85093371771720987189020889600984592789843453328141863428810908865588171119096129202899703530871121859198344127151535211224522633467993686581513856178955210457088 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G036082P01LogY * q11EdgeS005G036082P01LogP6) / ((1 : Rat) - (q11EdgeS005G036082P01LogY ^ 2)))) = N3.frac (662810706253294816480308432361647969101357467123447568978677087375886609466624036032626519479750031936418201370747462483051029722246605362438517307) (42546685885860493594510444800492296394921726664070931714405454432794085559548064601449851765435560929599172063575767605612261316733996843290756928089477605228544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge60 : (q11EdgeS005G036082P01LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS005G036082P01LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge61 : (q11EdgeS005G036082P01LogK : Rat) = N3.frac (-2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (-2 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (q11EdgeS005G036082P01LogK : Rat) < (0 : Rat) := by simpa only [hBridge61, hBridge1] using N3.lt hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((324069744771 : Int) * 1099511627776 - (1296278979083 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G036082P01LogUp - q11EdgeS005G036082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1296278979083 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1296278979083 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1296278979083 : Int) = (1 : Int) * 1099511627776 * (1296278979083 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G036082P01LogUp - q11EdgeS005G036082P01LogDown) / q11EdgeS005G036082P01LogDown) = N3.frac (1) (1296278979083) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (638492288568674401004126639334342607615993088212362572479030369617934863950367772209941373367170144439960539684944316236752422172163824635 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (42546685885860493594510444800492296394921726664070931714405454432794085559548064601449851765435560929599172063575767605612261316733996843290756928089477605228544 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (1489134006005117275807865568017230373822260433242482610004190905147792994584182261050744811790244632535971022225151866196429146085689889515176492483131716182999040 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((105116090016242993197560338750209339758677600061520603516074158385424347995424159277263186925284481628214083977295615510945382228573727112 : Int) * 42546685885860493594510444800492296394921726664070931714405454432794085559548064601449851765435560929599172063575767605612261316733996843290756928089477605228544 - (662810706253294816480308432361647969101357467123447568978677087375886609466624036032626519479750031936418201370747462483051029722246605362438517307 : Int) * 638492288568674401004126639334342607615993088212362572479030369617934863950367772209941373367170144439960539684944316236752422172163824635) * (1489134006005117275807865568017230373822260433242482610004190905147792994584182261050744811790244632535971022225151866196429146085689889515176492483131716182999040 : Int) = (245158707511361747921122063805967592023887811546729375770754868849407409308739332735692274851985980256564269978126157780095450148367920669211988509495506671608303 : Int) * 638492288568674401004126639334342607615993088212362572479030369617934863950367772209941373367170144439960539684944316236752422172163824635 * 42546685885860493594510444800492296394921726664070931714405454432794085559548064601449851765435560929599172063575767605612261316733996843290756928089477605228544 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G036082P01LogY * q11EdgeS005G036082P01LogH0)) - ((2 : Rat) * ((q11EdgeS005G036082P01LogY * q11EdgeS005G036082P01LogP6) / ((1 : Rat) - (q11EdgeS005G036082P01LogY ^ 2))))) = N3.frac (245158707511361747921122063805967592023887811546729375770754868849407409308739332735692274851985980256564269978126157780095450148367920669211988509495506671608303) (1489134006005117275807865568017230373822260433242482610004190905147792994584182261050744811790244632535971022225151866196429146085689889515176492483131716182999040) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G036082P01LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1489134006005117275807865568017230373822260433242482610004190905147792994584182261050744811790244632535971022225151866196429146085689889515176492483131716182999040 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (142014885521423080044542843629572903997636836361168156624240007891444491823595262627672654322647536519620039198413073176997103317803372336881303070367023104000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((245158707511361747921122063805967592023887811546729375770754868849407409308739332735692274851985980256564269978126157780095450148367920669211988509495506671608303 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 1489134006005117275807865568017230373822260433242482610004190905147792994584182261050744811790244632535971022225151866196429146085689889515176492483131716182999040) * (142014885521423080044542843629572903997636836361168156624240007891444491823595262627672654322647536519620039198413073176997103317803372336881303070367023104000000000000000000000 : Int) = (-173494278713741842859715360923933059771510719524294627202264392421992758069063945361662712131235500690728975850541356332910324131835876066020070541152177504606082340707007477569 : Int) * 1489134006005117275807865568017230373822260433242482610004190905147792994584182261050744811790244632535971022225151866196429146085689889515176492483131716182999040 * 250000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G036082P01LogY * q11EdgeS005G036082P01LogH0)) - ((2 : Rat) * ((q11EdgeS005G036082P01LogY * q11EdgeS005G036082P01LogP6) / ((1 : Rat) - (q11EdgeS005G036082P01LogY ^ 2))))) + ((q11EdgeS005G036082P01LogK : Rat) * L2.hi)) = N3.frac (-173494278713741842859715360923933059771510719524294627202264392421992758069063945361662712131235500690728975850541356332910324131835876066020070541152177504606082340707007477569) (142014885521423080044542843629572903997636836361168156624240007891444491823595262627672654322647536519620039198413073176997103317803372336881303070367023104000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (638492288568674401004126639334342607615993088212362572479030369617934863950367772209941373367170144439960539684944316236752422172163824635 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (42546685885860493594510444800492296394921726664070931714405454432794085559548064601449851765435560929599172063575767605612261316733996843290756928089477605228544 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1489134006005117275807865568017230373822260433242482610004190905147792994584182261050744811790244632535971022225151866196429146085689889515176492483131716182999040 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((105116090016242993197560338750209339758677600061520603516074158385424347995424159277263186925284481628214083977295615510945382228573727112 : Int) * 42546685885860493594510444800492296394921726664070931714405454432794085559548064601449851765435560929599172063575767605612261316733996843290756928089477605228544 + (662810706253294816480308432361647969101357467123447568978677087375886609466624036032626519479750031936418201370747462483051029722246605362438517307 : Int) * 638492288568674401004126639334342607615993088212362572479030369617934863950367772209941373367170144439960539684944316236752422172163824635) * (1489134006005117275807865568017230373822260433242482610004190905147792994584182261050744811790244632535971022225151866196429146085689889515176492483131716182999040 : Int) = (245158707511408144670559794443121213614153126904566470793453510179235916704855644798354938534508264112927852480361707054191402470741734241292545771870877367819793 : Int) * 638492288568674401004126639334342607615993088212362572479030369617934863950367772209941373367170144439960539684944316236752422172163824635 * 42546685885860493594510444800492296394921726664070931714405454432794085559548064601449851765435560929599172063575767605612261316733996843290756928089477605228544 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G036082P01LogY * q11EdgeS005G036082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G036082P01LogY * q11EdgeS005G036082P01LogP6) / ((1 : Rat) - (q11EdgeS005G036082P01LogY ^ 2))))) = N3.frac (245158707511408144670559794443121213614153126904566470793453510179235916704855644798354938534508264112927852480361707054191402470741734241292545771870877367819793) (1489134006005117275807865568017230373822260433242482610004190905147792994584182261050744811790244632535971022225151866196429146085689889515176492483131716182999040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1489134006005117275807865568017230373822260433242482610004190905147792994584182261050744811790244632535971022225151866196429146085689889515176492483131716182999040 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1296278979083 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1489134006005117275807865568017230373822260433242482610004190905147792994584182261050744811790244632535971022225151866196429146085689889515176492483131716182999040 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((245158707511408144670559794443121213614153126904566470793453510179235916704855644798354938534508264112927852480361707054191402470741734241292545771870877367819793 : Int) * 1296278979083 + (1 : Int) * 1489134006005117275807865568017230373822260433242482610004190905147792994584182261050744811790244632535971022225151866196429146085689889515176492483131716182999040) * (1489134006005117275807865568017230373822260433242482610004190905147792994584182261050744811790244632535971022225151866196429146085689889515176492483131716182999040 : Int) = (245158707512556920535966903601356722968874895556637124818246284610199199823387061248753209395975106066775888112486683497829912496579646725053607481846356628102673 : Int) * 1489134006005117275807865568017230373822260433242482610004190905147792994584182261050744811790244632535971022225151866196429146085689889515176492483131716182999040 * 1296278979083 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G036082P01LogY * q11EdgeS005G036082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G036082P01LogY * q11EdgeS005G036082P01LogP6) / ((1 : Rat) - (q11EdgeS005G036082P01LogY ^ 2))))) + ((q11EdgeS005G036082P01LogUp - q11EdgeS005G036082P01LogDown) / q11EdgeS005G036082P01LogDown)) = N3.frac (245158707512556920535966903601356722968874895556637124818246284610199199823387061248753209395975106066775888112486683497829912496579646725053607481846356628102673) (1489134006005117275807865568017230373822260433242482610004190905147792994584182261050744811790244632535971022225151866196429146085689889515176492483131716182999040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G036082P01LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1489134006005117275807865568017230373822260433242482610004190905147792994584182261050744811790244632535971022225151866196429146085689889515176492483131716182999040 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (142014885521423080044542843629572903997636836361168156624240007891444491823595262627672654322647536519620039198413073176997103317803372336881303070367023104000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((245158707512556920535966903601356722968874895556637124818246284610199199823387061248753209395975106066775888112486683497829912496579646725053607481846356628102673 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 1489134006005117275807865568017230373822260433242482610004190905147792994584182261050744811790244632535971022225151866196429146085689889515176492483131716182999040) * (142014885521423080044542843629572903997636836361168156624240007891444491823595262627672654322647536519620039198413073176997103317803372336881303070367023104000000000000000000000 : Int) = (-173494278713627862316786368861612411053954451295197050126770013700061609946786102809157550794989249552774921231902267227036605451200230219821561585719073014752726648323597650111 : Int) * 1489134006005117275807865568017230373822260433242482610004190905147792994584182261050744811790244632535971022225151866196429146085689889515176492483131716182999040 * 500000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G036082P01LogY * q11EdgeS005G036082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G036082P01LogY * q11EdgeS005G036082P01LogP6) / ((1 : Rat) - (q11EdgeS005G036082P01LogY ^ 2))))) + ((q11EdgeS005G036082P01LogUp - q11EdgeS005G036082P01LogDown) / q11EdgeS005G036082P01LogDown)) + ((q11EdgeS005G036082P01LogK : Rat) * L2.lo)) = N3.frac (-173494278713627862316786368861612411053954451295197050126770013700061609946786102809157550794989249552774921231902267227036605451200230219821561585719073014752726648323597650111) (142014885521423080044542843629572903997636836361168156624240007891444491823595262627672654322647536519620039198413073176997103317803372336881303070367023104000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (142014885521423080044542843629572903997636836361168156624240007891444491823595262627672654322647536519620039198413073176997103317803372336881303070367023104000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (-1343232268209 : Int) * 142014885521423080044542843629572903997636836361168156624240007891444491823595262627672654322647536519620039198413073176997103317803372336881303070367023104000000000000000000000 ≤ (-173494278713741842859715360923933059771510719524294627202264392421992758069063945361662712131235500690728975850541356332910324131835876066020070541152177504606082340707007477569 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (-173494278713741842859715360923933059771510719524294627202264392421992758069063945361662712131235500690728975850541356332910324131835876066020070541152177504606082340707007477569 : Int) * 1099511627776 < ((-1343232268209 : Int)+1) * 142014885521423080044542843629572903997636836361168156624240007891444491823595262627672654322647536519620039198413073176997103317803372336881303070367023104000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G036082P01LogY * q11EdgeS005G036082P01LogH0)) - ((2 : Rat) * ((q11EdgeS005G036082P01LogY * q11EdgeS005G036082P01LogP6) / ((1 : Rat) - (q11EdgeS005G036082P01LogY ^ 2))))) + ((q11EdgeS005G036082P01LogK : Rat) * L2.hi))) = N3.frac (-1343232268209) 1099511627776 := root129_rdn_cert (-1343232268209 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (142014885521423080044542843629572903997636836361168156624240007891444491823595262627672654322647536519620039198413073176997103317803372336881303070367023104000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((-1343232268208 : Int)-1) * 142014885521423080044542843629572903997636836361168156624240007891444491823595262627672654322647536519620039198413073176997103317803372336881303070367023104000000000000000000000 < (-173494278713627862316786368861612411053954451295197050126770013700061609946786102809157550794989249552774921231902267227036605451200230219821561585719073014752726648323597650111 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (-173494278713627862316786368861612411053954451295197050126770013700061609946786102809157550794989249552774921231902267227036605451200230219821561585719073014752726648323597650111 : Int) * 1099511627776 ≤ (-1343232268208 : Int) * 142014885521423080044542843629572903997636836361168156624240007891444491823595262627672654322647536519620039198413073176997103317803372336881303070367023104000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G036082P01LogY * q11EdgeS005G036082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G036082P01LogY * q11EdgeS005G036082P01LogP6) / ((1 : Rat) - (q11EdgeS005G036082P01LogY ^ 2))))) + ((q11EdgeS005G036082P01LogUp - q11EdgeS005G036082P01LogDown) / q11EdgeS005G036082P01LogDown)) + ((q11EdgeS005G036082P01LogK : Rat) * L2.lo))) = N3.frac (-1343232268208) 1099511627776 := root129_rup_cert (-1343232268208 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G036082P01LogPositive.lo = N3.frac (-1343232268209) (1099511627776) := by simp only [q11EdgeS005G036082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G036082P01LogPositive.hi = N3.frac (-83952016763) (68719476736) := by simp only [q11EdgeS005G036082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (-1343232268209 : Int) * 1099511627776 = (-1343232268209 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G036082P01LogY * q11EdgeS005G036082P01LogH0)) - ((2 : Rat) * ((q11EdgeS005G036082P01LogY * q11EdgeS005G036082P01LogP6) / ((1 : Rat) - (q11EdgeS005G036082P01LogY ^ 2))))) + ((q11EdgeS005G036082P01LogK : Rat) * L2.hi))) = q11EdgeS005G036082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (-1343232268208 : Int) * 68719476736 = (-83952016763 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G036082P01LogY * q11EdgeS005G036082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G036082P01LogY * q11EdgeS005G036082P01LogP6) / ((1 : Rat) - (q11EdgeS005G036082P01LogY ^ 2))))) + ((q11EdgeS005G036082P01LogUp - q11EdgeS005G036082P01LogDown) / q11EdgeS005G036082P01LogDown)) + ((q11EdgeS005G036082P01LogK : Rat) * L2.lo))) = q11EdgeS005G036082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge65), abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G036082P01LogValue : QI := ⟨((-1343232268209 : Rat) / 1099511627776), ((-83952016763 : Rat) / 68719476736)⟩
theorem q11EdgeS005G036082P01LogValue_exact : logI q11EdgeS005G036082P01LogArgument = q11EdgeS005G036082P01LogValue := by
  refine q11LogI082_exact q11EdgeS005G036082P01LogArgument q11EdgeS005G036082P01LogK q11EdgeS005G036082P01LogPositive q11EdgeS005G036082P01LogValue q11EdgeS005G036082P01LogK_exact q11EdgeS005G036082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G036082P01LogArgument = N3.frac (33995696530554077945422754186695854837897995729) (115341417188170818972910424725937121106506250000) := by simp only [q11EdgeS005G036082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (115341417188170818972910424725937121106506250000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 115341417188170818972910424725937121106506250000 < (33995696530554077945422754186695854837897995729 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G036082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G036082P01LogPositive.lo = N3.frac (-1343232268209) (1099511627776) := by simp only [q11EdgeS005G036082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G036082P01LogPositive.hi = N3.frac (-83952016763) (68719476736) := by simp only [q11EdgeS005G036082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G036082P01LogValue.lo = N3.frac (-1343232268209) (1099511627776) := by simp only [q11EdgeS005G036082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G036082P01LogValue.hi = N3.frac (-83952016763) (68719476736) := by simp only [q11EdgeS005G036082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-1343232268209 : Int) * 1099511627776 = (-1343232268209 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G036082P01LogPositive.lo = q11EdgeS005G036082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-83952016763 : Int) * 68719476736 = (-83952016763 : Int) * 68719476736 := by decide +kernel
  have hBridge20 : q11EdgeS005G036082P01LogPositive.hi = q11EdgeS005G036082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G036082P01AtanMagnitude : Rat := ((24568095856290104254639 : Rat) / 9497283354175000000000)
def q11EdgeS005G036082P01AtanReduced : Rat := ((9497283354175000000000 : Rat) / 24568095856290104254639)
def q11EdgeS005G036082P01AtanRatio : Rat := ((-5573529147940104254639 : Rat) / 58633475066755208509278)
def q11EdgeS005G036082P01AtanDown : Rat := ((-104516406353 : Rat) / 1099511627776)
def q11EdgeS005G036082P01AtanUp : Rat := ((-6532275397 : Rat) / 68719476736)
def q11EdgeS005G036082P01AtanIndex : Nat := 2
theorem q11EdgeS005G036082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G036082P01AtanArgument = q11EdgeS005G036082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS005G036082P01AtanArgument = N3.frac (-24568095856290104254639) (9497283354175000000000) := by simp only [q11EdgeS005G036082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (9497283354175000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-24568095856290104254639 : Int) * 1 < (0 : Int) * 9497283354175000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G036082P01AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G036082P01AtanArgument) = N3.frac (24568095856290104254639) (9497283354175000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-24568095856290104254639) (9497283354175000000000))
  have hBridge8 : q11EdgeS005G036082P01AtanMagnitude = N3.frac (24568095856290104254639) (9497283354175000000000) := by simp only [q11EdgeS005G036082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (9497283354175000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (9497283354175000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (24568095856290104254639 : Int) * 9497283354175000000000 = (24568095856290104254639 : Int) * 9497283354175000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G036082P01AtanArgument) = q11EdgeS005G036082P01AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G036082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS005G036082P01AtanMagnitude = q11EdgeS005G036082P01AtanReduced := by
  have hBridge1 : q11EdgeS005G036082P01AtanMagnitude = N3.frac (24568095856290104254639) (9497283354175000000000) := by simp only [q11EdgeS005G036082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (9497283354175000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 9497283354175000000000 < (24568095856290104254639 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G036082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (9497283354175000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (24568095856290104254639 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (24568095856290104254639 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 9497283354175000000000 * (24568095856290104254639 : Int) = (9497283354175000000000 : Int) * 1 * (24568095856290104254639 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G036082P01AtanMagnitude) = N3.frac (9497283354175000000000) (24568095856290104254639) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G036082P01AtanReduced = N3.frac (9497283354175000000000) (24568095856290104254639) := by simp only [q11EdgeS005G036082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (24568095856290104254639 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (24568095856290104254639 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9497283354175000000000 : Int) * 24568095856290104254639 = (9497283354175000000000 : Int) * 24568095856290104254639 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G036082P01AtanMagnitude) = q11EdgeS005G036082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G036082P01AtanIndex_exact : atIdx q11EdgeS005G036082P01AtanReduced = q11EdgeS005G036082P01AtanIndex := by
  have hBridge1 : q11EdgeS005G036082P01AtanReduced = N3.frac (9497283354175000000000) (24568095856290104254639) := by simp only [q11EdgeS005G036082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (24568095856290104254639 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 24568095856290104254639 ≤ (9497283354175000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G036082P01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (24568095856290104254639 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 24568095856290104254639 ≤ (9497283354175000000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G036082P01AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (24568095856290104254639 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (9497283354175000000000 : Int) * 8 < (5 : Int) * 24568095856290104254639 := by decide +kernel
  have hBridge37 : q11EdgeS005G036082P01AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G036082P01AtanIndex]
theorem q11EdgeS005G036082P01AtanRatio_exact : (q11EdgeS005G036082P01AtanReduced - (q11EdgeS005G036082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS005G036082P01AtanReduced * ((q11EdgeS005G036082P01AtanIndex : Rat) / 4)) = q11EdgeS005G036082P01AtanRatio := by
  have hBridge1 : q11EdgeS005G036082P01AtanReduced = N3.frac (9497283354175000000000) (24568095856290104254639) := by simp only [q11EdgeS005G036082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G036082P01AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G036082P01AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G036082P01AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G036082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (24568095856290104254639 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (49136191712580208509278 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((9497283354175000000000 : Int) * 2 - (1 : Int) * 24568095856290104254639) * (49136191712580208509278 : Int) = (-5573529147940104254639 : Int) * 24568095856290104254639 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G036082P01AtanReduced - ((q11EdgeS005G036082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-5573529147940104254639) (49136191712580208509278) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (24568095856290104254639 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (24568095856290104254639 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9497283354175000000000 : Int) * (1 : Int) * (24568095856290104254639 : Int) = (4748641677087500000000 : Int) * 24568095856290104254639 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G036082P01AtanReduced * ((q11EdgeS005G036082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (4748641677087500000000) (24568095856290104254639) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (24568095856290104254639 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (24568095856290104254639 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 24568095856290104254639 + (4748641677087500000000 : Int) * 1) * (24568095856290104254639 : Int) = (29316737533377604254639 : Int) * 1 * 24568095856290104254639 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G036082P01AtanReduced * ((q11EdgeS005G036082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (29316737533377604254639) (24568095856290104254639) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (49136191712580208509278 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (24568095856290104254639 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (58633475066755208509278 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (29316737533377604254639 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-5573529147940104254639 : Int) * 24568095856290104254639 * (58633475066755208509278 : Int) = (-5573529147940104254639 : Int) * 49136191712580208509278 * (29316737533377604254639 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G036082P01AtanReduced - ((q11EdgeS005G036082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G036082P01AtanReduced * ((q11EdgeS005G036082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-5573529147940104254639) (58633475066755208509278) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G036082P01AtanRatio = N3.frac (-5573529147940104254639) (58633475066755208509278) := by simp only [q11EdgeS005G036082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (58633475066755208509278 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (58633475066755208509278 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-5573529147940104254639 : Int) * 58633475066755208509278 = (-5573529147940104254639 : Int) * 58633475066755208509278 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G036082P01AtanReduced - ((q11EdgeS005G036082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G036082P01AtanReduced * ((q11EdgeS005G036082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G036082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G036082P01AtanDown_exact : rdn q11EdgeS005G036082P01AtanRatio = q11EdgeS005G036082P01AtanDown := by
  have hBridge1 : q11EdgeS005G036082P01AtanRatio = N3.frac (-5573529147940104254639) (58633475066755208509278) := by simp only [q11EdgeS005G036082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (58633475066755208509278 : Nat) := by decide +kernel
  have hInt3 : (-104516406353 : Int) * 58633475066755208509278 ≤ (-5573529147940104254639 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-5573529147940104254639 : Int) * 1099511627776 < ((-104516406353 : Int)+1) * 58633475066755208509278 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G036082P01AtanRatio) = N3.frac (-104516406353) 1099511627776 := root129_rdn_cert (-104516406353 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G036082P01AtanDown = N3.frac (-104516406353) (1099511627776) := by simp only [q11EdgeS005G036082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-104516406353 : Int) * 1099511627776 = (-104516406353 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G036082P01AtanRatio) = q11EdgeS005G036082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G036082P01AtanUp_exact : rup q11EdgeS005G036082P01AtanRatio = q11EdgeS005G036082P01AtanUp := by
  have hBridge1 : q11EdgeS005G036082P01AtanRatio = N3.frac (-5573529147940104254639) (58633475066755208509278) := by simp only [q11EdgeS005G036082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (58633475066755208509278 : Nat) := by decide +kernel
  have hInt3 : ((-104516406352 : Int)-1) * 58633475066755208509278 < (-5573529147940104254639 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-5573529147940104254639 : Int) * 1099511627776 ≤ (-104516406352 : Int) * 58633475066755208509278 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G036082P01AtanRatio) = N3.frac (-104516406352) 1099511627776 := root129_rup_cert (-104516406352 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G036082P01AtanUp = N3.frac (-6532275397) (68719476736) := by simp only [q11EdgeS005G036082P01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-104516406352 : Int) * 68719476736 = (-6532275397 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G036082P01AtanRatio) = q11EdgeS005G036082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G036082P01AtanH0 : Rat := ((8920691570921706818557235612893999765440417417764797734810833087272424779714142312886628966712705473023277134383436790806373 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G036082P01AtanH1 : Rat := ((2453775524360574529038983747721656290335208427970419475716183226411348107082826761446123862502475963 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G036082P01AtanH2 : Rat := ((1216577481677853637359200612736573818354642419907310947032289995045221624613 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G036082P01AtanH3 : Rat := ((143679324009462011298592015548875461940453622728959 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G036082P01AtanH4 : Rat := ((13199870902988412152922455 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G036082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G036082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G036082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G036082P01AtanP1 : Rat := ((10923679196945418760609 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G036082P01AtanP2 : Rat := ((119326767197778108910439091813639457650050881 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G036082P01AtanP3 : Rat := ((1303487324477117710080787790174486398141018431174261723560808546529 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G036082P01AtanP4 : Rat := ((14238877369872733678429359117265032855207118989254450807126103447847283100989381888876161 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G036082P01AtanP5 : Rat := ((155540928513135679846195961695204382073085367629758970819023356452803357822235378014861035343096847496505942049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G036082P01AtanP6 : Rat := ((1699079205072514750520069110125564207269018947427691966351316374098700855019129038192024587033090282028203808495044644793969557947841 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G036082P01AtanH6_exact : hsum (-q11EdgeS005G036082P01AtanDown ^ 2) 6 0 = q11EdgeS005G036082P01AtanH6 := by
  have hBridge1 : q11EdgeS005G036082P01AtanDown = N3.frac (-104516406353) (1099511627776) := by simp only [q11EdgeS005G036082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-104516406353 : Int) * (-104516406353 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10923679196945418760609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G036082P01AtanDown * q11EdgeS005G036082P01AtanDown) = N3.frac (10923679196945418760609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P01AtanDown ^ 2) = (q11EdgeS005G036082P01AtanDown * q11EdgeS005G036082P01AtanDown) := pow_two q11EdgeS005G036082P01AtanDown
  have hBridge8 : (q11EdgeS005G036082P01AtanDown ^ 2) = N3.frac (10923679196945418760609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082P01AtanDown ^ 2)) = N3.frac (-10923679196945418760609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10923679196945418760609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082P01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G036082P01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G036082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G036082P01AtanH5_exact : hsum (-q11EdgeS005G036082P01AtanDown ^ 2) 5 1 = q11EdgeS005G036082P01AtanH5 := by
  have hBridge1 : q11EdgeS005G036082P01AtanDown = N3.frac (-104516406353) (1099511627776) := by simp only [q11EdgeS005G036082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-104516406353 : Int) * (-104516406353 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10923679196945418760609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G036082P01AtanDown * q11EdgeS005G036082P01AtanDown) = N3.frac (10923679196945418760609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P01AtanDown ^ 2) = (q11EdgeS005G036082P01AtanDown * q11EdgeS005G036082P01AtanDown) := pow_two q11EdgeS005G036082P01AtanDown
  have hBridge8 : (q11EdgeS005G036082P01AtanDown ^ 2) = N3.frac (10923679196945418760609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082P01AtanDown ^ 2)) = N3.frac (-10923679196945418760609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10923679196945418760609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082P01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G036082P01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G036082P01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G036082P01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-10923679196945418760609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G036082P01AtanDown ^ 2)) * q11EdgeS005G036082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G036082P01AtanDown ^ 2)) * q11EdgeS005G036082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G036082P01AtanDown ^ 2)) * q11EdgeS005G036082P01AtanH6)) = q11EdgeS005G036082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G036082P01AtanDown ^ 2) 5 0 q11EdgeS005G036082P01AtanH6 q11EdgeS005G036082P01AtanH5 q11EdgeS005G036082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_124c0cadc580bf97 : q11EdgeS005G036082P01AtanH4 = N3.frac (13199870902988412152922455) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G036082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P01AtanH4_exact : hsum (-q11EdgeS005G036082P01AtanDown ^ 2) 4 2 = q11EdgeS005G036082P01AtanH4 := by
  have hBridge1 : q11EdgeS005G036082P01AtanDown = N3.frac (-104516406353) (1099511627776) := by simp only [q11EdgeS005G036082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-104516406353 : Int) * (-104516406353 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10923679196945418760609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G036082P01AtanDown * q11EdgeS005G036082P01AtanDown) = N3.frac (10923679196945418760609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P01AtanDown ^ 2) = (q11EdgeS005G036082P01AtanDown * q11EdgeS005G036082P01AtanDown) := pow_two q11EdgeS005G036082P01AtanDown
  have hBridge8 : (q11EdgeS005G036082P01AtanDown ^ 2) = N3.frac (10923679196945418760609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082P01AtanDown ^ 2)) = N3.frac (-10923679196945418760609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10923679196945418760609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082P01AtanH4 = N3.frac (13199870902988412152922455) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_124c0cadc580bf97
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G036082P01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G036082P01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10923679196945418760609 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-10923679196945418760609 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G036082P01AtanDown ^ 2)) * q11EdgeS005G036082P01AtanH5) = N3.frac (-10923679196945418760609) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-10923679196945418760609 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13199870902988412152922455 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G036082P01AtanDown ^ 2)) * q11EdgeS005G036082P01AtanH5)) = N3.frac (13199870902988412152922455) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13199870902988412152922455 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13199870902988412152922455 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G036082P01AtanDown ^ 2)) * q11EdgeS005G036082P01AtanH5)) = q11EdgeS005G036082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G036082P01AtanDown ^ 2) 4 1 q11EdgeS005G036082P01AtanH5 q11EdgeS005G036082P01AtanH4 q11EdgeS005G036082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3328118f655a2d58 : q11EdgeS005G036082P01AtanH3 = N3.frac (143679324009462011298592015548875461940453622728959) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G036082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P01AtanH3_exact : hsum (-q11EdgeS005G036082P01AtanDown ^ 2) 3 3 = q11EdgeS005G036082P01AtanH3 := by
  have hBridge1 : q11EdgeS005G036082P01AtanDown = N3.frac (-104516406353) (1099511627776) := by simp only [q11EdgeS005G036082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-104516406353 : Int) * (-104516406353 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10923679196945418760609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G036082P01AtanDown * q11EdgeS005G036082P01AtanDown) = N3.frac (10923679196945418760609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P01AtanDown ^ 2) = (q11EdgeS005G036082P01AtanDown * q11EdgeS005G036082P01AtanDown) := pow_two q11EdgeS005G036082P01AtanDown
  have hBridge8 : (q11EdgeS005G036082P01AtanDown ^ 2) = N3.frac (10923679196945418760609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082P01AtanDown ^ 2)) = N3.frac (-10923679196945418760609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10923679196945418760609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082P01AtanH3 = N3.frac (143679324009462011298592015548875461940453622728959) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3328118f655a2d58
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G036082P01AtanH4 = N3.frac (13199870902988412152922455) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_124c0cadc580bf97
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-10923679196945418760609 : Int) * (13199870902988412152922455 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-144191155185339657653254698576651000783385575095 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G036082P01AtanDown ^ 2)) * q11EdgeS005G036082P01AtanH4) = N3.frac (-144191155185339657653254698576651000783385575095) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-144191155185339657653254698576651000783385575095 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143679324009462011298592015548875461940453622728959 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G036082P01AtanDown ^ 2)) * q11EdgeS005G036082P01AtanH4)) = N3.frac (143679324009462011298592015548875461940453622728959) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143679324009462011298592015548875461940453622728959 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143679324009462011298592015548875461940453622728959 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G036082P01AtanDown ^ 2)) * q11EdgeS005G036082P01AtanH4)) = q11EdgeS005G036082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G036082P01AtanDown ^ 2) 3 2 q11EdgeS005G036082P01AtanH4 q11EdgeS005G036082P01AtanH3 q11EdgeS005G036082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_77758f693b2d8a19 : q11EdgeS005G036082P01AtanH2 = N3.frac (1216577481677853637359200612736573818354642419907310947032289995045221624613) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G036082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P01AtanH2_exact : hsum (-q11EdgeS005G036082P01AtanDown ^ 2) 2 4 = q11EdgeS005G036082P01AtanH2 := by
  have hBridge1 : q11EdgeS005G036082P01AtanDown = N3.frac (-104516406353) (1099511627776) := by simp only [q11EdgeS005G036082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-104516406353 : Int) * (-104516406353 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10923679196945418760609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G036082P01AtanDown * q11EdgeS005G036082P01AtanDown) = N3.frac (10923679196945418760609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P01AtanDown ^ 2) = (q11EdgeS005G036082P01AtanDown * q11EdgeS005G036082P01AtanDown) := pow_two q11EdgeS005G036082P01AtanDown
  have hBridge8 : (q11EdgeS005G036082P01AtanDown ^ 2) = N3.frac (10923679196945418760609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082P01AtanDown ^ 2)) = N3.frac (-10923679196945418760609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10923679196945418760609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082P01AtanH2 = N3.frac (1216577481677853637359200612736573818354642419907310947032289995045221624613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_77758f693b2d8a19
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G036082P01AtanH3 = N3.frac (143679324009462011298592015548875461940453622728959) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3328118f655a2d58
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-10923679196945418760609 : Int) * (143679324009462011298592015548875461940453622728959 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1569506842713340608404911055653742622760784125498598189196620490112776031 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G036082P01AtanDown ^ 2)) * q11EdgeS005G036082P01AtanH3) = N3.frac (-1569506842713340608404911055653742622760784125498598189196620490112776031) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1569506842713340608404911055653742622760784125498598189196620490112776031 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1216577481677853637359200612736573818354642419907310947032289995045221624613 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G036082P01AtanDown ^ 2)) * q11EdgeS005G036082P01AtanH3)) = N3.frac (1216577481677853637359200612736573818354642419907310947032289995045221624613) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1216577481677853637359200612736573818354642419907310947032289995045221624613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1216577481677853637359200612736573818354642419907310947032289995045221624613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G036082P01AtanDown ^ 2)) * q11EdgeS005G036082P01AtanH3)) = q11EdgeS005G036082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G036082P01AtanDown ^ 2) 2 3 q11EdgeS005G036082P01AtanH3 q11EdgeS005G036082P01AtanH2 q11EdgeS005G036082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_59dc1f97ce0ac7d2 : q11EdgeS005G036082P01AtanH1 = N3.frac (2453775524360574529038983747721656290335208427970419475716183226411348107082826761446123862502475963) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G036082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P01AtanH1_exact : hsum (-q11EdgeS005G036082P01AtanDown ^ 2) 1 5 = q11EdgeS005G036082P01AtanH1 := by
  have hBridge1 : q11EdgeS005G036082P01AtanDown = N3.frac (-104516406353) (1099511627776) := by simp only [q11EdgeS005G036082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-104516406353 : Int) * (-104516406353 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10923679196945418760609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G036082P01AtanDown * q11EdgeS005G036082P01AtanDown) = N3.frac (10923679196945418760609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P01AtanDown ^ 2) = (q11EdgeS005G036082P01AtanDown * q11EdgeS005G036082P01AtanDown) := pow_two q11EdgeS005G036082P01AtanDown
  have hBridge8 : (q11EdgeS005G036082P01AtanDown ^ 2) = N3.frac (10923679196945418760609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082P01AtanDown ^ 2)) = N3.frac (-10923679196945418760609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10923679196945418760609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082P01AtanH1 = N3.frac (2453775524360574529038983747721656290335208427970419475716183226411348107082826761446123862502475963) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_59dc1f97ce0ac7d2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G036082P01AtanH2 = N3.frac (1216577481677853637359200612736573818354642419907310947032289995045221624613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_77758f693b2d8a19
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-10923679196945418760609 : Int) * (1216577481677853637359200612736573818354642419907310947032289995045221624613 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-13289502128076616127266322904176402030915295351514473572649830623315676193813073830397347909269317 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G036082P01AtanDown ^ 2)) * q11EdgeS005G036082P01AtanH2) = N3.frac (-13289502128076616127266322904176402030915295351514473572649830623315676193813073830397347909269317) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-13289502128076616127266322904176402030915295351514473572649830623315676193813073830397347909269317 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2453775524360574529038983747721656290335208427970419475716183226411348107082826761446123862502475963 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G036082P01AtanDown ^ 2)) * q11EdgeS005G036082P01AtanH2)) = N3.frac (2453775524360574529038983747721656290335208427970419475716183226411348107082826761446123862502475963) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2453775524360574529038983747721656290335208427970419475716183226411348107082826761446123862502475963 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2453775524360574529038983747721656290335208427970419475716183226411348107082826761446123862502475963 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G036082P01AtanDown ^ 2)) * q11EdgeS005G036082P01AtanH2)) = q11EdgeS005G036082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G036082P01AtanDown ^ 2) 1 4 q11EdgeS005G036082P01AtanH2 q11EdgeS005G036082P01AtanH1 q11EdgeS005G036082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f54e2af0b947544c : q11EdgeS005G036082P01AtanH0 = N3.frac (8920691570921706818557235612893999765440417417764797734810833087272424779714142312886628966712705473023277134383436790806373) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G036082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P01AtanH0_exact : hsum (-q11EdgeS005G036082P01AtanDown ^ 2) 0 6 = q11EdgeS005G036082P01AtanH0 := by
  have hBridge1 : q11EdgeS005G036082P01AtanDown = N3.frac (-104516406353) (1099511627776) := by simp only [q11EdgeS005G036082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-104516406353 : Int) * (-104516406353 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10923679196945418760609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G036082P01AtanDown * q11EdgeS005G036082P01AtanDown) = N3.frac (10923679196945418760609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P01AtanDown ^ 2) = (q11EdgeS005G036082P01AtanDown * q11EdgeS005G036082P01AtanDown) := pow_two q11EdgeS005G036082P01AtanDown
  have hBridge8 : (q11EdgeS005G036082P01AtanDown ^ 2) = N3.frac (10923679196945418760609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082P01AtanDown ^ 2)) = N3.frac (-10923679196945418760609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10923679196945418760609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082P01AtanH0 = N3.frac (8920691570921706818557235612893999765440417417764797734810833087272424779714142312886628966712705473023277134383436790806373) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f54e2af0b947544c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G036082P01AtanH1 = N3.frac (2453775524360574529038983747721656290335208427970419475716183226411348107082826761446123862502475963) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_59dc1f97ce0ac7d2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-10923679196945418760609 : Int) * (2453775524360574529038983747721656290335208427970419475716183226411348107082826761446123862502475963 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-26804256649431444600524318096436379112013154388461737147401583140919230574212426505092182402972112902127356502133273741467 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G036082P01AtanDown ^ 2)) * q11EdgeS005G036082P01AtanH1) = N3.frac (-26804256649431444600524318096436379112013154388461737147401583140919230574212426505092182402972112902127356502133273741467) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-26804256649431444600524318096436379112013154388461737147401583140919230574212426505092182402972112902127356502133273741467 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8920691570921706818557235612893999765440417417764797734810833087272424779714142312886628966712705473023277134383436790806373 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G036082P01AtanDown ^ 2)) * q11EdgeS005G036082P01AtanH1)) = N3.frac (8920691570921706818557235612893999765440417417764797734810833087272424779714142312886628966712705473023277134383436790806373) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8920691570921706818557235612893999765440417417764797734810833087272424779714142312886628966712705473023277134383436790806373 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8920691570921706818557235612893999765440417417764797734810833087272424779714142312886628966712705473023277134383436790806373 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G036082P01AtanDown ^ 2)) * q11EdgeS005G036082P01AtanH1)) = q11EdgeS005G036082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G036082P01AtanDown ^ 2) 0 5 q11EdgeS005G036082P01AtanH1 q11EdgeS005G036082P01AtanH0 q11EdgeS005G036082P01AtanH1_exact hBridge33
theorem q11EdgeS005G036082P01AtanP0_exact : (q11EdgeS005G036082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G036082P01AtanP0 := by
  have hBridge1 : q11EdgeS005G036082P01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G036082P01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G036082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1daa8ecb462d03a4 : q11EdgeS005G036082P01AtanP1 = N3.frac (10923679196945418760609) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G036082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P01AtanP1_exact : (q11EdgeS005G036082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G036082P01AtanP1 := by
  have hBridge1 : q11EdgeS005G036082P01AtanP1 = N3.frac (10923679196945418760609) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1daa8ecb462d03a4
  have hBridge2 : q11EdgeS005G036082P01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G036082P01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082P01AtanDown = N3.frac (-104516406353) (1099511627776) := by simp only [q11EdgeS005G036082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-104516406353 : Int) * (-104516406353 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10923679196945418760609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G036082P01AtanDown * q11EdgeS005G036082P01AtanDown) = N3.frac (10923679196945418760609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P01AtanDown ^ 2) = (q11EdgeS005G036082P01AtanDown * q11EdgeS005G036082P01AtanDown) := pow_two q11EdgeS005G036082P01AtanDown
  have hBridge10 : (q11EdgeS005G036082P01AtanDown ^ 2) = N3.frac (10923679196945418760609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (10923679196945418760609 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10923679196945418760609 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G036082P01AtanP0 * (q11EdgeS005G036082P01AtanDown ^ 2)) = N3.frac (10923679196945418760609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10923679196945418760609 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (10923679196945418760609 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G036082P01AtanP0 * (q11EdgeS005G036082P01AtanDown ^ 2)) = q11EdgeS005G036082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P01AtanDown ^ 2) 0 q11EdgeS005G036082P01AtanP0 q11EdgeS005G036082P01AtanP1 q11EdgeS005G036082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_157742ae00e1aa46 : q11EdgeS005G036082P01AtanP2 = N3.frac (119326767197778108910439091813639457650050881) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G036082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P01AtanP2_exact : (q11EdgeS005G036082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G036082P01AtanP2 := by
  have hBridge1 : q11EdgeS005G036082P01AtanP2 = N3.frac (119326767197778108910439091813639457650050881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_157742ae00e1aa46
  have hBridge2 : q11EdgeS005G036082P01AtanP1 = N3.frac (10923679196945418760609) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1daa8ecb462d03a4
  have hBridge3 : q11EdgeS005G036082P01AtanDown = N3.frac (-104516406353) (1099511627776) := by simp only [q11EdgeS005G036082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-104516406353 : Int) * (-104516406353 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10923679196945418760609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G036082P01AtanDown * q11EdgeS005G036082P01AtanDown) = N3.frac (10923679196945418760609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P01AtanDown ^ 2) = (q11EdgeS005G036082P01AtanDown * q11EdgeS005G036082P01AtanDown) := pow_two q11EdgeS005G036082P01AtanDown
  have hBridge10 : (q11EdgeS005G036082P01AtanDown ^ 2) = N3.frac (10923679196945418760609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10923679196945418760609 : Int) * (10923679196945418760609 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (119326767197778108910439091813639457650050881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G036082P01AtanP1 * (q11EdgeS005G036082P01AtanDown ^ 2)) = N3.frac (119326767197778108910439091813639457650050881) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (119326767197778108910439091813639457650050881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (119326767197778108910439091813639457650050881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G036082P01AtanP1 * (q11EdgeS005G036082P01AtanDown ^ 2)) = q11EdgeS005G036082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P01AtanDown ^ 2) 1 q11EdgeS005G036082P01AtanP1 q11EdgeS005G036082P01AtanP2 q11EdgeS005G036082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6f5af98ab408de30 : q11EdgeS005G036082P01AtanP3 = N3.frac (1303487324477117710080787790174486398141018431174261723560808546529) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G036082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P01AtanP3_exact : (q11EdgeS005G036082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G036082P01AtanP3 := by
  have hBridge1 : q11EdgeS005G036082P01AtanP3 = N3.frac (1303487324477117710080787790174486398141018431174261723560808546529) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6f5af98ab408de30
  have hBridge2 : q11EdgeS005G036082P01AtanP2 = N3.frac (119326767197778108910439091813639457650050881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_157742ae00e1aa46
  have hBridge3 : q11EdgeS005G036082P01AtanDown = N3.frac (-104516406353) (1099511627776) := by simp only [q11EdgeS005G036082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-104516406353 : Int) * (-104516406353 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10923679196945418760609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G036082P01AtanDown * q11EdgeS005G036082P01AtanDown) = N3.frac (10923679196945418760609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P01AtanDown ^ 2) = (q11EdgeS005G036082P01AtanDown * q11EdgeS005G036082P01AtanDown) := pow_two q11EdgeS005G036082P01AtanDown
  have hBridge10 : (q11EdgeS005G036082P01AtanDown ^ 2) = N3.frac (10923679196945418760609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (119326767197778108910439091813639457650050881 : Int) * (10923679196945418760609 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1303487324477117710080787790174486398141018431174261723560808546529 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G036082P01AtanP2 * (q11EdgeS005G036082P01AtanDown ^ 2)) = N3.frac (1303487324477117710080787790174486398141018431174261723560808546529) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1303487324477117710080787790174486398141018431174261723560808546529 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1303487324477117710080787790174486398141018431174261723560808546529 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G036082P01AtanP2 * (q11EdgeS005G036082P01AtanDown ^ 2)) = q11EdgeS005G036082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P01AtanDown ^ 2) 2 q11EdgeS005G036082P01AtanP2 q11EdgeS005G036082P01AtanP3 q11EdgeS005G036082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5f39d6452cdecca9 : q11EdgeS005G036082P01AtanP4 = N3.frac (14238877369872733678429359117265032855207118989254450807126103447847283100989381888876161) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G036082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P01AtanP4_exact : (q11EdgeS005G036082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G036082P01AtanP4 := by
  have hBridge1 : q11EdgeS005G036082P01AtanP4 = N3.frac (14238877369872733678429359117265032855207118989254450807126103447847283100989381888876161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5f39d6452cdecca9
  have hBridge2 : q11EdgeS005G036082P01AtanP3 = N3.frac (1303487324477117710080787790174486398141018431174261723560808546529) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6f5af98ab408de30
  have hBridge3 : q11EdgeS005G036082P01AtanDown = N3.frac (-104516406353) (1099511627776) := by simp only [q11EdgeS005G036082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-104516406353 : Int) * (-104516406353 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10923679196945418760609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G036082P01AtanDown * q11EdgeS005G036082P01AtanDown) = N3.frac (10923679196945418760609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P01AtanDown ^ 2) = (q11EdgeS005G036082P01AtanDown * q11EdgeS005G036082P01AtanDown) := pow_two q11EdgeS005G036082P01AtanDown
  have hBridge10 : (q11EdgeS005G036082P01AtanDown ^ 2) = N3.frac (10923679196945418760609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1303487324477117710080787790174486398141018431174261723560808546529 : Int) * (10923679196945418760609 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (14238877369872733678429359117265032855207118989254450807126103447847283100989381888876161 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G036082P01AtanP3 * (q11EdgeS005G036082P01AtanDown ^ 2)) = N3.frac (14238877369872733678429359117265032855207118989254450807126103447847283100989381888876161) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14238877369872733678429359117265032855207118989254450807126103447847283100989381888876161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (14238877369872733678429359117265032855207118989254450807126103447847283100989381888876161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G036082P01AtanP3 * (q11EdgeS005G036082P01AtanDown ^ 2)) = q11EdgeS005G036082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P01AtanDown ^ 2) 3 q11EdgeS005G036082P01AtanP3 q11EdgeS005G036082P01AtanP4 q11EdgeS005G036082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ddb73715c286c48e : q11EdgeS005G036082P01AtanP5 = N3.frac (155540928513135679846195961695204382073085367629758970819023356452803357822235378014861035343096847496505942049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G036082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P01AtanP5_exact : (q11EdgeS005G036082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G036082P01AtanP5 := by
  have hBridge1 : q11EdgeS005G036082P01AtanP5 = N3.frac (155540928513135679846195961695204382073085367629758970819023356452803357822235378014861035343096847496505942049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ddb73715c286c48e
  have hBridge2 : q11EdgeS005G036082P01AtanP4 = N3.frac (14238877369872733678429359117265032855207118989254450807126103447847283100989381888876161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5f39d6452cdecca9
  have hBridge3 : q11EdgeS005G036082P01AtanDown = N3.frac (-104516406353) (1099511627776) := by simp only [q11EdgeS005G036082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-104516406353 : Int) * (-104516406353 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10923679196945418760609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G036082P01AtanDown * q11EdgeS005G036082P01AtanDown) = N3.frac (10923679196945418760609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P01AtanDown ^ 2) = (q11EdgeS005G036082P01AtanDown * q11EdgeS005G036082P01AtanDown) := pow_two q11EdgeS005G036082P01AtanDown
  have hBridge10 : (q11EdgeS005G036082P01AtanDown ^ 2) = N3.frac (10923679196945418760609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14238877369872733678429359117265032855207118989254450807126103447847283100989381888876161 : Int) * (10923679196945418760609 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (155540928513135679846195961695204382073085367629758970819023356452803357822235378014861035343096847496505942049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G036082P01AtanP4 * (q11EdgeS005G036082P01AtanDown ^ 2)) = N3.frac (155540928513135679846195961695204382073085367629758970819023356452803357822235378014861035343096847496505942049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (155540928513135679846195961695204382073085367629758970819023356452803357822235378014861035343096847496505942049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (155540928513135679846195961695204382073085367629758970819023356452803357822235378014861035343096847496505942049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G036082P01AtanP4 * (q11EdgeS005G036082P01AtanDown ^ 2)) = q11EdgeS005G036082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P01AtanDown ^ 2) 4 q11EdgeS005G036082P01AtanP4 q11EdgeS005G036082P01AtanP5 q11EdgeS005G036082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_4bf791463b161955 : q11EdgeS005G036082P01AtanP6 = N3.frac (1699079205072514750520069110125564207269018947427691966351316374098700855019129038192024587033090282028203808495044644793969557947841) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G036082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P01AtanP6_exact : (q11EdgeS005G036082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G036082P01AtanP6 := by
  have hBridge1 : q11EdgeS005G036082P01AtanP6 = N3.frac (1699079205072514750520069110125564207269018947427691966351316374098700855019129038192024587033090282028203808495044644793969557947841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_4bf791463b161955
  have hBridge2 : q11EdgeS005G036082P01AtanP5 = N3.frac (155540928513135679846195961695204382073085367629758970819023356452803357822235378014861035343096847496505942049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ddb73715c286c48e
  have hBridge3 : q11EdgeS005G036082P01AtanDown = N3.frac (-104516406353) (1099511627776) := by simp only [q11EdgeS005G036082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-104516406353 : Int) * (-104516406353 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10923679196945418760609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G036082P01AtanDown * q11EdgeS005G036082P01AtanDown) = N3.frac (10923679196945418760609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P01AtanDown ^ 2) = (q11EdgeS005G036082P01AtanDown * q11EdgeS005G036082P01AtanDown) := pow_two q11EdgeS005G036082P01AtanDown
  have hBridge10 : (q11EdgeS005G036082P01AtanDown ^ 2) = N3.frac (10923679196945418760609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (155540928513135679846195961695204382073085367629758970819023356452803357822235378014861035343096847496505942049 : Int) * (10923679196945418760609 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1699079205072514750520069110125564207269018947427691966351316374098700855019129038192024587033090282028203808495044644793969557947841 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G036082P01AtanP5 * (q11EdgeS005G036082P01AtanDown ^ 2)) = N3.frac (1699079205072514750520069110125564207269018947427691966351316374098700855019129038192024587033090282028203808495044644793969557947841) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1699079205072514750520069110125564207269018947427691966351316374098700855019129038192024587033090282028203808495044644793969557947841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1699079205072514750520069110125564207269018947427691966351316374098700855019129038192024587033090282028203808495044644793969557947841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G036082P01AtanP5 * (q11EdgeS005G036082P01AtanDown ^ 2)) = q11EdgeS005G036082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P01AtanDown ^ 2) 5 q11EdgeS005G036082P01AtanP5 q11EdgeS005G036082P01AtanP6 q11EdgeS005G036082P01AtanP5_exact hBridge19
def q11EdgeS005G036082P01AtanSeries : QI := ⟨((-14652981396507949247290799942731591408109724354137564570260416939703130512680919327338319350131670174660912497625291236385200995359608827663197127035204877038617 : Rat) / (45045 * 2 ^ 520)), ((-14652981396366099442989136664857463553102606178726624541696243041859033979085155944051123512710454315740015427657880432075607517994471983535526635091589251320807 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G036082P01AtanShifted : QI := ⟨((5439061226161560080712619233712673002054472152769738468637528846933816512831373548464728763128764233653931708951279326796008504681661194190700409217388496090395866479524913463 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1087812245235017586448467825684917785078725813995076437992110810020757865281401704523014383488356788979222838896316053929683375770363371951101117989991432964189683140726657781 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS005G036082P01AtanPositive : QI := ⟨((3544462350457081799546125899888161906307160748791308873585445655313765565555538625998706806051620681318112526303254564952362467321583047130319636405731555864507300805702544651 : Rat) / (859165191650390625 * 2 ^ 520)), ((17722311752298936849334074334119066310142332726108987691156052800220805568074465533981822358000647400495103567700983943993651556121333872915708458421781151818132645015252819657 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G036082P01AtanValue : QI := ⟨((-330381548151 : Rat) / 274877906944), ((-660763096301 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_0b45f0e298331b38 : q11EdgeS005G036082P01AtanSeries.lo = N3.frac (-14652981396507949247290799942731591408109724354137564570260416939703130512680919327338319350131670174660912497625291236385200995359608827663197127035204877038617) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G036082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e2feb9693f600bf6 : q11EdgeS005G036082P01AtanSeries.hi = N3.frac (-14652981396366099442989136664857463553102606178726624541696243041859033979085155944051123512710454315740015427657880432075607517994471983535526635091589251320807) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G036082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P01AtanSeries_exact : atser q11EdgeS005G036082P01AtanRatio = q11EdgeS005G036082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G036082P01AtanRatio q11EdgeS005G036082P01AtanDown q11EdgeS005G036082P01AtanUp q11EdgeS005G036082P01AtanH0 q11EdgeS005G036082P01AtanP6 q11EdgeS005G036082P01AtanSeries
    q11EdgeS005G036082P01AtanDown_exact q11EdgeS005G036082P01AtanUp_exact q11EdgeS005G036082P01AtanH0_exact q11EdgeS005G036082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G036082P01AtanDown = N3.frac (-104516406353) (1099511627776) := by simp only [q11EdgeS005G036082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G036082P01AtanUp = N3.frac (-6532275397) (68719476736) := by simp only [q11EdgeS005G036082P01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G036082P01AtanH0 = N3.frac (8920691570921706818557235612893999765440417417764797734810833087272424779714142312886628966712705473023277134383436790806373) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f54e2af0b947544c
  have hBridge7 : q11EdgeS005G036082P01AtanP6 = N3.frac (1699079205072514750520069110125564207269018947427691966351316374098700855019129038192024587033090282028203808495044644793969557947841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_4bf791463b161955
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-104516406353 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G036082P01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-104516406353 : Int) * (8920691570921706818557235612893999765440417417764797734810833087272424779714142312886628966712705473023277134383436790806373 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-932358625176235028596658878505592285800257352845044561030342964535822260688229809154530181505285635826507912404952667740609135010087669 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G036082P01AtanDown * q11EdgeS005G036082P01AtanH0) = N3.frac (-932358625176235028596658878505592285800257352845044561030342964535822260688229809154530181505285635826507912404952667740609135010087669) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G036082P01AtanDown) = N3.frac (104516406353) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-104516406353) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (104516406353 : Int) * (1699079205072514750520069110125564207269018947427691966351316374098700855019129038192024587033090282028203808495044644793969557947841 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (177581652623291170496941961195526575540321100697008997640087784911762382692567830143819698182117478573795122255370279482163068282388330735033873 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G036082P01AtanDown) * q11EdgeS005G036082P01AtanP6) = N3.frac (177581652623291170496941961195526575540321100697008997640087784911762382692567830143819698182117478573795122255370279482163068282388330735033873) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (177581652623291170496941961195526575540321100697008997640087784911762382692567830143819698182117478573795122255370279482163068282388330735033873 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (177581652623291170496941961195526575540321100697008997640087784911762382692567830143819698182117478573795122255370279482163068282388330735033873 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G036082P01AtanDown) * q11EdgeS005G036082P01AtanP6) / (13 : Rat)) = N3.frac (177581652623291170496941961195526575540321100697008997640087784911762382692567830143819698182117478573795122255370279482163068282388330735033873) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-932358625176235028596658878505592285800257352845044561030342964535822260688229809154530181505285635826507912404952667740609135010087669 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (177581652623291170496941961195526575540321100697008997640087784911762382692567830143819698182117478573795122255370279482163068282388330735033873 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-14652981396507949247290799942731591408109724354137564570260416939703130512680919327338319350131670174660912497625291236385200995359608827663197127035204877038617 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G036082P01AtanDown * q11EdgeS005G036082P01AtanH0) - (((-q11EdgeS005G036082P01AtanDown) * q11EdgeS005G036082P01AtanP6) / (13 : Rat))) = N3.frac (-14652981396507949247290799942731591408109724354137564570260416939703130512680919327338319350131670174660912497625291236385200995359608827663197127035204877038617) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-932358625176235028596658878505592285800257352845044561030342964535822260688229809154530181505285635826507912404952667740609135010087669 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (177581652623291170496941961195526575540321100697008997640087784911762382692567830143819698182117478573795122255370279482163068282388330735033873 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-14652981396506718606438120534920047600318639354969070145032586667349484704331480814026259855068773504152510423498774836187971279322797437600000175903211092298727 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G036082P01AtanDown * q11EdgeS005G036082P01AtanH0) + (((-q11EdgeS005G036082P01AtanDown) * q11EdgeS005G036082P01AtanP6) / (13 : Rat))) = N3.frac (-14652981396506718606438120534920047600318639354969070145032586667349484704331480814026259855068773504152510423498774836187971279322797437600000175903211092298727) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-6532275397 : Int) * 1099511627776 - (-104516406353 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G036082P01AtanUp - q11EdgeS005G036082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-14652981396506718606438120534920047600318639354969070145032586667349484704331480814026259855068773504152510423498774836187971279322797437600000175903211092298727 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-14652981396366099442989136664857463553102606178726624541696243041859033979085155944051123512710454315740015427657880432075607517994471983535526635091589251320807 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G036082P01AtanDown * q11EdgeS005G036082P01AtanH0) + (((-q11EdgeS005G036082P01AtanDown) * q11EdgeS005G036082P01AtanP6) / (13 : Rat))) + (q11EdgeS005G036082P01AtanUp - q11EdgeS005G036082P01AtanDown)) = N3.frac (-14652981396366099442989136664857463553102606178726624541696243041859033979085155944051123512710454315740015427657880432075607517994471983535526635091589251320807) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G036082P01AtanSeries.lo = N3.frac (-14652981396507949247290799942731591408109724354137564570260416939703130512680919327338319350131670174660912497625291236385200995359608827663197127035204877038617) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0b45f0e298331b38
  have hBridge53 : q11EdgeS005G036082P01AtanSeries.hi = N3.frac (-14652981396366099442989136664857463553102606178726624541696243041859033979085155944051123512710454315740015427657880432075607517994471983535526635091589251320807) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e2feb9693f600bf6
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-14652981396507949247290799942731591408109724354137564570260416939703130512680919327338319350131670174660912497625291236385200995359608827663197127035204877038617 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-14652981396507949247290799942731591408109724354137564570260416939703130512680919327338319350131670174660912497625291236385200995359608827663197127035204877038617 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G036082P01AtanDown * q11EdgeS005G036082P01AtanH0) - (((-q11EdgeS005G036082P01AtanDown) * q11EdgeS005G036082P01AtanP6) / (13 : Rat))) = q11EdgeS005G036082P01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-14652981396366099442989136664857463553102606178726624541696243041859033979085155944051123512710454315740015427657880432075607517994471983535526635091589251320807 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-14652981396366099442989136664857463553102606178726624541696243041859033979085155944051123512710454315740015427657880432075607517994471983535526635091589251320807 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G036082P01AtanDown * q11EdgeS005G036082P01AtanH0) + (((-q11EdgeS005G036082P01AtanDown) * q11EdgeS005G036082P01AtanP6) / (13 : Rat))) + (q11EdgeS005G036082P01AtanUp - q11EdgeS005G036082P01AtanDown)) = q11EdgeS005G036082P01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_f557abd0e8b32ac0 : q11EdgeS005G036082P01AtanShifted.lo = N3.frac (5439061226161560080712619233712673002054472152769738468637528846933816512831373548464728763128764233653931708951279326796008504681661194190700409217388496090395866479524913463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G036082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b7d776ecd0d6b79f : q11EdgeS005G036082P01AtanShifted.hi = N3.frac (1087812245235017586448467825684917785078725813995076437992110810020757865281401704523014383488356788979222838896316053929683375770363371951101117989991432964189683140726657781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G036082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P01AtanShifted_exact : atanS q11EdgeS005G036082P01AtanReduced = q11EdgeS005G036082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G036082P01AtanReduced q11EdgeS005G036082P01AtanRatio q11EdgeS005G036082P01AtanIndex q11EdgeS005G036082P01AtanSeries q11EdgeS005G036082P01AtanShifted
    q11EdgeS005G036082P01AtanIndex_exact q11EdgeS005G036082P01AtanRatio_exact q11EdgeS005G036082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G036082P01AtanSeries.lo = N3.frac (-14652981396507949247290799942731591408109724354137564570260416939703130512680919327338319350131670174660912497625291236385200995359608827663197127035204877038617) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0b45f0e298331b38
  have hBridge9 : q11EdgeS005G036082P01AtanSeries.hi = N3.frac (-14652981396366099442989136664857463553102606178726624541696243041859033979085155944051123512710454315740015427657880432075607517994471983535526635091589251320807) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e2feb9693f600bf6
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-14652981396507949247290799942731591408109724354137564570260416939703130512680919327338319350131670174660912497625291236385200995359608827663197127035204877038617 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (5439061226161560080712619233712673002054472152769738468637528846933816512831373548464728763128764233653931708951279326796008504681661194190700409217388496090395866479524913463 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G036082P01AtanSeries.lo) = N3.frac (5439061226161560080712619233712673002054472152769738468637528846933816512831373548464728763128764233653931708951279326796008504681661194190700409217388496090395866479524913463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-14652981396366099442989136664857463553102606178726624541696243041859033979085155944051123512710454315740015427657880432075607517994471983535526635091589251320807 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1087812245235017586448467825684917785078725813995076437992110810020757865281401704523014383488356788979222838896316053929683375770363371951101117989991432964189683140726657781 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G036082P01AtanSeries.hi) = N3.frac (1087812245235017586448467825684917785078725813995076437992110810020757865281401704523014383488356788979222838896316053929683375770363371951101117989991432964189683140726657781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G036082P01AtanShifted.lo = N3.frac (5439061226161560080712619233712673002054472152769738468637528846933816512831373548464728763128764233653931708951279326796008504681661194190700409217388496090395866479524913463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f557abd0e8b32ac0
  have hBridge21 : q11EdgeS005G036082P01AtanShifted.hi = N3.frac (1087812245235017586448467825684917785078725813995076437992110810020757865281401704523014383488356788979222838896316053929683375770363371951101117989991432964189683140726657781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b7d776ecd0d6b79f
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (5439061226161560080712619233712673002054472152769738468637528846933816512831373548464728763128764233653931708951279326796008504681661194190700409217388496090395866479524913463 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (5439061226161560080712619233712673002054472152769738468637528846933816512831373548464728763128764233653931708951279326796008504681661194190700409217388496090395866479524913463 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G036082P01AtanSeries.lo) = q11EdgeS005G036082P01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (1087812245235017586448467825684917785078725813995076437992110810020757865281401704523014383488356788979222838896316053929683375770363371951101117989991432964189683140726657781 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1087812245235017586448467825684917785078725813995076437992110810020757865281401704523014383488356788979222838896316053929683375770363371951101117989991432964189683140726657781 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G036082P01AtanSeries.hi) = q11EdgeS005G036082P01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G036082P01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_ffc82b5d2fd282ff : q11EdgeS005G036082P01AtanPositive.lo = N3.frac (3544462350457081799546125899888161906307160748791308873585445655313765565555538625998706806051620681318112526303254564952362467321583047130319636405731555864507300805702544651) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G036082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_47011c80c0c777e1 : q11EdgeS005G036082P01AtanPositive.hi = N3.frac (17722311752298936849334074334119066310142332726108987691156052800220805568074465533981822358000647400495103567700983943993651556121333872915708458421781151818132645015252819657) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G036082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P01AtanPositive_exact : atanP q11EdgeS005G036082P01AtanMagnitude = q11EdgeS005G036082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G036082P01AtanMagnitude q11EdgeS005G036082P01AtanReduced q11EdgeS005G036082P01AtanShifted q11EdgeS005G036082P01AtanPositive
    q11EdgeS005G036082P01AtanReduced_exact q11EdgeS005G036082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G036082P01AtanMagnitude = N3.frac (24568095856290104254639) (9497283354175000000000) := by simp only [q11EdgeS005G036082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (9497283354175000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 9497283354175000000000 < (24568095856290104254639 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G036082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G036082P01AtanShifted.lo = N3.frac (5439061226161560080712619233712673002054472152769738468637528846933816512831373548464728763128764233653931708951279326796008504681661194190700409217388496090395866479524913463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f557abd0e8b32ac0
  have hBridge24 : q11EdgeS005G036082P01AtanShifted.hi = N3.frac (1087812245235017586448467825684917785078725813995076437992110810020757865281401704523014383488356788979222838896316053929683375770363371951101117989991432964189683140726657781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b7d776ecd0d6b79f
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) - (1087812245235017586448467825684917785078725813995076437992110810020757865281401704523014383488356788979222838896316053929683375770363371951101117989991432964189683140726657781 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (3544462350457081799546125899888161906307160748791308873585445655313765565555538625998706806051620681318112526303254564952362467321583047130319636405731555864507300805702544651 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G036082P01AtanShifted.hi) = N3.frac (3544462350457081799546125899888161906307160748791308873585445655313765565555538625998706806051620681318112526303254564952362467321583047130319636405731555864507300805702544651) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (5439061226161560080712619233712673002054472152769738468637528846933816512831373548464728763128764233653931708951279326796008504681661194190700409217388496090395866479524913463 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (17722311752298936849334074334119066310142332726108987691156052800220805568074465533981822358000647400495103567700983943993651556121333872915708458421781151818132645015252819657 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G036082P01AtanShifted.lo) = N3.frac (17722311752298936849334074334119066310142332726108987691156052800220805568074465533981822358000647400495103567700983943993651556121333872915708458421781151818132645015252819657) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G036082P01AtanPositive.lo = N3.frac (3544462350457081799546125899888161906307160748791308873585445655313765565555538625998706806051620681318112526303254564952362467321583047130319636405731555864507300805702544651) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ffc82b5d2fd282ff
  have hBridge46 : q11EdgeS005G036082P01AtanPositive.hi = N3.frac (17722311752298936849334074334119066310142332726108987691156052800220805568074465533981822358000647400495103567700983943993651556121333872915708458421781151818132645015252819657) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_47011c80c0c777e1
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (3544462350457081799546125899888161906307160748791308873585445655313765565555538625998706806051620681318112526303254564952362467321583047130319636405731555864507300805702544651 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (3544462350457081799546125899888161906307160748791308873585445655313765565555538625998706806051620681318112526303254564952362467321583047130319636405731555864507300805702544651 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G036082P01AtanShifted.hi) = q11EdgeS005G036082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (17722311752298936849334074334119066310142332726108987691156052800220805568074465533981822358000647400495103567700983943993651556121333872915708458421781151818132645015252819657 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (17722311752298936849334074334119066310142332726108987691156052800220805568074465533981822358000647400495103567700983943993651556121333872915708458421781151818132645015252819657 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G036082P01AtanShifted.lo) = q11EdgeS005G036082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G036082P01AtanValue_exact : atanI q11EdgeS005G036082P01AtanArgument = q11EdgeS005G036082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G036082P01AtanArgument q11EdgeS005G036082P01AtanMagnitude q11EdgeS005G036082P01AtanPositive q11EdgeS005G036082P01AtanValue
    q11EdgeS005G036082P01AtanMagnitude_exact q11EdgeS005G036082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G036082P01AtanArgument = N3.frac (-24568095856290104254639) (9497283354175000000000) := by simp only [q11EdgeS005G036082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (9497283354175000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-24568095856290104254639 : Int) * 1 < (0 : Int) * 9497283354175000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G036082P01AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G036082P01AtanPositive.lo = N3.frac (3544462350457081799546125899888161906307160748791308873585445655313765565555538625998706806051620681318112526303254564952362467321583047130319636405731555864507300805702544651) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ffc82b5d2fd282ff
  have hBridge10 : q11EdgeS005G036082P01AtanPositive.hi = N3.frac (17722311752298936849334074334119066310142332726108987691156052800220805568074465533981822358000647400495103567700983943993651556121333872915708458421781151818132645015252819657) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_47011c80c0c777e1
  have hBridge11 : (-q11EdgeS005G036082P01AtanPositive.hi) = N3.frac (-17722311752298936849334074334119066310142332726108987691156052800220805568074465533981822358000647400495103567700983943993651556121333872915708458421781151818132645015252819657) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (17722311752298936849334074334119066310142332726108987691156052800220805568074465533981822358000647400495103567700983943993651556121333872915708458421781151818132645015252819657) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-1321526192604 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (-17722311752298936849334074334119066310142332726108987691156052800220805568074465533981822358000647400495103567700983943993651556121333872915708458421781151818132645015252819657 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 11441509671107750833259650648897338844984350144414286788993091467978100700607808441256078224073429359281812046153163492648787086315395672334894452197549534594999910758160007168 rfl
  have hInt14 : (-17722311752298936849334074334119066310142332726108987691156052800220805568074465533981822358000647400495103567700983943993651556121333872915708458421781151818132645015252819657 : Int) * 1099511627776 < ((-1321526192604 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3303478322160420220214762340462581536175513951986698555234394499610933985297048091215611906808605916604357022499430847212232045795545080673823900328794657405000089241839992831 rfl
  have hBridge15 : (rdn (-q11EdgeS005G036082P01AtanPositive.hi)) = N3.frac (-1321526192604) 1099511627776 := root129_rdn_cert (-1321526192604 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G036082P01AtanPositive.lo) = N3.frac (-3544462350457081799546125899888161906307160748791308873585445655313765565555538625998706806051620681318112526303254564952362467321583047130319636405731555864507300805702544651) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (3544462350457081799546125899888161906307160748791308873585445655313765565555538625998706806051620681318112526303254564952362467321583047130319636405731555864507300805702544651) (((859165191650390625 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((-1321526192602 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (-3544462350457081799546125899888161906307160748791308873585445655313765565555538625998706806051620681318112526303254564952362467321583047130319636405731555864507300805702544651 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2314110362931076321178912307861630530315579309384213113683892571162296248572505117001982855693084157174860937685385625260815297400407228139704297018981142085918827513668173823 rfl
  have hInt19 : (-3544462350457081799546125899888161906307160748791308873585445655313765565555538625998706806051620681318112526303254564952362467321583047130319636405731555864507300805702544651 : Int) * 1099511627776 ≤ (-1321526192602 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 634887235722557889515970290010353545916393509895983955161604622355510688608466189492355170483322898002372876045133242711388529021780922462039373486287696314081172486331826176 rfl
  have hBridge20 : (rup (-q11EdgeS005G036082P01AtanPositive.lo)) = N3.frac (-1321526192602) 1099511627776 := root129_rup_cert (-1321526192602 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G036082P01AtanValue.lo = N3.frac (-330381548151) (274877906944) := by simp only [q11EdgeS005G036082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G036082P01AtanValue.hi = N3.frac (-660763096301) (549755813888) := by simp only [q11EdgeS005G036082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1321526192604 : Int) * 274877906944 = (-330381548151 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G036082P01AtanPositive.hi)) = q11EdgeS005G036082P01AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1321526192602 : Int) * 549755813888 = (-660763096301 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G036082P01AtanPositive.lo)) = q11EdgeS005G036082P01AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G036082P01 : EV := ⟨⟨((638173849727 : Rat) / 1099511627776), ((638173849729 : Rat) / 1099511627776)⟩, ⟨((-1343232268209 : Rat) / 2199023255552), ((-83952016763 : Rat) / 137438953472)⟩, ⟨((-330381548151 : Rat) / 274877906944), ((-660763096301 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G036082P01AtU_exact : edge q11EdgeS005G036082P01U q11EdgeS005G036082Y = q11EdgeS005G036082P01 := by
  refine q11Edge082_exact q11EdgeS005G036082P01U q11EdgeS005G036082Y q11EdgeS005G036082P01LogArgument q11EdgeS005G036082P01AtanArgument q11EdgeS005G036082P01LogValue q11EdgeS005G036082P01AtanValue q11EdgeS005G036082P01
    q11EdgeS005G036082P01LogArgument_exact q11EdgeS005G036082P01AtanArgument_exact q11EdgeS005G036082P01LogValue_exact q11EdgeS005G036082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G036082P01U = N3.frac (-171976670994030729782473) (339619518267385243302500) := by simp only [q11EdgeS005G036082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G036082Y = N3.frac (26592393391690000000) (135847807306954097321) := by simp only [q11EdgeS005G036082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (339619518267385243302500 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-171976670994030729782473 : Int) * 1 < (0 : Int) * 339619518267385243302500 := by decide +kernel
  have hBridge19 : q11EdgeS005G036082P01U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (135847807306954097321 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 135847807306954097321 ≤ (26592393391690000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G036082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G036082P01LogValue.lo = N3.frac (-1343232268209) (1099511627776) := by simp only [q11EdgeS005G036082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G036082P01LogValue.hi = N3.frac (-83952016763) (68719476736) := by simp only [q11EdgeS005G036082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-1343232268209 : Int) * (2199023255552 : Int) = (-1343232268209 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P01LogValue.lo) = N3.frac (-1343232268209) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-83952016763 : Int) * (137438953472 : Int) = (-83952016763 : Int) * 2 * 68719476736 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P01LogValue.hi) = N3.frac (-83952016763) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G036082P01AtanValue.lo = N3.frac (-330381548151) (274877906944) := by simp only [q11EdgeS005G036082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G036082P01AtanValue.hi = N3.frac (-660763096301) (549755813888) := by simp only [q11EdgeS005G036082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-83952016763 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-221390970235 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P01LogValue.hi) - (1 : Rat)) = N3.frac (-221390970235) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (339619518267385243302500 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (9335390233866842901870339424256000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-171976670994030729782473 : Int) * (-221390970235 : Int) * (9335390233866842901870339424256000 : Int) = (7614816409830769031989361593538231 : Int) * 339619518267385243302500 * 137438953472 := by decide +kernel
  have hBridge47 : (q11EdgeS005G036082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P01LogValue.hi) - (1 : Rat))) = N3.frac (7614816409830769031989361593538231) (9335390233866842901870339424256000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (135847807306954097321 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (291730944808338840683448107008 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (26592393391690000000 : Int) * (-330381548151 : Int) * (291730944808338840683448107008 : Int) = (-68637782013960655767696796875 : Int) * 135847807306954097321 * 274877906944 := by decide +kernel
  have hBridge52 : (q11EdgeS005G036082Y * q11EdgeS005G036082P01AtanValue.lo) = N3.frac (-68637782013960655767696796875) (291730944808338840683448107008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (9335390233866842901870339424256000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (291730944808338840683448107008 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (9335390233866842901870339424256000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((7614816409830769031989361593538231 : Int) * 291730944808338840683448107008 + (-68637782013960655767696796875 : Int) * 9335390233866842901870339424256000) * (9335390233866842901870339424256000 : Int) = (5418407385384028047423064093538231 : Int) * 9335390233866842901870339424256000 * 291730944808338840683448107008 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G036082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G036082Y * q11EdgeS005G036082P01AtanValue.lo)) = N3.frac (5418407385384028047423064093538231) (9335390233866842901870339424256000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-1343232268209 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-3542255523761 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P01LogValue.lo) - (1 : Rat)) = N3.frac (-3542255523761) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (339619518267385243302500 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (746831218709347432149627153940480000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-171976670994030729782473 : Int) * (-3542255523761 : Int) * (746831218709347432149627153940480000 : Int) = (609185312786633499230142958212840953 : Int) * 339619518267385243302500 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G036082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P01LogValue.lo) - (1 : Rat))) = N3.frac (609185312786633499230142958212840953) (746831218709347432149627153940480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (135847807306954097321 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (583461889616677681366896214016 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (26592393391690000000 : Int) * (-660763096301 : Int) * (583461889616677681366896214016 : Int) = (-137275564027713558462021015625 : Int) * 135847807306954097321 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G036082Y * q11EdgeS005G036082P01AtanValue.hi) = N3.frac (-137275564027713558462021015625) (583461889616677681366896214016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (746831218709347432149627153940480000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (583461889616677681366896214016 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (746831218709347432149627153940480000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((609185312786633499230142958212840953 : Int) * 583461889616677681366896214016 + (-137275564027713558462021015625 : Int) * 746831218709347432149627153940480000) * (746831218709347432149627153940480000 : Int) = (433472590831160144398756058212840953 : Int) * 746831218709347432149627153940480000 * 583461889616677681366896214016 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G036082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G036082Y * q11EdgeS005G036082P01AtanValue.hi)) = N3.frac (433472590831160144398756058212840953) (746831218709347432149627153940480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (9335390233866842901870339424256000 : Nat) := by decide +kernel
  have hInt79 : (638173849727 : Int) * 9335390233866842901870339424256000 ≤ (5418407385384028047423064093538231 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (5418407385384028047423064093538231 : Int) * 1099511627776 < ((638173849727 : Int)+1) * 9335390233866842901870339424256000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G036082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G036082Y * q11EdgeS005G036082P01AtanValue.lo))) = N3.frac (638173849727) 1099511627776 := root129_rdn_cert (638173849727 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (746831218709347432149627153940480000 : Nat) := by decide +kernel
  have hInt83 : ((638173849729 : Int)-1) * 746831218709347432149627153940480000 < (433472590831160144398756058212840953 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (433472590831160144398756058212840953 : Int) * 1099511627776 ≤ (638173849729 : Int) * 746831218709347432149627153940480000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G036082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G036082Y * q11EdgeS005G036082P01AtanValue.hi))) = N3.frac (638173849729) 1099511627776 := root129_rup_cert (638173849729 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G036082P01.g.lo = N3.frac (638173849727) (1099511627776) := by simp only [q11EdgeS005G036082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (638173849727 : Int) * 1099511627776 = (638173849727 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G036082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G036082Y * q11EdgeS005G036082P01AtanValue.lo))) = q11EdgeS005G036082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G036082P01.g.hi = N3.frac (638173849729) (1099511627776) := by simp only [q11EdgeS005G036082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (638173849729 : Int) * 1099511627776 = (638173849729 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G036082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G036082Y * q11EdgeS005G036082P01AtanValue.hi))) = q11EdgeS005G036082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G036082P01.l.lo = N3.frac (-1343232268209) (2199023255552) := by simp only [q11EdgeS005G036082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-1343232268209 : Int) * 2199023255552 = (-1343232268209 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P01LogValue.lo) = q11EdgeS005G036082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G036082P01.l.hi = N3.frac (-83952016763) (137438953472) := by simp only [q11EdgeS005G036082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-83952016763 : Int) * 137438953472 = (-83952016763 : Int) * 137438953472 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P01LogValue.hi) = q11EdgeS005G036082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G036082P01.a.lo = N3.frac (-330381548151) (274877906944) := by simp only [q11EdgeS005G036082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-330381548151 : Int) * 274877906944 = (-330381548151 : Int) * 274877906944 := by decide +kernel
  have hBridge110 : q11EdgeS005G036082P01AtanValue.lo = q11EdgeS005G036082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G036082P01.a.hi = N3.frac (-660763096301) (549755813888) := by simp only [q11EdgeS005G036082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-660763096301 : Int) * 549755813888 = (-660763096301 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G036082P01AtanValue.hi = q11EdgeS005G036082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G036082P01_exact : edge (q11EdgeS005G036082X - pinnedEdge 1) q11EdgeS005G036082Y = q11EdgeS005G036082P01 := by
  rw [q11EdgeS005G036082P01U_exact]
  exact q11EdgeS005G036082P01AtU_exact

end Li2Lean.P0.Q11Data
end
