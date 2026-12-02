/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G039.Coordinates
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

def q11EdgeS005G039082P03U : Rat := ((-6431466613158079899360681 : Rat) / 8300648043289576753561250)
def q11EdgeS005G039082P03LogArgument : Rat := ((41418166387765581545690917236375039033232528783761 : Rat) / 68900757938567079274576820882470572914557501562500)
def q11EdgeS005G039082P03AtanArgument : Rat := ((-2143822204386026633120227 : Rat) / 77748591697512500000000)
theorem q11EdgeS005G039082P03U_exact : q11EdgeS005G039082X - pinnedEdge 3 = q11EdgeS005G039082P03U := by
  have hBridge1 : q11EdgeS005G039082X = N3.frac (-4974246344408377713539599) (33202592173158307014245000) := by simp only [q11EdgeS005G039082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8300648043289576753561250 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-4974246344408377713539599 : Int) * 32 - (20 : Int) * 33202592173158307014245000) * (8300648043289576753561250 : Int) = (-6431466613158079899360681 : Int) * 33202592173158307014245000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G039082X - pinnedEdge 3) = N3.frac (-6431466613158079899360681) (8300648043289576753561250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G039082P03U = N3.frac (-6431466613158079899360681) (8300648043289576753561250) := by simp only [q11EdgeS005G039082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (8300648043289576753561250 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (8300648043289576753561250 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-6431466613158079899360681 : Int) * 8300648043289576753561250 = (-6431466613158079899360681 : Int) * 8300648043289576753561250 := by decide +kernel
  have hBridge12 : (q11EdgeS005G039082X - pinnedEdge 3) = q11EdgeS005G039082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G039082P03LogArgument_exact : q11EdgeS005G039082P03U ^ 2 + q11EdgeS005G039082Y ^ 2 = q11EdgeS005G039082P03LogArgument := by
  have hBridge1 : q11EdgeS005G039082P03U = N3.frac (-6431466613158079899360681) (8300648043289576753561250) := by simp only [q11EdgeS005G039082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (8300648043289576753561250 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (8300648043289576753561250 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (68900757938567079274576820882470572914557501562500 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-6431466613158079899360681 : Int) * (-6431466613158079899360681 : Int) * (68900757938567079274576820882470572914557501562500 : Int) = (41363762796167062958874229047468789033232528783761 : Int) * 8300648043289576753561250 * 8300648043289576753561250 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082P03U * q11EdgeS005G039082P03U) = N3.frac (41363762796167062958874229047468789033232528783761) (68900757938567079274576820882470572914557501562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P03U ^ 2) = (q11EdgeS005G039082P03U * q11EdgeS005G039082P03U) := pow_two q11EdgeS005G039082P03U
  have hBridge8 : (q11EdgeS005G039082P03U ^ 2) = N3.frac (41363762796167062958874229047468789033232528783761) (68900757938567079274576820882470572914557501562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082Y = N3.frac (186596620074030000000) (6640518434631661402849) := by simp only [q11EdgeS005G039082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (6640518434631661402849 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (6640518434631661402849 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (44096485080682930735729165364781166665316801 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (186596620074030000000 : Int) * (186596620074030000000 : Int) * (44096485080682930735729165364781166665316801 : Int) = (34818298623051895562680440900000000000000 : Int) * 6640518434631661402849 * 6640518434631661402849 := by decide +kernel
  have hBridge14 : (q11EdgeS005G039082Y * q11EdgeS005G039082Y) = N3.frac (34818298623051895562680440900000000000000) (44096485080682930735729165364781166665316801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G039082Y ^ 2) = (q11EdgeS005G039082Y * q11EdgeS005G039082Y) := pow_two q11EdgeS005G039082Y
  have hBridge16 : (q11EdgeS005G039082Y ^ 2) = N3.frac (34818298623051895562680440900000000000000) (44096485080682930735729165364781166665316801) := hBridge15.trans hBridge14
  have hInt17 : (68900757938567079274576820882470572914557501562500 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (44096485080682930735729165364781166665316801 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (68900757938567079274576820882470572914557501562500 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((41363762796167062958874229047468789033232528783761 : Int) * 44096485080682930735729165364781166665316801 + (34818298623051895562680440900000000000000 : Int) * 68900757938567079274576820882470572914557501562500) * (68900757938567079274576820882470572914557501562500 : Int) = (41418166387765581545690917236375039033232528783761 : Int) * 68900757938567079274576820882470572914557501562500 * 44096485080682930735729165364781166665316801 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G039082P03U ^ 2) + (q11EdgeS005G039082Y ^ 2)) = N3.frac (41418166387765581545690917236375039033232528783761) (68900757938567079274576820882470572914557501562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G039082P03LogArgument = N3.frac (41418166387765581545690917236375039033232528783761) (68900757938567079274576820882470572914557501562500) := by simp only [q11EdgeS005G039082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (68900757938567079274576820882470572914557501562500 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (68900757938567079274576820882470572914557501562500 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (41418166387765581545690917236375039033232528783761 : Int) * 68900757938567079274576820882470572914557501562500 = (41418166387765581545690917236375039033232528783761 : Int) * 68900757938567079274576820882470572914557501562500 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G039082P03U ^ 2) + (q11EdgeS005G039082Y ^ 2)) = q11EdgeS005G039082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G039082P03AtanArgument_exact : q11EdgeS005G039082P03U / q11EdgeS005G039082Y = q11EdgeS005G039082P03AtanArgument := by
  have hBridge1 : q11EdgeS005G039082P03U = N3.frac (-6431466613158079899360681) (8300648043289576753561250) := by simp only [q11EdgeS005G039082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082Y = N3.frac (186596620074030000000) (6640518434631661402849) := by simp only [q11EdgeS005G039082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (8300648043289576753561250 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6640518434631661402849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (77748591697512500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (186596620074030000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-6431466613158079899360681 : Int) * 6640518434631661402849 * (77748591697512500000000 : Int) = (-2143822204386026633120227 : Int) * 8300648043289576753561250 * (186596620074030000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082P03U / q11EdgeS005G039082Y) = N3.frac (-2143822204386026633120227) (77748591697512500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G039082P03AtanArgument = N3.frac (-2143822204386026633120227) (77748591697512500000000) := by simp only [q11EdgeS005G039082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (77748591697512500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (77748591697512500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-2143822204386026633120227 : Int) * 77748591697512500000000 = (-2143822204386026633120227 : Int) * 77748591697512500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G039082P03U / q11EdgeS005G039082Y) = q11EdgeS005G039082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G039082P03LogK : Int := -1
def q11EdgeS005G039082P03LogDown : Rat := ((660947091251 : Rat) / 549755813888)
def q11EdgeS005G039082P03LogUp : Rat := ((1321894182503 : Rat) / 1099511627776)
def q11EdgeS005G039082P03LogY : Rat := ((111191277363 : Rat) / 1210702905139)
theorem q11EdgeS005G039082P03LogK_exact : logRed q11EdgeS005G039082P03LogArgument = q11EdgeS005G039082P03LogK := by
  have hBridge1 : q11EdgeS005G039082P03LogArgument = N3.frac (41418166387765581545690917236375039033232528783761) (68900757938567079274576820882470572914557501562500) := by simp only [q11EdgeS005G039082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68900757938567079274576820882470572914557501562500 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (13785968130297008339571891546774337696604345487841 : Int) * 41418166387765581545690917236375039033232528783761 + (-8287129763451624954926799598867169279365572727004 : Int) * 68900757938567079274576820882470572914557501562500 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G039082P03LogArgument.num = (41418166387765581545690917236375039033232528783761 : Int) ∧ q11EdgeS005G039082P03LogArgument.den = (68900757938567079274576820882470572914557501562500 : Nat) := N3.canonical hInt2 (13785968130297008339571891546774337696604345487841) (-8287129763451624954926799598867169279365572727004) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 164 ≤ 41418166387765581545690917236375039033232528783761 := by decide +kernel
  have hInt6 : (41418166387765581545690917236375039033232528783761 : Nat) < 2 ^ (164 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 41418166387765581545690917236375039033232528783761 = 164 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 165 ≤ 68900757938567079274576820882470572914557501562500 := by decide +kernel
  have hInt9 : (68900757938567079274576820882470572914557501562500 : Nat) < 2 ^ (165 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 68900757938567079274576820882470572914557501562500 = 165 := N3.log2 hInt8 hInt9
  have hInt11 : (-1 : Int) < 0 := by decide +kernel
  have hInt12 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge13 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge13]
  have hBridge16 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge15
  have hBridge17 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge16.trans hBridge14
  have hInt18 : (68900757938567079274576820882470572914557501562500 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (34450378969283539637288410441235286457278750781250 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (41418166387765581545690917236375039033232528783761 : Int) * 2 * (34450378969283539637288410441235286457278750781250 : Int) = (41418166387765581545690917236375039033232528783761 : Int) * 68900757938567079274576820882470572914557501562500 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G039082P03LogArgument / pow2z (-1 : Int)) = N3.frac (41418166387765581545690917236375039033232528783761) (34450378969283539637288410441235286457278750781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (34450378969283539637288410441235286457278750781250 : Int) := by decide +kernel
  have hInt41 : 0 < (3 : Int) := by decide +kernel
  have hInt42 : (41418166387765581545690917236375039033232528783761 : Int) * 3 ≤ (4 : Int) * 34450378969283539637288410441235286457278750781250 := by decide +kernel
  have hBridge43 : (q11EdgeS005G039082P03LogArgument / pow2z (-1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : 0 < (34450378969283539637288410441235286457278750781250 : Int) := by decide +kernel
  have hInt46 : (2 : Int) * 34450378969283539637288410441235286457278750781250 ≤ (41418166387765581545690917236375039033232528783761 : Int) * 3 := by decide +kernel
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G039082P03LogArgument / pow2z (-1 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (164 : Int) - 165 = -1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G039082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G039082P03LogArgument.den : Int) = -1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 41418166387765581545690917236375039033232528783761 : Int) - (Nat.log2 68900757938567079274576820882470572914557501562500 : Int)) = -1
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS005G039082P03LogArgument (-1) he hBridge43 hBridge47
theorem q11EdgeS005G039082P03LogDown_exact : rdn (q11EdgeS005G039082P03LogArgument / pow2z q11EdgeS005G039082P03LogK) = q11EdgeS005G039082P03LogDown := by
  have hInt1 : (-1 : Int) < 0 := by decide +kernel
  have hInt2 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge3 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge3]
  have hBridge6 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge5
  have hBridge7 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS005G039082P03LogK = pow2z (-1 : Int) := by simp only [q11EdgeS005G039082P03LogK]
  have hBridge9 : pow2z q11EdgeS005G039082P03LogK = N3.frac (1) (2) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G039082P03LogArgument = N3.frac (41418166387765581545690917236375039033232528783761) (68900757938567079274576820882470572914557501562500) := by simp only [q11EdgeS005G039082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (68900757938567079274576820882470572914557501562500 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (34450378969283539637288410441235286457278750781250 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (41418166387765581545690917236375039033232528783761 : Int) * 2 * (34450378969283539637288410441235286457278750781250 : Int) = (41418166387765581545690917236375039033232528783761 : Int) * 68900757938567079274576820882470572914557501562500 * (1 : Int) := by decide +kernel
  have hBridge16 : (q11EdgeS005G039082P03LogArgument / pow2z q11EdgeS005G039082P03LogK) = N3.frac (41418166387765581545690917236375039033232528783761) (34450378969283539637288410441235286457278750781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (34450378969283539637288410441235286457278750781250 : Nat) := by decide +kernel
  have hInt18 : (1321894182502 : Int) * 34450378969283539637288410441235286457278750781250 ≤ (41418166387765581545690917236375039033232528783761 : Int) * 1099511627776 := by decide +kernel
  have hInt19 : (41418166387765581545690917236375039033232528783761 : Int) * 1099511627776 < ((1321894182502 : Int)+1) * 34450378969283539637288410441235286457278750781250 := by decide +kernel
  have hBridge20 : (rdn (q11EdgeS005G039082P03LogArgument / pow2z q11EdgeS005G039082P03LogK)) = N3.frac (1321894182502) 1099511627776 := root129_rdn_cert (1321894182502 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G039082P03LogDown = N3.frac (660947091251) (549755813888) := by simp only [q11EdgeS005G039082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1321894182502 : Int) * 549755813888 = (660947091251 : Int) * 1099511627776 := by decide +kernel
  have hBridge25 : (rdn (q11EdgeS005G039082P03LogArgument / pow2z q11EdgeS005G039082P03LogK)) = q11EdgeS005G039082P03LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS005G039082P03LogUp_exact : rup (q11EdgeS005G039082P03LogArgument / pow2z q11EdgeS005G039082P03LogK) = q11EdgeS005G039082P03LogUp := by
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
  have hBridge15 : pow2z q11EdgeS005G039082P03LogK = pow2z (-1 : Int) := by simp only [q11EdgeS005G039082P03LogK]
  have hBridge16 : pow2z q11EdgeS005G039082P03LogK = N3.frac (1) (2) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS005G039082P03LogArgument = N3.frac (41418166387765581545690917236375039033232528783761) (68900757938567079274576820882470572914557501562500) := by simp only [q11EdgeS005G039082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (68900757938567079274576820882470572914557501562500 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (34450378969283539637288410441235286457278750781250 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (41418166387765581545690917236375039033232528783761 : Int) * 2 * (34450378969283539637288410441235286457278750781250 : Int) = (41418166387765581545690917236375039033232528783761 : Int) * 68900757938567079274576820882470572914557501562500 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G039082P03LogArgument / pow2z q11EdgeS005G039082P03LogK) = N3.frac (41418166387765581545690917236375039033232528783761) (34450378969283539637288410441235286457278750781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (34450378969283539637288410441235286457278750781250 : Nat) := by decide +kernel
  have hInt25 : ((1321894182503 : Int)-1) * 34450378969283539637288410441235286457278750781250 < (41418166387765581545690917236375039033232528783761 : Int) * 1099511627776 := by decide +kernel
  have hInt26 : (41418166387765581545690917236375039033232528783761 : Int) * 1099511627776 ≤ (1321894182503 : Int) * 34450378969283539637288410441235286457278750781250 := by decide +kernel
  have hBridge27 : (rup (q11EdgeS005G039082P03LogArgument / pow2z q11EdgeS005G039082P03LogK)) = N3.frac (1321894182503) 1099511627776 := root129_rup_cert (1321894182503 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS005G039082P03LogUp = N3.frac (1321894182503) (1099511627776) := by simp only [q11EdgeS005G039082P03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt29 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1321894182503 : Int) * 1099511627776 = (1321894182503 : Int) * 1099511627776 := by decide +kernel
  have hBridge32 : (rup (q11EdgeS005G039082P03LogArgument / pow2z q11EdgeS005G039082P03LogK)) = q11EdgeS005G039082P03LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS005G039082P03LogY_exact : logCoordinate q11EdgeS005G039082P03LogDown = q11EdgeS005G039082P03LogY := by
  have hBridge1 : q11EdgeS005G039082P03LogDown = N3.frac (660947091251) (549755813888) := by simp only [q11EdgeS005G039082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((660947091251 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (111191277363 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G039082P03LogDown - (1 : Rat)) = N3.frac (111191277363) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((660947091251 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1210702905139 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G039082P03LogDown + (1 : Rat)) = N3.frac (1210702905139) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1210702905139 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1210702905139 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (111191277363 : Int) * 549755813888 * (1210702905139 : Int) = (111191277363 : Int) * 549755813888 * (1210702905139 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G039082P03LogDown - (1 : Rat)) / (q11EdgeS005G039082P03LogDown + (1 : Rat))) = N3.frac (111191277363) (1210702905139) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G039082P03LogDown = ((q11EdgeS005G039082P03LogDown - (1 : Rat)) / (q11EdgeS005G039082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G039082P03LogDown = N3.frac (111191277363) (1210702905139) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G039082P03LogY = N3.frac (111191277363) (1210702905139) := by simp only [q11EdgeS005G039082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1210702905139 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1210702905139 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (111191277363 : Int) * 1210702905139 = (111191277363 : Int) * 1210702905139 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G039082P03LogDown = q11EdgeS005G039082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G039082P03LogH0 : Rat := ((373219270152974562652188884751262046574399836969836577158473346293973054656053058975626971160164656875117201754254095751476 : Rat) / 372167576778536036370262838431962167317386755026256423420982148989527411844022969153364284292175378781664688956916764283055)
def q11EdgeS005G039082P03LogH1 : Rat := ((255193115385804290690206591015534838077925598811215072940800510157078892194921844686038981849761527 : Rat) / 761701165993334114439666332848357313022410067927491013942923689633062033887294659592411458141207365)
def q11EdgeS005G039082P03LogH2 : Rat := ((34853310267078370967801439576104120872536653823469484400572976964857684896 : Rat) / 173216076268560063117905762230752383620093369291019503613247294475539073855)
def q11EdgeS005G039082P03LogH3 : Rat := ((3398633244954869622741706132501146293837696704225 : Rat) / 23634315201879202122715982976117182073938776891451)
def q11EdgeS005G039082P03LogH4 : Rat := ((16235088271086699124806452 : Rat) / 145114350926689428828322779)
def q11EdgeS005G039082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G039082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G039082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G039082P03LogP1 : Rat := ((12363500161615596233769 : Rat) / 1465801524512014432609321)
def q11EdgeS005G039082P03LogP2 : Rat := ((152856136246268874192007008996648577295945361 : Rat) / 2148574109261745647519634816010652915812616081041)
def q11EdgeS005G039082P03LogP3 : Rat := ((1889836865184680823503851648674324331560428779097319167346007095609 : Rat) / 3149383204882910238507377495104588793092606714382172792968132626827983161)
def q11EdgeS005G039082P03LogP4 : Rat := ((23364998388137913112768985356088452799002794011758137339397813220211750908386250697420321 : Rat) / 4616370702989903723876765653626407957711576169257521296623779937170072932650270664196433079643681)
def q11EdgeS005G039082P03LogP5 : Rat := ((288873161347891234269679816562986175278871509300518013241251391039407854730722178435622241455046280211567019849 : Rat) / 6766683214155200661277506153308403042134304636841025880381493617991407488073144893697532441675915977848448890125759350601)
def q11EdgeS005G039082P03LogP6 : Rat := ((3571483377011061482066381636881593805046791200804954848497487249509249798020340014367234753067093799725896396583235385617775667080881 : Rat) / 9918614571198550968369067915601122550759678180647339787570075822713520043510055167349121507288457927125148036554655547865561924570977686899551921)
theorem q11EdgeS005G039082P03LogH6_exact : hsum (q11EdgeS005G039082P03LogY ^ 2) 6 0 = q11EdgeS005G039082P03LogH6 := by
  have hBridge1 : q11EdgeS005G039082P03LogY = N3.frac (111191277363) (1210702905139) := by simp only [q11EdgeS005G039082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1210702905139 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1210702905139 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1465801524512014432609321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (111191277363 : Int) * (111191277363 : Int) * (1465801524512014432609321 : Int) = (12363500161615596233769 : Int) * 1210702905139 * 1210702905139 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082P03LogY * q11EdgeS005G039082P03LogY) = N3.frac (12363500161615596233769) (1465801524512014432609321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P03LogY ^ 2) = (q11EdgeS005G039082P03LogY * q11EdgeS005G039082P03LogY) := pow_two q11EdgeS005G039082P03LogY
  have hBridge8 : (q11EdgeS005G039082P03LogY ^ 2) = N3.frac (12363500161615596233769) (1465801524512014432609321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082P03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G039082P03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G039082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G039082P03LogH5_exact : hsum (q11EdgeS005G039082P03LogY ^ 2) 5 1 = q11EdgeS005G039082P03LogH5 := by
  have hBridge1 : q11EdgeS005G039082P03LogY = N3.frac (111191277363) (1210702905139) := by simp only [q11EdgeS005G039082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1210702905139 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1210702905139 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1465801524512014432609321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (111191277363 : Int) * (111191277363 : Int) * (1465801524512014432609321 : Int) = (12363500161615596233769 : Int) * 1210702905139 * 1210702905139 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082P03LogY * q11EdgeS005G039082P03LogY) = N3.frac (12363500161615596233769) (1465801524512014432609321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P03LogY ^ 2) = (q11EdgeS005G039082P03LogY * q11EdgeS005G039082P03LogY) := pow_two q11EdgeS005G039082P03LogY
  have hBridge8 : (q11EdgeS005G039082P03LogY ^ 2) = N3.frac (12363500161615596233769) (1465801524512014432609321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082P03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G039082P03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G039082P03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G039082P03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1465801524512014432609321 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (12363500161615596233769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1465801524512014432609321 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G039082P03LogY ^ 2) * q11EdgeS005G039082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G039082P03LogY ^ 2) * q11EdgeS005G039082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G039082P03LogY ^ 2) * q11EdgeS005G039082P03LogH6)) = q11EdgeS005G039082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G039082P03LogY ^ 2) 5 0 q11EdgeS005G039082P03LogH6 q11EdgeS005G039082P03LogH5 q11EdgeS005G039082P03LogH6_exact hBridge32
theorem q11EdgeS005G039082P03LogH4_exact : hsum (q11EdgeS005G039082P03LogY ^ 2) 4 2 = q11EdgeS005G039082P03LogH4 := by
  have hBridge1 : q11EdgeS005G039082P03LogY = N3.frac (111191277363) (1210702905139) := by simp only [q11EdgeS005G039082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1210702905139 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1210702905139 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1465801524512014432609321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (111191277363 : Int) * (111191277363 : Int) * (1465801524512014432609321 : Int) = (12363500161615596233769 : Int) * 1210702905139 * 1210702905139 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082P03LogY * q11EdgeS005G039082P03LogY) = N3.frac (12363500161615596233769) (1465801524512014432609321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P03LogY ^ 2) = (q11EdgeS005G039082P03LogY * q11EdgeS005G039082P03LogY) := pow_two q11EdgeS005G039082P03LogY
  have hBridge8 : (q11EdgeS005G039082P03LogY ^ 2) = N3.frac (12363500161615596233769) (1465801524512014432609321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082P03LogH4 = N3.frac (16235088271086699124806452) (145114350926689428828322779) := by simp only [q11EdgeS005G039082P03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G039082P03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G039082P03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1465801524512014432609321 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (16123816769632158758702531 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (12363500161615596233769 : Int) * (1 : Int) * (16123816769632158758702531 : Int) = (12363500161615596233769 : Int) * 1465801524512014432609321 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G039082P03LogY ^ 2) * q11EdgeS005G039082P03LogH5) = N3.frac (12363500161615596233769) (16123816769632158758702531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (16123816769632158758702531 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (145114350926689428828322779 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 16123816769632158758702531 + (12363500161615596233769 : Int) * 9) * (145114350926689428828322779 : Int) = (16235088271086699124806452 : Int) * 9 * 16123816769632158758702531 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G039082P03LogY ^ 2) * q11EdgeS005G039082P03LogH5)) = N3.frac (16235088271086699124806452) (145114350926689428828322779) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (145114350926689428828322779 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (145114350926689428828322779 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (16235088271086699124806452 : Int) * 145114350926689428828322779 = (16235088271086699124806452 : Int) * 145114350926689428828322779 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G039082P03LogY ^ 2) * q11EdgeS005G039082P03LogH5)) = q11EdgeS005G039082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G039082P03LogY ^ 2) 4 1 q11EdgeS005G039082P03LogH5 q11EdgeS005G039082P03LogH4 q11EdgeS005G039082P03LogH5_exact hBridge32
theorem q11EdgeS005G039082P03LogH3_exact : hsum (q11EdgeS005G039082P03LogY ^ 2) 3 3 = q11EdgeS005G039082P03LogH3 := by
  have hBridge1 : q11EdgeS005G039082P03LogY = N3.frac (111191277363) (1210702905139) := by simp only [q11EdgeS005G039082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1210702905139 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1210702905139 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1465801524512014432609321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (111191277363 : Int) * (111191277363 : Int) * (1465801524512014432609321 : Int) = (12363500161615596233769 : Int) * 1210702905139 * 1210702905139 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082P03LogY * q11EdgeS005G039082P03LogY) = N3.frac (12363500161615596233769) (1465801524512014432609321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P03LogY ^ 2) = (q11EdgeS005G039082P03LogY * q11EdgeS005G039082P03LogY) := pow_two q11EdgeS005G039082P03LogY
  have hBridge8 : (q11EdgeS005G039082P03LogY ^ 2) = N3.frac (12363500161615596233769) (1465801524512014432609321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082P03LogH3 = N3.frac (3398633244954869622741706132501146293837696704225) (23634315201879202122715982976117182073938776891451) := by simp only [q11EdgeS005G039082P03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G039082P03LogH4 = N3.frac (16235088271086699124806452) (145114350926689428828322779) := by simp only [q11EdgeS005G039082P03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1465801524512014432609321 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (145114350926689428828322779 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (23634315201879202122715982976117182073938776891451 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (12363500161615596233769 : Int) * (16235088271086699124806452 : Int) * (23634315201879202122715982976117182073938776891451 : Int) = (22302501829269319496565707341548854703585719732 : Int) * 1465801524512014432609321 * 145114350926689428828322779 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G039082P03LogY ^ 2) * q11EdgeS005G039082P03LogH4) = N3.frac (22302501829269319496565707341548854703585719732) (23634315201879202122715982976117182073938776891451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (23634315201879202122715982976117182073938776891451 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (23634315201879202122715982976117182073938776891451 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 23634315201879202122715982976117182073938776891451 + (22302501829269319496565707341548854703585719732 : Int) * 7) * (23634315201879202122715982976117182073938776891451 : Int) = (3398633244954869622741706132501146293837696704225 : Int) * 7 * 23634315201879202122715982976117182073938776891451 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G039082P03LogY ^ 2) * q11EdgeS005G039082P03LogH4)) = N3.frac (3398633244954869622741706132501146293837696704225) (23634315201879202122715982976117182073938776891451) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23634315201879202122715982976117182073938776891451 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (23634315201879202122715982976117182073938776891451 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3398633244954869622741706132501146293837696704225 : Int) * 23634315201879202122715982976117182073938776891451 = (3398633244954869622741706132501146293837696704225 : Int) * 23634315201879202122715982976117182073938776891451 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G039082P03LogY ^ 2) * q11EdgeS005G039082P03LogH4)) = q11EdgeS005G039082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G039082P03LogY ^ 2) 3 2 q11EdgeS005G039082P03LogH4 q11EdgeS005G039082P03LogH3 q11EdgeS005G039082P03LogH4_exact hBridge32
theorem q11EdgeS005G039082P03LogH2_exact : hsum (q11EdgeS005G039082P03LogY ^ 2) 2 4 = q11EdgeS005G039082P03LogH2 := by
  have hBridge1 : q11EdgeS005G039082P03LogY = N3.frac (111191277363) (1210702905139) := by simp only [q11EdgeS005G039082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1210702905139 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1210702905139 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1465801524512014432609321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (111191277363 : Int) * (111191277363 : Int) * (1465801524512014432609321 : Int) = (12363500161615596233769 : Int) * 1210702905139 * 1210702905139 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082P03LogY * q11EdgeS005G039082P03LogY) = N3.frac (12363500161615596233769) (1465801524512014432609321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P03LogY ^ 2) = (q11EdgeS005G039082P03LogY * q11EdgeS005G039082P03LogY) := pow_two q11EdgeS005G039082P03LogY
  have hBridge8 : (q11EdgeS005G039082P03LogY ^ 2) = N3.frac (12363500161615596233769) (1465801524512014432609321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082P03LogH2 = N3.frac (34853310267078370967801439576104120872536653823469484400572976964857684896) (173216076268560063117905762230752383620093369291019503613247294475539073855) := by simp only [q11EdgeS005G039082P03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G039082P03LogH3 = N3.frac (3398633244954869622741706132501146293837696704225) (23634315201879202122715982976117182073938776891451) := by simp only [q11EdgeS005G039082P03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1465801524512014432609321 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (23634315201879202122715982976117182073938776891451 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (34643215253712012623581152446150476724018673858203900722649458895107814771 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (12363500161615596233769 : Int) * (3398633244954869622741706132501146293837696704225 : Int) * (34643215253712012623581152446150476724018673858203900722649458895107814771 : Int) = (42019002673271668844057425990728829703595993053116735584703613949974025 : Int) * 1465801524512014432609321 * 23634315201879202122715982976117182073938776891451 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G039082P03LogY ^ 2) * q11EdgeS005G039082P03LogH3) = N3.frac (42019002673271668844057425990728829703595993053116735584703613949974025) (34643215253712012623581152446150476724018673858203900722649458895107814771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (34643215253712012623581152446150476724018673858203900722649458895107814771 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (173216076268560063117905762230752383620093369291019503613247294475539073855 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 34643215253712012623581152446150476724018673858203900722649458895107814771 + (42019002673271668844057425990728829703595993053116735584703613949974025 : Int) * 5) * (173216076268560063117905762230752383620093369291019503613247294475539073855 : Int) = (34853310267078370967801439576104120872536653823469484400572976964857684896 : Int) * 5 * 34643215253712012623581152446150476724018673858203900722649458895107814771 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G039082P03LogY ^ 2) * q11EdgeS005G039082P03LogH3)) = N3.frac (34853310267078370967801439576104120872536653823469484400572976964857684896) (173216076268560063117905762230752383620093369291019503613247294475539073855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (173216076268560063117905762230752383620093369291019503613247294475539073855 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (173216076268560063117905762230752383620093369291019503613247294475539073855 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (34853310267078370967801439576104120872536653823469484400572976964857684896 : Int) * 173216076268560063117905762230752383620093369291019503613247294475539073855 = (34853310267078370967801439576104120872536653823469484400572976964857684896 : Int) * 173216076268560063117905762230752383620093369291019503613247294475539073855 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G039082P03LogY ^ 2) * q11EdgeS005G039082P03LogH3)) = q11EdgeS005G039082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G039082P03LogY ^ 2) 2 3 q11EdgeS005G039082P03LogH3 q11EdgeS005G039082P03LogH2 q11EdgeS005G039082P03LogH3_exact hBridge32
theorem q11EdgeS005G039082P03LogH1_exact : hsum (q11EdgeS005G039082P03LogY ^ 2) 1 5 = q11EdgeS005G039082P03LogH1 := by
  have hBridge1 : q11EdgeS005G039082P03LogY = N3.frac (111191277363) (1210702905139) := by simp only [q11EdgeS005G039082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1210702905139 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1210702905139 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1465801524512014432609321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (111191277363 : Int) * (111191277363 : Int) * (1465801524512014432609321 : Int) = (12363500161615596233769 : Int) * 1210702905139 * 1210702905139 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082P03LogY * q11EdgeS005G039082P03LogY) = N3.frac (12363500161615596233769) (1465801524512014432609321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P03LogY ^ 2) = (q11EdgeS005G039082P03LogY * q11EdgeS005G039082P03LogY) := pow_two q11EdgeS005G039082P03LogY
  have hBridge8 : (q11EdgeS005G039082P03LogY ^ 2) = N3.frac (12363500161615596233769) (1465801524512014432609321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082P03LogH1 = N3.frac (255193115385804290690206591015534838077925598811215072940800510157078892194921844686038981849761527) (761701165993334114439666332848357313022410067927491013942923689633062033887294659592411458141207365) := by simp only [q11EdgeS005G039082P03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G039082P03LogH2 = N3.frac (34853310267078370967801439576104120872536653823469484400572976964857684896) (173216076268560063117905762230752383620093369291019503613247294475539073855) := by simp only [q11EdgeS005G039082P03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1465801524512014432609321 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (173216076268560063117905762230752383620093369291019503613247294475539073855 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (253900388664444704813222110949452437674136689309163671314307896544354011295764886530803819380402455 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (12363500161615596233769 : Int) * (34853310267078370967801439576104120872536653823469484400572976964857684896 : Int) * (253900388664444704813222110949452437674136689309163671314307896544354011295764886530803819380402455 : Int) = (430908907119861958994826688694133467929636500683800542164204537574960299718986051745054156453024 : Int) * 1465801524512014432609321 * 173216076268560063117905762230752383620093369291019503613247294475539073855 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G039082P03LogY ^ 2) * q11EdgeS005G039082P03LogH2) = N3.frac (430908907119861958994826688694133467929636500683800542164204537574960299718986051745054156453024) (253900388664444704813222110949452437674136689309163671314307896544354011295764886530803819380402455) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (253900388664444704813222110949452437674136689309163671314307896544354011295764886530803819380402455 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (761701165993334114439666332848357313022410067927491013942923689633062033887294659592411458141207365 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 253900388664444704813222110949452437674136689309163671314307896544354011295764886530803819380402455 + (430908907119861958994826688694133467929636500683800542164204537574960299718986051745054156453024 : Int) * 3) * (761701165993334114439666332848357313022410067927491013942923689633062033887294659592411458141207365 : Int) = (255193115385804290690206591015534838077925598811215072940800510157078892194921844686038981849761527 : Int) * 3 * 253900388664444704813222110949452437674136689309163671314307896544354011295764886530803819380402455 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G039082P03LogY ^ 2) * q11EdgeS005G039082P03LogH2)) = N3.frac (255193115385804290690206591015534838077925598811215072940800510157078892194921844686038981849761527) (761701165993334114439666332848357313022410067927491013942923689633062033887294659592411458141207365) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (761701165993334114439666332848357313022410067927491013942923689633062033887294659592411458141207365 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (761701165993334114439666332848357313022410067927491013942923689633062033887294659592411458141207365 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (255193115385804290690206591015534838077925598811215072940800510157078892194921844686038981849761527 : Int) * 761701165993334114439666332848357313022410067927491013942923689633062033887294659592411458141207365 = (255193115385804290690206591015534838077925598811215072940800510157078892194921844686038981849761527 : Int) * 761701165993334114439666332848357313022410067927491013942923689633062033887294659592411458141207365 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G039082P03LogY ^ 2) * q11EdgeS005G039082P03LogH2)) = q11EdgeS005G039082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G039082P03LogY ^ 2) 1 4 q11EdgeS005G039082P03LogH2 q11EdgeS005G039082P03LogH1 q11EdgeS005G039082P03LogH2_exact hBridge32
theorem q11EdgeS005G039082P03LogH0_exact : hsum (q11EdgeS005G039082P03LogY ^ 2) 0 6 = q11EdgeS005G039082P03LogH0 := by
  have hBridge1 : q11EdgeS005G039082P03LogY = N3.frac (111191277363) (1210702905139) := by simp only [q11EdgeS005G039082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1210702905139 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1210702905139 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1465801524512014432609321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (111191277363 : Int) * (111191277363 : Int) * (1465801524512014432609321 : Int) = (12363500161615596233769 : Int) * 1210702905139 * 1210702905139 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082P03LogY * q11EdgeS005G039082P03LogY) = N3.frac (12363500161615596233769) (1465801524512014432609321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P03LogY ^ 2) = (q11EdgeS005G039082P03LogY * q11EdgeS005G039082P03LogY) := pow_two q11EdgeS005G039082P03LogY
  have hBridge8 : (q11EdgeS005G039082P03LogY ^ 2) = N3.frac (12363500161615596233769) (1465801524512014432609321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082P03LogH0 = N3.frac (373219270152974562652188884751262046574399836969836577158473346293973054656053058975626971160164656875117201754254095751476) (372167576778536036370262838431962167317386755026256423420982148989527411844022969153364284292175378781664688956916764283055) := by simp only [q11EdgeS005G039082P03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G039082P03LogH1 = N3.frac (255193115385804290690206591015534838077925598811215072940800510157078892194921844686038981849761527) (761701165993334114439666332848357313022410067927491013942923689633062033887294659592411458141207365) := by simp only [q11EdgeS005G039082P03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1465801524512014432609321 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (761701165993334114439666332848357313022410067927491013942923689633062033887294659592411458141207365 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (372167576778536036370262838431962167317386755026256423420982148989527411844022969153364284292175378781664688956916764283055 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (12363500161615596233769 : Int) * (255193115385804290690206591015534838077925598811215072940800510157078892194921844686038981849761527 : Int) * (372167576778536036370262838431962167317386755026256423420982148989527411844022969153364284292175378781664688956916764283055 : Int) = (1051693374438526281926046319299879257013081943580153737491197304445642812030089822262686867989278093452512797337331468421 : Int) * 1465801524512014432609321 * 761701165993334114439666332848357313022410067927491013942923689633062033887294659592411458141207365 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G039082P03LogY ^ 2) * q11EdgeS005G039082P03LogH1) = N3.frac (1051693374438526281926046319299879257013081943580153737491197304445642812030089822262686867989278093452512797337331468421) (372167576778536036370262838431962167317386755026256423420982148989527411844022969153364284292175378781664688956916764283055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (372167576778536036370262838431962167317386755026256423420982148989527411844022969153364284292175378781664688956916764283055 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (372167576778536036370262838431962167317386755026256423420982148989527411844022969153364284292175378781664688956916764283055 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 372167576778536036370262838431962167317386755026256423420982148989527411844022969153364284292175378781664688956916764283055 + (1051693374438526281926046319299879257013081943580153737491197304445642812030089822262686867989278093452512797337331468421 : Int) * 1) * (372167576778536036370262838431962167317386755026256423420982148989527411844022969153364284292175378781664688956916764283055 : Int) = (373219270152974562652188884751262046574399836969836577158473346293973054656053058975626971160164656875117201754254095751476 : Int) * 1 * 372167576778536036370262838431962167317386755026256423420982148989527411844022969153364284292175378781664688956916764283055 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G039082P03LogY ^ 2) * q11EdgeS005G039082P03LogH1)) = N3.frac (373219270152974562652188884751262046574399836969836577158473346293973054656053058975626971160164656875117201754254095751476) (372167576778536036370262838431962167317386755026256423420982148989527411844022969153364284292175378781664688956916764283055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (372167576778536036370262838431962167317386755026256423420982148989527411844022969153364284292175378781664688956916764283055 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (372167576778536036370262838431962167317386755026256423420982148989527411844022969153364284292175378781664688956916764283055 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (373219270152974562652188884751262046574399836969836577158473346293973054656053058975626971160164656875117201754254095751476 : Int) * 372167576778536036370262838431962167317386755026256423420982148989527411844022969153364284292175378781664688956916764283055 = (373219270152974562652188884751262046574399836969836577158473346293973054656053058975626971160164656875117201754254095751476 : Int) * 372167576778536036370262838431962167317386755026256423420982148989527411844022969153364284292175378781664688956916764283055 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G039082P03LogY ^ 2) * q11EdgeS005G039082P03LogH1)) = q11EdgeS005G039082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G039082P03LogY ^ 2) 0 5 q11EdgeS005G039082P03LogH1 q11EdgeS005G039082P03LogH0 q11EdgeS005G039082P03LogH1_exact hBridge32
theorem q11EdgeS005G039082P03LogP0_exact : (q11EdgeS005G039082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G039082P03LogP0 := by
  have hBridge1 : q11EdgeS005G039082P03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G039082P03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G039082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G039082P03LogP1_exact : (q11EdgeS005G039082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G039082P03LogP1 := by
  have hBridge1 : q11EdgeS005G039082P03LogP1 = N3.frac (12363500161615596233769) (1465801524512014432609321) := by simp only [q11EdgeS005G039082P03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082P03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G039082P03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082P03LogY = N3.frac (111191277363) (1210702905139) := by simp only [q11EdgeS005G039082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1210702905139 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1210702905139 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1465801524512014432609321 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (111191277363 : Int) * (111191277363 : Int) * (1465801524512014432609321 : Int) = (12363500161615596233769 : Int) * 1210702905139 * 1210702905139 := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082P03LogY * q11EdgeS005G039082P03LogY) = N3.frac (12363500161615596233769) (1465801524512014432609321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P03LogY ^ 2) = (q11EdgeS005G039082P03LogY * q11EdgeS005G039082P03LogY) := pow_two q11EdgeS005G039082P03LogY
  have hBridge10 : (q11EdgeS005G039082P03LogY ^ 2) = N3.frac (12363500161615596233769) (1465801524512014432609321) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1465801524512014432609321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1465801524512014432609321 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (12363500161615596233769 : Int) * (1465801524512014432609321 : Int) = (12363500161615596233769 : Int) * 1 * 1465801524512014432609321 := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082P03LogP0 * (q11EdgeS005G039082P03LogY ^ 2)) = N3.frac (12363500161615596233769) (1465801524512014432609321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1465801524512014432609321 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1465801524512014432609321 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (12363500161615596233769 : Int) * 1465801524512014432609321 = (12363500161615596233769 : Int) * 1465801524512014432609321 := by decide +kernel
  have hBridge19 : (q11EdgeS005G039082P03LogP0 * (q11EdgeS005G039082P03LogY ^ 2)) = q11EdgeS005G039082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P03LogY ^ 2) 0 q11EdgeS005G039082P03LogP0 q11EdgeS005G039082P03LogP1 q11EdgeS005G039082P03LogP0_exact hBridge19
theorem q11EdgeS005G039082P03LogP2_exact : (q11EdgeS005G039082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G039082P03LogP2 := by
  have hBridge1 : q11EdgeS005G039082P03LogP2 = N3.frac (152856136246268874192007008996648577295945361) (2148574109261745647519634816010652915812616081041) := by simp only [q11EdgeS005G039082P03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082P03LogP1 = N3.frac (12363500161615596233769) (1465801524512014432609321) := by simp only [q11EdgeS005G039082P03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082P03LogY = N3.frac (111191277363) (1210702905139) := by simp only [q11EdgeS005G039082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1210702905139 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1210702905139 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1465801524512014432609321 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (111191277363 : Int) * (111191277363 : Int) * (1465801524512014432609321 : Int) = (12363500161615596233769 : Int) * 1210702905139 * 1210702905139 := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082P03LogY * q11EdgeS005G039082P03LogY) = N3.frac (12363500161615596233769) (1465801524512014432609321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P03LogY ^ 2) = (q11EdgeS005G039082P03LogY * q11EdgeS005G039082P03LogY) := pow_two q11EdgeS005G039082P03LogY
  have hBridge10 : (q11EdgeS005G039082P03LogY ^ 2) = N3.frac (12363500161615596233769) (1465801524512014432609321) := hBridge9.trans hBridge8
  have hInt11 : (1465801524512014432609321 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1465801524512014432609321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2148574109261745647519634816010652915812616081041 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (12363500161615596233769 : Int) * (12363500161615596233769 : Int) * (2148574109261745647519634816010652915812616081041 : Int) = (152856136246268874192007008996648577295945361 : Int) * 1465801524512014432609321 * 1465801524512014432609321 := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082P03LogP1 * (q11EdgeS005G039082P03LogY ^ 2)) = N3.frac (152856136246268874192007008996648577295945361) (2148574109261745647519634816010652915812616081041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2148574109261745647519634816010652915812616081041 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2148574109261745647519634816010652915812616081041 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (152856136246268874192007008996648577295945361 : Int) * 2148574109261745647519634816010652915812616081041 = (152856136246268874192007008996648577295945361 : Int) * 2148574109261745647519634816010652915812616081041 := by decide +kernel
  have hBridge19 : (q11EdgeS005G039082P03LogP1 * (q11EdgeS005G039082P03LogY ^ 2)) = q11EdgeS005G039082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P03LogY ^ 2) 1 q11EdgeS005G039082P03LogP1 q11EdgeS005G039082P03LogP2 q11EdgeS005G039082P03LogP1_exact hBridge19
theorem q11EdgeS005G039082P03LogP3_exact : (q11EdgeS005G039082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G039082P03LogP3 := by
  have hBridge1 : q11EdgeS005G039082P03LogP3 = N3.frac (1889836865184680823503851648674324331560428779097319167346007095609) (3149383204882910238507377495104588793092606714382172792968132626827983161) := by simp only [q11EdgeS005G039082P03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082P03LogP2 = N3.frac (152856136246268874192007008996648577295945361) (2148574109261745647519634816010652915812616081041) := by simp only [q11EdgeS005G039082P03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082P03LogY = N3.frac (111191277363) (1210702905139) := by simp only [q11EdgeS005G039082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1210702905139 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1210702905139 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1465801524512014432609321 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (111191277363 : Int) * (111191277363 : Int) * (1465801524512014432609321 : Int) = (12363500161615596233769 : Int) * 1210702905139 * 1210702905139 := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082P03LogY * q11EdgeS005G039082P03LogY) = N3.frac (12363500161615596233769) (1465801524512014432609321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P03LogY ^ 2) = (q11EdgeS005G039082P03LogY * q11EdgeS005G039082P03LogY) := pow_two q11EdgeS005G039082P03LogY
  have hBridge10 : (q11EdgeS005G039082P03LogY ^ 2) = N3.frac (12363500161615596233769) (1465801524512014432609321) := hBridge9.trans hBridge8
  have hInt11 : (2148574109261745647519634816010652915812616081041 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1465801524512014432609321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3149383204882910238507377495104588793092606714382172792968132626827983161 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (152856136246268874192007008996648577295945361 : Int) * (12363500161615596233769 : Int) * (3149383204882910238507377495104588793092606714382172792968132626827983161 : Int) = (1889836865184680823503851648674324331560428779097319167346007095609 : Int) * 2148574109261745647519634816010652915812616081041 * 1465801524512014432609321 := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082P03LogP2 * (q11EdgeS005G039082P03LogY ^ 2)) = N3.frac (1889836865184680823503851648674324331560428779097319167346007095609) (3149383204882910238507377495104588793092606714382172792968132626827983161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3149383204882910238507377495104588793092606714382172792968132626827983161 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3149383204882910238507377495104588793092606714382172792968132626827983161 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1889836865184680823503851648674324331560428779097319167346007095609 : Int) * 3149383204882910238507377495104588793092606714382172792968132626827983161 = (1889836865184680823503851648674324331560428779097319167346007095609 : Int) * 3149383204882910238507377495104588793092606714382172792968132626827983161 := by decide +kernel
  have hBridge19 : (q11EdgeS005G039082P03LogP2 * (q11EdgeS005G039082P03LogY ^ 2)) = q11EdgeS005G039082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P03LogY ^ 2) 2 q11EdgeS005G039082P03LogP2 q11EdgeS005G039082P03LogP3 q11EdgeS005G039082P03LogP2_exact hBridge19
theorem q11EdgeS005G039082P03LogP4_exact : (q11EdgeS005G039082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G039082P03LogP4 := by
  have hBridge1 : q11EdgeS005G039082P03LogP4 = N3.frac (23364998388137913112768985356088452799002794011758137339397813220211750908386250697420321) (4616370702989903723876765653626407957711576169257521296623779937170072932650270664196433079643681) := by simp only [q11EdgeS005G039082P03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082P03LogP3 = N3.frac (1889836865184680823503851648674324331560428779097319167346007095609) (3149383204882910238507377495104588793092606714382172792968132626827983161) := by simp only [q11EdgeS005G039082P03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082P03LogY = N3.frac (111191277363) (1210702905139) := by simp only [q11EdgeS005G039082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1210702905139 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1210702905139 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1465801524512014432609321 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (111191277363 : Int) * (111191277363 : Int) * (1465801524512014432609321 : Int) = (12363500161615596233769 : Int) * 1210702905139 * 1210702905139 := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082P03LogY * q11EdgeS005G039082P03LogY) = N3.frac (12363500161615596233769) (1465801524512014432609321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P03LogY ^ 2) = (q11EdgeS005G039082P03LogY * q11EdgeS005G039082P03LogY) := pow_two q11EdgeS005G039082P03LogY
  have hBridge10 : (q11EdgeS005G039082P03LogY ^ 2) = N3.frac (12363500161615596233769) (1465801524512014432609321) := hBridge9.trans hBridge8
  have hInt11 : (3149383204882910238507377495104588793092606714382172792968132626827983161 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1465801524512014432609321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4616370702989903723876765653626407957711576169257521296623779937170072932650270664196433079643681 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1889836865184680823503851648674324331560428779097319167346007095609 : Int) * (12363500161615596233769 : Int) * (4616370702989903723876765653626407957711576169257521296623779937170072932650270664196433079643681 : Int) = (23364998388137913112768985356088452799002794011758137339397813220211750908386250697420321 : Int) * 3149383204882910238507377495104588793092606714382172792968132626827983161 * 1465801524512014432609321 := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082P03LogP3 * (q11EdgeS005G039082P03LogY ^ 2)) = N3.frac (23364998388137913112768985356088452799002794011758137339397813220211750908386250697420321) (4616370702989903723876765653626407957711576169257521296623779937170072932650270664196433079643681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4616370702989903723876765653626407957711576169257521296623779937170072932650270664196433079643681 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4616370702989903723876765653626407957711576169257521296623779937170072932650270664196433079643681 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (23364998388137913112768985356088452799002794011758137339397813220211750908386250697420321 : Int) * 4616370702989903723876765653626407957711576169257521296623779937170072932650270664196433079643681 = (23364998388137913112768985356088452799002794011758137339397813220211750908386250697420321 : Int) * 4616370702989903723876765653626407957711576169257521296623779937170072932650270664196433079643681 := by decide +kernel
  have hBridge19 : (q11EdgeS005G039082P03LogP3 * (q11EdgeS005G039082P03LogY ^ 2)) = q11EdgeS005G039082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P03LogY ^ 2) 3 q11EdgeS005G039082P03LogP3 q11EdgeS005G039082P03LogP4 q11EdgeS005G039082P03LogP3_exact hBridge19
theorem q11EdgeS005G039082P03LogP5_exact : (q11EdgeS005G039082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G039082P03LogP5 := by
  have hBridge1 : q11EdgeS005G039082P03LogP5 = N3.frac (288873161347891234269679816562986175278871509300518013241251391039407854730722178435622241455046280211567019849) (6766683214155200661277506153308403042134304636841025880381493617991407488073144893697532441675915977848448890125759350601) := by simp only [q11EdgeS005G039082P03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082P03LogP4 = N3.frac (23364998388137913112768985356088452799002794011758137339397813220211750908386250697420321) (4616370702989903723876765653626407957711576169257521296623779937170072932650270664196433079643681) := by simp only [q11EdgeS005G039082P03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082P03LogY = N3.frac (111191277363) (1210702905139) := by simp only [q11EdgeS005G039082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1210702905139 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1210702905139 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1465801524512014432609321 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (111191277363 : Int) * (111191277363 : Int) * (1465801524512014432609321 : Int) = (12363500161615596233769 : Int) * 1210702905139 * 1210702905139 := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082P03LogY * q11EdgeS005G039082P03LogY) = N3.frac (12363500161615596233769) (1465801524512014432609321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P03LogY ^ 2) = (q11EdgeS005G039082P03LogY * q11EdgeS005G039082P03LogY) := pow_two q11EdgeS005G039082P03LogY
  have hBridge10 : (q11EdgeS005G039082P03LogY ^ 2) = N3.frac (12363500161615596233769) (1465801524512014432609321) := hBridge9.trans hBridge8
  have hInt11 : (4616370702989903723876765653626407957711576169257521296623779937170072932650270664196433079643681 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1465801524512014432609321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6766683214155200661277506153308403042134304636841025880381493617991407488073144893697532441675915977848448890125759350601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (23364998388137913112768985356088452799002794011758137339397813220211750908386250697420321 : Int) * (12363500161615596233769 : Int) * (6766683214155200661277506153308403042134304636841025880381493617991407488073144893697532441675915977848448890125759350601 : Int) = (288873161347891234269679816562986175278871509300518013241251391039407854730722178435622241455046280211567019849 : Int) * 4616370702989903723876765653626407957711576169257521296623779937170072932650270664196433079643681 * 1465801524512014432609321 := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082P03LogP4 * (q11EdgeS005G039082P03LogY ^ 2)) = N3.frac (288873161347891234269679816562986175278871509300518013241251391039407854730722178435622241455046280211567019849) (6766683214155200661277506153308403042134304636841025880381493617991407488073144893697532441675915977848448890125759350601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6766683214155200661277506153308403042134304636841025880381493617991407488073144893697532441675915977848448890125759350601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6766683214155200661277506153308403042134304636841025880381493617991407488073144893697532441675915977848448890125759350601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (288873161347891234269679816562986175278871509300518013241251391039407854730722178435622241455046280211567019849 : Int) * 6766683214155200661277506153308403042134304636841025880381493617991407488073144893697532441675915977848448890125759350601 = (288873161347891234269679816562986175278871509300518013241251391039407854730722178435622241455046280211567019849 : Int) * 6766683214155200661277506153308403042134304636841025880381493617991407488073144893697532441675915977848448890125759350601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G039082P03LogP4 * (q11EdgeS005G039082P03LogY ^ 2)) = q11EdgeS005G039082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P03LogY ^ 2) 4 q11EdgeS005G039082P03LogP4 q11EdgeS005G039082P03LogP5 q11EdgeS005G039082P03LogP4_exact hBridge19
theorem q11EdgeS005G039082P03LogP6_exact : (q11EdgeS005G039082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G039082P03LogP6 := by
  have hBridge1 : q11EdgeS005G039082P03LogP6 = N3.frac (3571483377011061482066381636881593805046791200804954848497487249509249798020340014367234753067093799725896396583235385617775667080881) (9918614571198550968369067915601122550759678180647339787570075822713520043510055167349121507288457927125148036554655547865561924570977686899551921) := by simp only [q11EdgeS005G039082P03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082P03LogP5 = N3.frac (288873161347891234269679816562986175278871509300518013241251391039407854730722178435622241455046280211567019849) (6766683214155200661277506153308403042134304636841025880381493617991407488073144893697532441675915977848448890125759350601) := by simp only [q11EdgeS005G039082P03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082P03LogY = N3.frac (111191277363) (1210702905139) := by simp only [q11EdgeS005G039082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1210702905139 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1210702905139 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1465801524512014432609321 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (111191277363 : Int) * (111191277363 : Int) * (1465801524512014432609321 : Int) = (12363500161615596233769 : Int) * 1210702905139 * 1210702905139 := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082P03LogY * q11EdgeS005G039082P03LogY) = N3.frac (12363500161615596233769) (1465801524512014432609321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P03LogY ^ 2) = (q11EdgeS005G039082P03LogY * q11EdgeS005G039082P03LogY) := pow_two q11EdgeS005G039082P03LogY
  have hBridge10 : (q11EdgeS005G039082P03LogY ^ 2) = N3.frac (12363500161615596233769) (1465801524512014432609321) := hBridge9.trans hBridge8
  have hInt11 : (6766683214155200661277506153308403042134304636841025880381493617991407488073144893697532441675915977848448890125759350601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1465801524512014432609321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (9918614571198550968369067915601122550759678180647339787570075822713520043510055167349121507288457927125148036554655547865561924570977686899551921 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (288873161347891234269679816562986175278871509300518013241251391039407854730722178435622241455046280211567019849 : Int) * (12363500161615596233769 : Int) * (9918614571198550968369067915601122550759678180647339787570075822713520043510055167349121507288457927125148036554655547865561924570977686899551921 : Int) = (3571483377011061482066381636881593805046791200804954848497487249509249798020340014367234753067093799725896396583235385617775667080881 : Int) * 6766683214155200661277506153308403042134304636841025880381493617991407488073144893697532441675915977848448890125759350601 * 1465801524512014432609321 := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082P03LogP5 * (q11EdgeS005G039082P03LogY ^ 2)) = N3.frac (3571483377011061482066381636881593805046791200804954848497487249509249798020340014367234753067093799725896396583235385617775667080881) (9918614571198550968369067915601122550759678180647339787570075822713520043510055167349121507288457927125148036554655547865561924570977686899551921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9918614571198550968369067915601122550759678180647339787570075822713520043510055167349121507288457927125148036554655547865561924570977686899551921 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (9918614571198550968369067915601122550759678180647339787570075822713520043510055167349121507288457927125148036554655547865561924570977686899551921 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3571483377011061482066381636881593805046791200804954848497487249509249798020340014367234753067093799725896396583235385617775667080881 : Int) * 9918614571198550968369067915601122550759678180647339787570075822713520043510055167349121507288457927125148036554655547865561924570977686899551921 = (3571483377011061482066381636881593805046791200804954848497487249509249798020340014367234753067093799725896396583235385617775667080881 : Int) * 9918614571198550968369067915601122550759678180647339787570075822713520043510055167349121507288457927125148036554655547865561924570977686899551921 := by decide +kernel
  have hBridge19 : (q11EdgeS005G039082P03LogP5 * (q11EdgeS005G039082P03LogY ^ 2)) = q11EdgeS005G039082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P03LogY ^ 2) 5 q11EdgeS005G039082P03LogP5 q11EdgeS005G039082P03LogP6 q11EdgeS005G039082P03LogP5_exact hBridge19
def q11EdgeS005G039082P03LogPositive : QI := ⟨((-559593795659 : Rat) / 1099511627776), ((-559593795657 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G039082P03LogPositive_exact : logPos q11EdgeS005G039082P03LogArgument q11EdgeS005G039082P03LogK = q11EdgeS005G039082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G039082P03LogArgument q11EdgeS005G039082P03LogK q11EdgeS005G039082P03LogDown q11EdgeS005G039082P03LogUp q11EdgeS005G039082P03LogY q11EdgeS005G039082P03LogH0 q11EdgeS005G039082P03LogP6 q11EdgeS005G039082P03LogPositive
    q11EdgeS005G039082P03LogDown_exact q11EdgeS005G039082P03LogUp_exact q11EdgeS005G039082P03LogY_exact q11EdgeS005G039082P03LogH0_exact q11EdgeS005G039082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082P03LogDown = N3.frac (660947091251) (549755813888) := by simp only [q11EdgeS005G039082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G039082P03LogUp = N3.frac (1321894182503) (1099511627776) := by simp only [q11EdgeS005G039082P03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G039082P03LogY = N3.frac (111191277363) (1210702905139) := by simp only [q11EdgeS005G039082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G039082P03LogH0 = N3.frac (373219270152974562652188884751262046574399836969836577158473346293973054656053058975626971160164656875117201754254095751476) (372167576778536036370262838431962167317386755026256423420982148989527411844022969153364284292175378781664688956916764283055) := by simp only [q11EdgeS005G039082P03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G039082P03LogP6 = N3.frac (3571483377011061482066381636881593805046791200804954848497487249509249798020340014367234753067093799725896396583235385617775667080881) (9918614571198550968369067915601122550759678180647339787570075822713520043510055167349121507288457927125148036554655547865561924570977686899551921) := by simp only [q11EdgeS005G039082P03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (660947091251 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G039082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (1210702905139 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 1210702905139 ≤ (111191277363 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G039082P03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1210702905139 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (372167576778536036370262838431962167317386755026256423420982148989527411844022969153364284292175378781664688956916764283055 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (450584366404315414052879383158588775363298942575928762059342768590280170806234325887022722228100235377049177306711938125706361010119645 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (111191277363 : Int) * (373219270152974562652188884751262046574399836969836577158473346293973054656053058975626971160164656875117201754254095751476 : Int) * (450584366404315414052879383158588775363298942575928762059342768590280170806234325887022722228100235377049177306711938125706361010119645 : Int) = (41498727384795822035343155183443219484949116287775080315610360253415906055509554247403535207093470259350881633389697325881127832637788 : Int) * 1210702905139 * 372167576778536036370262838431962167317386755026256423420982148989527411844022969153364284292175378781664688956916764283055 := by decide +kernel
  have hBridge21 : (q11EdgeS005G039082P03LogY * q11EdgeS005G039082P03LogH0) = N3.frac (41498727384795822035343155183443219484949116287775080315610360253415906055509554247403535207093470259350881633389697325881127832637788) (450584366404315414052879383158588775363298942575928762059342768590280170806234325887022722228100235377049177306711938125706361010119645) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (450584366404315414052879383158588775363298942575928762059342768590280170806234325887022722228100235377049177306711938125706361010119645 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (450584366404315414052879383158588775363298942575928762059342768590280170806234325887022722228100235377049177306711938125706361010119645 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (41498727384795822035343155183443219484949116287775080315610360253415906055509554247403535207093470259350881633389697325881127832637788 : Int) * (450584366404315414052879383158588775363298942575928762059342768590280170806234325887022722228100235377049177306711938125706361010119645 : Int) = (82997454769591644070686310366886438969898232575550160631220720506831812111019108494807070414186940518701763266779394651762255665275576 : Int) * 1 * 450584366404315414052879383158588775363298942575928762059342768590280170806234325887022722228100235377049177306711938125706361010119645 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G039082P03LogY * q11EdgeS005G039082P03LogH0)) = N3.frac (82997454769591644070686310366886438969898232575550160631220720506831812111019108494807070414186940518701763266779394651762255665275576) (450584366404315414052879383158588775363298942575928762059342768590280170806234325887022722228100235377049177306711938125706361010119645) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1210702905139 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (9918614571198550968369067915601122550759678180647339787570075822713520043510055167349121507288457927125148036554655547865561924570977686899551921 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (12008495476304102414591592222163874333734308364730444328443153920101764238810529473867740226333642574853790678282163240156299492688786671734833852432068222019 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (111191277363 : Int) * (3571483377011061482066381636881593805046791200804954848497487249509249798020340014367234753067093799725896396583235385617775667080881 : Int) * (12008495476304102414591592222163874333734308364730444328443153920101764238810529473867740226333642574853790678282163240156299492688786671734833852432068222019 : Int) = (397117798770580835171488890964311247166460309601851563423975748568738979925731354853074604367616041633659719606288771278142355301502587825396803 : Int) * 1210702905139 * 9918614571198550968369067915601122550759678180647339787570075822713520043510055167349121507288457927125148036554655547865561924570977686899551921 := by decide +kernel
  have hBridge31 : (q11EdgeS005G039082P03LogY * q11EdgeS005G039082P03LogP6) = N3.frac (397117798770580835171488890964311247166460309601851563423975748568738979925731354853074604367616041633659719606288771278142355301502587825396803) (12008495476304102414591592222163874333734308364730444328443153920101764238810529473867740226333642574853790678282163240156299492688786671734833852432068222019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1210702905139 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1210702905139 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1465801524512014432609321 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (111191277363 : Int) * (111191277363 : Int) * (1465801524512014432609321 : Int) = (12363500161615596233769 : Int) * 1210702905139 * 1210702905139 := by decide +kernel
  have hBridge36 : (q11EdgeS005G039082P03LogY * q11EdgeS005G039082P03LogY) = N3.frac (12363500161615596233769) (1465801524512014432609321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G039082P03LogY ^ 2) = (q11EdgeS005G039082P03LogY * q11EdgeS005G039082P03LogY) := pow_two q11EdgeS005G039082P03LogY
  have hBridge38 : (q11EdgeS005G039082P03LogY ^ 2) = N3.frac (12363500161615596233769) (1465801524512014432609321) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1465801524512014432609321 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1465801524512014432609321 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 1465801524512014432609321 - (12363500161615596233769 : Int) * 1) * (1465801524512014432609321 : Int) = (1453438024350398836375552 : Int) * 1 * 1465801524512014432609321 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G039082P03LogY ^ 2)) = N3.frac (1453438024350398836375552) (1465801524512014432609321) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (12008495476304102414591592222163874333734308364730444328443153920101764238810529473867740226333642574853790678282163240156299492688786671734833852432068222019 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1465801524512014432609321 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (11907208205633898511833569610931247072330319374777947786475840884460653537290136976221980739618022296548255592020810795017963048967650058092881147614648598528 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1453438024350398836375552 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (397117798770580835171488890964311247166460309601851563423975748568738979925731354853074604367616041633659719606288771278142355301502587825396803 : Int) * 1465801524512014432609321 * (11907208205633898511833569610931247072330319374777947786475840884460653537290136976221980739618022296548255592020810795017963048967650058092881147614648598528 : Int) = (397117798770580835171488890964311247166460309601851563423975748568738979925731354853074604367616041633659719606288771278142355301502587825396803 : Int) * 12008495476304102414591592222163874333734308364730444328443153920101764238810529473867740226333642574853790678282163240156299492688786671734833852432068222019 * (1453438024350398836375552 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G039082P03LogY * q11EdgeS005G039082P03LogP6) / ((1 : Rat) - (q11EdgeS005G039082P03LogY ^ 2))) = N3.frac (397117798770580835171488890964311247166460309601851563423975748568738979925731354853074604367616041633659719606288771278142355301502587825396803) (11907208205633898511833569610931247072330319374777947786475840884460653537290136976221980739618022296548255592020810795017963048967650058092881147614648598528) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (11907208205633898511833569610931247072330319374777947786475840884460653537290136976221980739618022296548255592020810795017963048967650058092881147614648598528 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (5953604102816949255916784805465623536165159687388973893237920442230326768645068488110990369809011148274127796010405397508981524483825029046440573807324299264 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (397117798770580835171488890964311247166460309601851563423975748568738979925731354853074604367616041633659719606288771278142355301502587825396803 : Int) * (5953604102816949255916784805465623536165159687388973893237920442230326768645068488110990369809011148274127796010405397508981524483825029046440573807324299264 : Int) = (397117798770580835171488890964311247166460309601851563423975748568738979925731354853074604367616041633659719606288771278142355301502587825396803 : Int) * 1 * 11907208205633898511833569610931247072330319374777947786475840884460653537290136976221980739618022296548255592020810795017963048967650058092881147614648598528 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G039082P03LogY * q11EdgeS005G039082P03LogP6) / ((1 : Rat) - (q11EdgeS005G039082P03LogY ^ 2)))) = N3.frac (397117798770580835171488890964311247166460309601851563423975748568738979925731354853074604367616041633659719606288771278142355301502587825396803) (5953604102816949255916784805465623536165159687388973893237920442230326768645068488110990369809011148274127796010405397508981524483825029046440573807324299264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-1 : Int)
  have hBridge60 : (q11EdgeS005G039082P03LogK : Rat) = (-1 : Rat) := by simp only [q11EdgeS005G039082P03LogK, Int.cast_ofNat, Int.cast_neg, Int.cast_one]
  have hBridge61 : (q11EdgeS005G039082P03LogK : Rat) = N3.frac (-1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (-1 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (q11EdgeS005G039082P03LogK : Rat) < (0 : Rat) := by simpa only [hBridge61, hBridge1] using N3.lt hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1321894182503 : Int) * 549755813888 - (660947091251 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge70 : (q11EdgeS005G039082P03LogUp - q11EdgeS005G039082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1321894182502 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (660947091251 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 549755813888 * (1321894182502 : Int) = (1 : Int) * 1099511627776 * (660947091251 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G039082P03LogUp - q11EdgeS005G039082P03LogDown) / q11EdgeS005G039082P03LogDown) = N3.frac (1) (1321894182502) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (450584366404315414052879383158588775363298942575928762059342768590280170806234325887022722228100235377049177306711938125706361010119645 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (5953604102816949255916784805465623536165159687388973893237920442230326768645068488110990369809011148274127796010405397508981524483825029046440573807324299264 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (327448225654932209075423164300609294489083782806393564128085624322667972275478766846104470339495613155077028780572296862993983846610376597554231559402836459520 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((82997454769591644070686310366886438969898232575550160631220720506831812111019108494807070414186940518701763266779394651762255665275576 : Int) * 5953604102816949255916784805465623536165159687388973893237920442230326768645068488110990369809011148274127796010405397508981524483825029046440573807324299264 - (397117798770580835171488890964311247166460309601851563423975748568738979925731354853074604367616041633659719606288771278142355301502587825396803 : Int) * 450584366404315414052879383158588775363298942575928762059342768590280170806234325887022722228100235377049177306711938125706361010119645) * (327448225654932209075423164300609294489083782806393564128085624322667972275478766846104470339495613155077028780572296862993983846610376597554231559402836459520 : Int) = (60315828343191591530271141891476871549262767394327030603810556217167524906343860714197835663623223969384957417773496801461675590103998945962122402287157734811 : Int) * 450584366404315414052879383158588775363298942575928762059342768590280170806234325887022722228100235377049177306711938125706361010119645 * 5953604102816949255916784805465623536165159687388973893237920442230326768645068488110990369809011148274127796010405397508981524483825029046440573807324299264 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G039082P03LogY * q11EdgeS005G039082P03LogH0)) - ((2 : Rat) * ((q11EdgeS005G039082P03LogY * q11EdgeS005G039082P03LogP6) / ((1 : Rat) - (q11EdgeS005G039082P03LogY ^ 2))))) = N3.frac (60315828343191591530271141891476871549262767394327030603810556217167524906343860714197835663623223969384957417773496801461675590103998945962122402287157734811) (327448225654932209075423164300609294489083782806393564128085624322667972275478766846104470339495613155077028780572296862993983846610376597554231559402836459520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (-1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G039082P03LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (327448225654932209075423164300609294489083782806393564128085624322667972275478766846104470339495613155077028780572296862993983846610376597554231559402836459520 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (31227896275990696818868938856182984780224207192077022946175157959238812663600804028139540704679070773608878019387464224147222885762250575786040454807552000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((60315828343191591530271141891476871549262767394327030603810556217167524906343860714197835663623223969384957417773496801461675590103998945962122402287157734811 : Int) * 500000000000000000000 + (-346573590279972654709 : Int) * 327448225654932209075423164300609294489083782806393564128085624322667972275478766846104470339495613155077028780572296862993983846610376597554231559402836459520) * (31227896275990696818868938856182984780224207192077022946175157959238812663600804028139540704679070773608878019387464224147222885762250575786040454807552000000000000000000000 : Int) = (-15893362622154371291566365552780077423212482491519341976983366559506790203864713104451043660480771116602846372454859509793004671498074835799534728487675771109725385878827861 : Int) * 327448225654932209075423164300609294489083782806393564128085624322667972275478766846104470339495613155077028780572296862993983846610376597554231559402836459520 * 500000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G039082P03LogY * q11EdgeS005G039082P03LogH0)) - ((2 : Rat) * ((q11EdgeS005G039082P03LogY * q11EdgeS005G039082P03LogP6) / ((1 : Rat) - (q11EdgeS005G039082P03LogY ^ 2))))) + ((q11EdgeS005G039082P03LogK : Rat) * L2.hi)) = N3.frac (-15893362622154371291566365552780077423212482491519341976983366559506790203864713104451043660480771116602846372454859509793004671498074835799534728487675771109725385878827861) (31227896275990696818868938856182984780224207192077022946175157959238812663600804028139540704679070773608878019387464224147222885762250575786040454807552000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (450584366404315414052879383158588775363298942575928762059342768590280170806234325887022722228100235377049177306711938125706361010119645 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (5953604102816949255916784805465623536165159687388973893237920442230326768645068488110990369809011148274127796010405397508981524483825029046440573807324299264 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (327448225654932209075423164300609294489083782806393564128085624322667972275478766846104470339495613155077028780572296862993983846610376597554231559402836459520 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((82997454769591644070686310366886438969898232575550160631220720506831812111019108494807070414186940518701763266779394651762255665275576 : Int) * 5953604102816949255916784805465623536165159687388973893237920442230326768645068488110990369809011148274127796010405397508981524483825029046440573807324299264 + (397117798770580835171488890964311247166460309601851563423975748568738979925731354853074604367616041633659719606288771278142355301502587825396803 : Int) * 450584366404315414052879383158588775363298942575928762059342768590280170806234325887022722228100235377049177306711938125706361010119645) * (327448225654932209075423164300609294489083782806393564128085624322667972275478766846104470339495613155077028780572296862993983846610376597554231559402836459520 : Int) = (60315828343235274488135905783345735327268841631515341237866759889144162238686422001989666112657062175865395182353199370618367354944594605045287686947951383141 : Int) * 450584366404315414052879383158588775363298942575928762059342768590280170806234325887022722228100235377049177306711938125706361010119645 * 5953604102816949255916784805465623536165159687388973893237920442230326768645068488110990369809011148274127796010405397508981524483825029046440573807324299264 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G039082P03LogY * q11EdgeS005G039082P03LogH0)) + ((2 : Rat) * ((q11EdgeS005G039082P03LogY * q11EdgeS005G039082P03LogP6) / ((1 : Rat) - (q11EdgeS005G039082P03LogY ^ 2))))) = N3.frac (60315828343235274488135905783345735327268841631515341237866759889144162238686422001989666112657062175865395182353199370618367354944594605045287686947951383141) (327448225654932209075423164300609294489083782806393564128085624322667972275478766846104470339495613155077028780572296862993983846610376597554231559402836459520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (327448225654932209075423164300609294489083782806393564128085624322667972275478766846104470339495613155077028780572296862993983846610376597554231559402836459520 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1321894182502 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (327448225654932209075423164300609294489083782806393564128085624322667972275478766846104470339495613155077028780572296862993983846610376597554231559402836459520 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((60315828343235274488135905783345735327268841631515341237866759889144162238686422001989666112657062175865395182353199370618367354944594605045287686947951383141 : Int) * 1321894182502 + (1 : Int) * 327448225654932209075423164300609294489083782806393564128085624322667972275478766846104470339495613155077028780572296862993983846610376597554231559402836459520) * (327448225654932209075423164300609294489083782806393564128085624322667972275478766846104470339495613155077028780572296862993983846610376597554231559402836459520 : Int) = (60315828343482985863213719007873839745227087003892692850927239380967604517387138719697195121629525380061053776036953411644419596294058202797304762189184012901 : Int) * 327448225654932209075423164300609294489083782806393564128085624322667972275478766846104470339495613155077028780572296862993983846610376597554231559402836459520 * 1321894182502 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G039082P03LogY * q11EdgeS005G039082P03LogH0)) + ((2 : Rat) * ((q11EdgeS005G039082P03LogY * q11EdgeS005G039082P03LogP6) / ((1 : Rat) - (q11EdgeS005G039082P03LogY ^ 2))))) + ((q11EdgeS005G039082P03LogUp - q11EdgeS005G039082P03LogDown) / q11EdgeS005G039082P03LogDown)) = N3.frac (60315828343482985863213719007873839745227087003892692850927239380967604517387138719697195121629525380061053776036953411644419596294058202797304762189184012901) (327448225654932209075423164300609294489083782806393564128085624322667972275478766846104470339495613155077028780572296862993983846610376597554231559402836459520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (-1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G039082P03LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (327448225654932209075423164300609294489083782806393564128085624322667972275478766846104470339495613155077028780572296862993983846610376597554231559402836459520 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (31227896275990696818868938856182984780224207192077022946175157959238812663600804028139540704679070773608878019387464224147222885762250575786040454807552000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((60315828343482985863213719007873839745227087003892692850927239380967604517387138719697195121629525380061053776036953411644419596294058202797304762189184012901 : Int) * 1000000000000000000000 + (-693147180559945309417 : Int) * 327448225654932209075423164300609294489083782806393564128085624322667972275478766846104470339495613155077028780572296862993983846610376597554231559402836459520) * (31227896275990696818868938856182984780224207192077022946175157959238812663600804028139540704679070773608878019387464224147222885762250575786040454807552000000000000000000000 : Int) = (-15893362622126581762407770911852581428163984073296316508003934744683022239008435292463927091888529812441564707739764731413772166179372943547740262111501163385768874232614059 : Int) * 327448225654932209075423164300609294489083782806393564128085624322667972275478766846104470339495613155077028780572296862993983846610376597554231559402836459520 * 1000000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G039082P03LogY * q11EdgeS005G039082P03LogH0)) + ((2 : Rat) * ((q11EdgeS005G039082P03LogY * q11EdgeS005G039082P03LogP6) / ((1 : Rat) - (q11EdgeS005G039082P03LogY ^ 2))))) + ((q11EdgeS005G039082P03LogUp - q11EdgeS005G039082P03LogDown) / q11EdgeS005G039082P03LogDown)) + ((q11EdgeS005G039082P03LogK : Rat) * L2.lo)) = N3.frac (-15893362622126581762407770911852581428163984073296316508003934744683022239008435292463927091888529812441564707739764731413772166179372943547740262111501163385768874232614059) (31227896275990696818868938856182984780224207192077022946175157959238812663600804028139540704679070773608878019387464224147222885762250575786040454807552000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (31227896275990696818868938856182984780224207192077022946175157959238812663600804028139540704679070773608878019387464224147222885762250575786040454807552000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (-559593795659 : Int) * 31227896275990696818868938856182984780224207192077022946175157959238812663600804028139540704679070773608878019387464224147222885762250575786040454807552000000000000000000000 ≤ (-15893362622154371291566365552780077423212482491519341976983366559506790203864713104451043660480771116602846372454859509793004671498074835799534728487675771109725385878827861 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (-15893362622154371291566365552780077423212482491519341976983366559506790203864713104451043660480771116602846372454859509793004671498074835799534728487675771109725385878827861 : Int) * 1099511627776 < ((-559593795659 : Int)+1) * 31227896275990696818868938856182984780224207192077022946175157959238812663600804028139540704679070773608878019387464224147222885762250575786040454807552000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G039082P03LogY * q11EdgeS005G039082P03LogH0)) - ((2 : Rat) * ((q11EdgeS005G039082P03LogY * q11EdgeS005G039082P03LogP6) / ((1 : Rat) - (q11EdgeS005G039082P03LogY ^ 2))))) + ((q11EdgeS005G039082P03LogK : Rat) * L2.hi))) = N3.frac (-559593795659) 1099511627776 := root129_rdn_cert (-559593795659 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (31227896275990696818868938856182984780224207192077022946175157959238812663600804028139540704679070773608878019387464224147222885762250575786040454807552000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((-559593795657 : Int)-1) * 31227896275990696818868938856182984780224207192077022946175157959238812663600804028139540704679070773608878019387464224147222885762250575786040454807552000000000000000000000 < (-15893362622126581762407770911852581428163984073296316508003934744683022239008435292463927091888529812441564707739764731413772166179372943547740262111501163385768874232614059 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (-15893362622126581762407770911852581428163984073296316508003934744683022239008435292463927091888529812441564707739764731413772166179372943547740262111501163385768874232614059 : Int) * 1099511627776 ≤ (-559593795657 : Int) * 31227896275990696818868938856182984780224207192077022946175157959238812663600804028139540704679070773608878019387464224147222885762250575786040454807552000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G039082P03LogY * q11EdgeS005G039082P03LogH0)) + ((2 : Rat) * ((q11EdgeS005G039082P03LogY * q11EdgeS005G039082P03LogP6) / ((1 : Rat) - (q11EdgeS005G039082P03LogY ^ 2))))) + ((q11EdgeS005G039082P03LogUp - q11EdgeS005G039082P03LogDown) / q11EdgeS005G039082P03LogDown)) + ((q11EdgeS005G039082P03LogK : Rat) * L2.lo))) = N3.frac (-559593795657) 1099511627776 := root129_rup_cert (-559593795657 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G039082P03LogPositive.lo = N3.frac (-559593795659) (1099511627776) := by simp only [q11EdgeS005G039082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G039082P03LogPositive.hi = N3.frac (-559593795657) (1099511627776) := by simp only [q11EdgeS005G039082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (-559593795659 : Int) * 1099511627776 = (-559593795659 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G039082P03LogY * q11EdgeS005G039082P03LogH0)) - ((2 : Rat) * ((q11EdgeS005G039082P03LogY * q11EdgeS005G039082P03LogP6) / ((1 : Rat) - (q11EdgeS005G039082P03LogY ^ 2))))) + ((q11EdgeS005G039082P03LogK : Rat) * L2.hi))) = q11EdgeS005G039082P03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (-559593795657 : Int) * 1099511627776 = (-559593795657 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G039082P03LogY * q11EdgeS005G039082P03LogH0)) + ((2 : Rat) * ((q11EdgeS005G039082P03LogY * q11EdgeS005G039082P03LogP6) / ((1 : Rat) - (q11EdgeS005G039082P03LogY ^ 2))))) + ((q11EdgeS005G039082P03LogUp - q11EdgeS005G039082P03LogDown) / q11EdgeS005G039082P03LogDown)) + ((q11EdgeS005G039082P03LogK : Rat) * L2.lo))) = q11EdgeS005G039082P03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge65), abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G039082P03LogValue : QI := ⟨((-559593795659 : Rat) / 1099511627776), ((-559593795657 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G039082P03LogValue_exact : logI q11EdgeS005G039082P03LogArgument = q11EdgeS005G039082P03LogValue := by
  refine q11LogI082_exact q11EdgeS005G039082P03LogArgument q11EdgeS005G039082P03LogK q11EdgeS005G039082P03LogPositive q11EdgeS005G039082P03LogValue q11EdgeS005G039082P03LogK_exact q11EdgeS005G039082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082P03LogArgument = N3.frac (41418166387765581545690917236375039033232528783761) (68900757938567079274576820882470572914557501562500) := by simp only [q11EdgeS005G039082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (68900757938567079274576820882470572914557501562500 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 68900757938567079274576820882470572914557501562500 < (41418166387765581545690917236375039033232528783761 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G039082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G039082P03LogPositive.lo = N3.frac (-559593795659) (1099511627776) := by simp only [q11EdgeS005G039082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G039082P03LogPositive.hi = N3.frac (-559593795657) (1099511627776) := by simp only [q11EdgeS005G039082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G039082P03LogValue.lo = N3.frac (-559593795659) (1099511627776) := by simp only [q11EdgeS005G039082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G039082P03LogValue.hi = N3.frac (-559593795657) (1099511627776) := by simp only [q11EdgeS005G039082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-559593795659 : Int) * 1099511627776 = (-559593795659 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G039082P03LogPositive.lo = q11EdgeS005G039082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-559593795657 : Int) * 1099511627776 = (-559593795657 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G039082P03LogPositive.hi = q11EdgeS005G039082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G039082P03AtanMagnitude : Rat := ((2143822204386026633120227 : Rat) / 77748591697512500000000)
def q11EdgeS005G039082P03AtanReduced : Rat := ((77748591697512500000000 : Rat) / 2143822204386026633120227)
def q11EdgeS005G039082P03AtanRatio : Rat := ((77748591697512500000000 : Rat) / 2143822204386026633120227)
def q11EdgeS005G039082P03AtanDown : Rat := ((9968816495 : Rat) / 274877906944)
def q11EdgeS005G039082P03AtanUp : Rat := ((39875265981 : Rat) / 1099511627776)
def q11EdgeS005G039082P03AtanIndex : Nat := 0
theorem q11EdgeS005G039082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G039082P03AtanArgument = q11EdgeS005G039082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS005G039082P03AtanArgument = N3.frac (-2143822204386026633120227) (77748591697512500000000) := by simp only [q11EdgeS005G039082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (77748591697512500000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-2143822204386026633120227 : Int) * 1 < (0 : Int) * 77748591697512500000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G039082P03AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G039082P03AtanArgument) = N3.frac (2143822204386026633120227) (77748591697512500000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-2143822204386026633120227) (77748591697512500000000))
  have hBridge8 : q11EdgeS005G039082P03AtanMagnitude = N3.frac (2143822204386026633120227) (77748591697512500000000) := by simp only [q11EdgeS005G039082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (77748591697512500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (77748591697512500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2143822204386026633120227 : Int) * 77748591697512500000000 = (2143822204386026633120227 : Int) * 77748591697512500000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G039082P03AtanArgument) = q11EdgeS005G039082P03AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G039082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS005G039082P03AtanMagnitude = q11EdgeS005G039082P03AtanReduced := by
  have hBridge1 : q11EdgeS005G039082P03AtanMagnitude = N3.frac (2143822204386026633120227) (77748591697512500000000) := by simp only [q11EdgeS005G039082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (77748591697512500000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 77748591697512500000000 < (2143822204386026633120227 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G039082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (77748591697512500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (2143822204386026633120227 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2143822204386026633120227 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 77748591697512500000000 * (2143822204386026633120227 : Int) = (77748591697512500000000 : Int) * 1 * (2143822204386026633120227 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G039082P03AtanMagnitude) = N3.frac (77748591697512500000000) (2143822204386026633120227) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G039082P03AtanReduced = N3.frac (77748591697512500000000) (2143822204386026633120227) := by simp only [q11EdgeS005G039082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (2143822204386026633120227 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (2143822204386026633120227 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (77748591697512500000000 : Int) * 2143822204386026633120227 = (77748591697512500000000 : Int) * 2143822204386026633120227 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G039082P03AtanMagnitude) = q11EdgeS005G039082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G039082P03AtanIndex_exact : atIdx q11EdgeS005G039082P03AtanReduced = q11EdgeS005G039082P03AtanIndex := by
  have hBridge1 : q11EdgeS005G039082P03AtanReduced = N3.frac (77748591697512500000000) (2143822204386026633120227) := by simp only [q11EdgeS005G039082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2143822204386026633120227 : Int) := by decide +kernel
  have hInt11 : 0 < (8 : Int) := by decide +kernel
  have hInt12 : (77748591697512500000000 : Int) * 8 < (1 : Int) * 2143822204386026633120227 := by decide +kernel
  have hBridge13 : q11EdgeS005G039082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS005G039082P03AtanIndex]
theorem q11EdgeS005G039082P03AtanRatio_exact : (q11EdgeS005G039082P03AtanReduced - (q11EdgeS005G039082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS005G039082P03AtanReduced * ((q11EdgeS005G039082P03AtanIndex : Rat) / 4)) = q11EdgeS005G039082P03AtanRatio := by
  have hBridge1 : q11EdgeS005G039082P03AtanReduced = N3.frac (77748591697512500000000) (2143822204386026633120227) := by simp only [q11EdgeS005G039082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS005G039082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS005G039082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS005G039082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G039082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2143822204386026633120227 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2143822204386026633120227 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((77748591697512500000000 : Int) * 1 - (0 : Int) * 2143822204386026633120227) * (2143822204386026633120227 : Int) = (77748591697512500000000 : Int) * 2143822204386026633120227 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeS005G039082P03AtanReduced - ((q11EdgeS005G039082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (77748591697512500000000) (2143822204386026633120227) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2143822204386026633120227 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (77748591697512500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2143822204386026633120227 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeS005G039082P03AtanReduced * ((q11EdgeS005G039082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G039082P03AtanReduced * ((q11EdgeS005G039082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2143822204386026633120227 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2143822204386026633120227 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (77748591697512500000000 : Int) * 1 * (2143822204386026633120227 : Int) = (77748591697512500000000 : Int) * 2143822204386026633120227 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G039082P03AtanReduced - ((q11EdgeS005G039082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G039082P03AtanReduced * ((q11EdgeS005G039082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (77748591697512500000000) (2143822204386026633120227) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G039082P03AtanRatio = N3.frac (77748591697512500000000) (2143822204386026633120227) := by simp only [q11EdgeS005G039082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (2143822204386026633120227 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (2143822204386026633120227 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (77748591697512500000000 : Int) * 2143822204386026633120227 = (77748591697512500000000 : Int) * 2143822204386026633120227 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G039082P03AtanReduced - ((q11EdgeS005G039082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G039082P03AtanReduced * ((q11EdgeS005G039082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G039082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G039082P03AtanDown_exact : rdn q11EdgeS005G039082P03AtanRatio = q11EdgeS005G039082P03AtanDown := by
  have hBridge1 : q11EdgeS005G039082P03AtanRatio = N3.frac (77748591697512500000000) (2143822204386026633120227) := by simp only [q11EdgeS005G039082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (2143822204386026633120227 : Nat) := by decide +kernel
  have hInt3 : (39875265980 : Int) * 2143822204386026633120227 ≤ (77748591697512500000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (77748591697512500000000 : Int) * 1099511627776 < ((39875265980 : Int)+1) * 2143822204386026633120227 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G039082P03AtanRatio) = N3.frac (39875265980) 1099511627776 := root129_rdn_cert (39875265980 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G039082P03AtanDown = N3.frac (9968816495) (274877906944) := by simp only [q11EdgeS005G039082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (39875265980 : Int) * 274877906944 = (9968816495 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G039082P03AtanRatio) = q11EdgeS005G039082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G039082P03AtanUp_exact : rup q11EdgeS005G039082P03AtanRatio = q11EdgeS005G039082P03AtanUp := by
  have hBridge1 : q11EdgeS005G039082P03AtanRatio = N3.frac (77748591697512500000000) (2143822204386026633120227) := by simp only [q11EdgeS005G039082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (2143822204386026633120227 : Nat) := by decide +kernel
  have hInt3 : ((39875265981 : Int)-1) * 2143822204386026633120227 < (77748591697512500000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (77748591697512500000000 : Int) * 1099511627776 ≤ (39875265981 : Int) * 2143822204386026633120227 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G039082P03AtanRatio) = N3.frac (39875265981) 1099511627776 := root129_rup_cert (39875265981 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G039082P03AtanUp = N3.frac (39875265981) (1099511627776) := by simp only [q11EdgeS005G039082P03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (39875265981 : Int) * 1099511627776 = (39875265981 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G039082P03AtanRatio) = q11EdgeS005G039082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G039082P03AtanH0 : Rat := ((155077434817346780849867849488394191112970589704844277025175882497699475955356401310796045954265476819823859179002563 : Rat) / (63 * 2 ^ 380))
def q11EdgeS005G039082P03AtanH1 : Rat := ((683904466875118461207588130377704289238229636830454825690133411915444400363772827463556561821 : Rat) / (63 * 2 ^ 304))
def q11EdgeS005G039082P03AtanH2 : Rat := ((27150121844735361127491801354577669636033437690230201939345330651161103 : Rat) / (315 * 2 ^ 228))
def q11EdgeS005G039082P03AtanH3 : Rat := ((51328412342432457649259745476955213403212317789 : Rat) / (63 * 2 ^ 152))
def q11EdgeS005G039082P03AtanH4 : Rat := ((75476555024023518258661 : Rat) / (9 * 2 ^ 76))
def q11EdgeS005G039082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G039082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G039082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G039082P03AtanP1 : Rat := ((99377302310984085025 : Rat) / (1 * 2 ^ 76))
def q11EdgeS005G039082P03AtanP2 : Rat := ((9875848214608722766157306238836429250625 : Rat) / (1 * 2 ^ 152))
def q11EdgeS005G039082P03AtanP3 : Rat := ((981435153600563475032563489420648874144265384893762034390625 : Rat) / (1 * 2 ^ 228))
def q11EdgeS005G039082P03AtanP4 : Rat := ((97532377957990297082322088329765817039496410190284378179737569688801099062890625 : Rat) / (1 * 2 ^ 304))
def q11EdgeS005G039082P03AtanP5 : Rat := ((9692504609440362385797731459191674930790233767945113526047664236486795943793782414881175947275390625 : Rat) / (1 * 2 ^ 380))
def q11EdgeS005G039082P03AtanP6 : Rat := ((963214960722961621370267743986725328040351314256710514832592899541632106641031197840526667803280017368068745215087890625 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS005G039082P03AtanH6_exact : hsum (-q11EdgeS005G039082P03AtanDown ^ 2) 6 0 = q11EdgeS005G039082P03AtanH6 := by
  have hBridge1 : q11EdgeS005G039082P03AtanDown = N3.frac (9968816495) (274877906944) := by simp only [q11EdgeS005G039082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9968816495 : Int) * (9968816495 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (99377302310984085025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G039082P03AtanDown * q11EdgeS005G039082P03AtanDown) = N3.frac (99377302310984085025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P03AtanDown ^ 2) = (q11EdgeS005G039082P03AtanDown * q11EdgeS005G039082P03AtanDown) := pow_two q11EdgeS005G039082P03AtanDown
  have hBridge8 : (q11EdgeS005G039082P03AtanDown ^ 2) = N3.frac (99377302310984085025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082P03AtanDown ^ 2)) = N3.frac (-99377302310984085025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (99377302310984085025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082P03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G039082P03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G039082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G039082P03AtanH5_exact : hsum (-q11EdgeS005G039082P03AtanDown ^ 2) 5 1 = q11EdgeS005G039082P03AtanH5 := by
  have hBridge1 : q11EdgeS005G039082P03AtanDown = N3.frac (9968816495) (274877906944) := by simp only [q11EdgeS005G039082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9968816495 : Int) * (9968816495 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (99377302310984085025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G039082P03AtanDown * q11EdgeS005G039082P03AtanDown) = N3.frac (99377302310984085025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P03AtanDown ^ 2) = (q11EdgeS005G039082P03AtanDown * q11EdgeS005G039082P03AtanDown) := pow_two q11EdgeS005G039082P03AtanDown
  have hBridge8 : (q11EdgeS005G039082P03AtanDown ^ 2) = N3.frac (99377302310984085025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082P03AtanDown ^ 2)) = N3.frac (-99377302310984085025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (99377302310984085025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082P03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G039082P03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G039082P03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G039082P03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-99377302310984085025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G039082P03AtanDown ^ 2)) * q11EdgeS005G039082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G039082P03AtanDown ^ 2)) * q11EdgeS005G039082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G039082P03AtanDown ^ 2)) * q11EdgeS005G039082P03AtanH6)) = q11EdgeS005G039082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G039082P03AtanDown ^ 2) 5 0 q11EdgeS005G039082P03AtanH6 q11EdgeS005G039082P03AtanH5 q11EdgeS005G039082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a3b54fd6b7be9e3f : q11EdgeS005G039082P03AtanH4 = N3.frac (75476555024023518258661) (((9 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G039082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P03AtanH4_exact : hsum (-q11EdgeS005G039082P03AtanDown ^ 2) 4 2 = q11EdgeS005G039082P03AtanH4 := by
  have hBridge1 : q11EdgeS005G039082P03AtanDown = N3.frac (9968816495) (274877906944) := by simp only [q11EdgeS005G039082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9968816495 : Int) * (9968816495 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (99377302310984085025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G039082P03AtanDown * q11EdgeS005G039082P03AtanDown) = N3.frac (99377302310984085025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P03AtanDown ^ 2) = (q11EdgeS005G039082P03AtanDown * q11EdgeS005G039082P03AtanDown) := pow_two q11EdgeS005G039082P03AtanDown
  have hBridge8 : (q11EdgeS005G039082P03AtanDown ^ 2) = N3.frac (99377302310984085025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082P03AtanDown ^ 2)) = N3.frac (-99377302310984085025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (99377302310984085025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082P03AtanH4 = N3.frac (75476555024023518258661) (((9 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_a3b54fd6b7be9e3f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G039082P03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G039082P03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-99377302310984085025 : Int) * (1 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (-9034300210089462275 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G039082P03AtanDown ^ 2)) * q11EdgeS005G039082P03AtanH5) = N3.frac (-9034300210089462275) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 76 : Nat) : Int) + (-9034300210089462275 : Int) * 9) * (((9 * 2 ^ 76 : Nat) : Int) : Int) = (75476555024023518258661 : Int) * 9 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G039082P03AtanDown ^ 2)) * q11EdgeS005G039082P03AtanH5)) = N3.frac (75476555024023518258661) (((9 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (75476555024023518258661 : Int) * ((9 * 2 ^ 76 : Nat) : Int) = (75476555024023518258661 : Int) * ((9 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G039082P03AtanDown ^ 2)) * q11EdgeS005G039082P03AtanH5)) = q11EdgeS005G039082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G039082P03AtanDown ^ 2) 4 1 q11EdgeS005G039082P03AtanH5 q11EdgeS005G039082P03AtanH4 q11EdgeS005G039082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c3d18f2213f02329 : q11EdgeS005G039082P03AtanH3 = N3.frac (51328412342432457649259745476955213403212317789) (((63 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G039082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P03AtanH3_exact : hsum (-q11EdgeS005G039082P03AtanDown ^ 2) 3 3 = q11EdgeS005G039082P03AtanH3 := by
  have hBridge1 : q11EdgeS005G039082P03AtanDown = N3.frac (9968816495) (274877906944) := by simp only [q11EdgeS005G039082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9968816495 : Int) * (9968816495 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (99377302310984085025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G039082P03AtanDown * q11EdgeS005G039082P03AtanDown) = N3.frac (99377302310984085025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P03AtanDown ^ 2) = (q11EdgeS005G039082P03AtanDown * q11EdgeS005G039082P03AtanDown) := pow_two q11EdgeS005G039082P03AtanDown
  have hBridge8 : (q11EdgeS005G039082P03AtanDown ^ 2) = N3.frac (99377302310984085025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082P03AtanDown ^ 2)) = N3.frac (-99377302310984085025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (99377302310984085025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082P03AtanH3 = N3.frac (51328412342432457649259745476955213403212317789) (((63 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_c3d18f2213f02329
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G039082P03AtanH4 = N3.frac (75476555024023518258661) (((9 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_a3b54fd6b7be9e3f
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-99377302310984085025 : Int) * (75476555024023518258661 : Int) * (((9 * 2 ^ 152 : Nat) : Int) : Int) = (-7500656426014009834078489032373072366651525 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((9 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G039082P03AtanDown ^ 2)) * q11EdgeS005G039082P03AtanH4) = N3.frac (-7500656426014009834078489032373072366651525) (((9 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((9 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 152 : Nat) : Int) + (-7500656426014009834078489032373072366651525 : Int) * 7) * (((63 * 2 ^ 152 : Nat) : Int) : Int) = (51328412342432457649259745476955213403212317789 : Int) * 7 * ((9 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G039082P03AtanDown ^ 2)) * q11EdgeS005G039082P03AtanH4)) = N3.frac (51328412342432457649259745476955213403212317789) (((63 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (51328412342432457649259745476955213403212317789 : Int) * ((63 * 2 ^ 152 : Nat) : Int) = (51328412342432457649259745476955213403212317789 : Int) * ((63 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G039082P03AtanDown ^ 2)) * q11EdgeS005G039082P03AtanH4)) = q11EdgeS005G039082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G039082P03AtanDown ^ 2) 3 2 q11EdgeS005G039082P03AtanH4 q11EdgeS005G039082P03AtanH3 q11EdgeS005G039082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3f959b8d988ece8a : q11EdgeS005G039082P03AtanH2 = N3.frac (27150121844735361127491801354577669636033437690230201939345330651161103) (((315 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G039082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P03AtanH2_exact : hsum (-q11EdgeS005G039082P03AtanDown ^ 2) 2 4 = q11EdgeS005G039082P03AtanH2 := by
  have hBridge1 : q11EdgeS005G039082P03AtanDown = N3.frac (9968816495) (274877906944) := by simp only [q11EdgeS005G039082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9968816495 : Int) * (9968816495 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (99377302310984085025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G039082P03AtanDown * q11EdgeS005G039082P03AtanDown) = N3.frac (99377302310984085025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P03AtanDown ^ 2) = (q11EdgeS005G039082P03AtanDown * q11EdgeS005G039082P03AtanDown) := pow_two q11EdgeS005G039082P03AtanDown
  have hBridge8 : (q11EdgeS005G039082P03AtanDown ^ 2) = N3.frac (99377302310984085025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082P03AtanDown ^ 2)) = N3.frac (-99377302310984085025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (99377302310984085025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082P03AtanH2 = N3.frac (27150121844735361127491801354577669636033437690230201939345330651161103) (((315 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_3f959b8d988ece8a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G039082P03AtanH3 = N3.frac (51328412342432457649259745476955213403212317789) (((63 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_c3d18f2213f02329
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-99377302310984085025 : Int) * (51328412342432457649259745476955213403212317789 : Int) * (((63 * 2 ^ 228 : Nat) : Int) : Int) = (-5100879150496757106509970627623616598560777538139024321421696009725 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((63 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G039082P03AtanDown ^ 2)) * q11EdgeS005G039082P03AtanH3) = N3.frac (-5100879150496757106509970627623616598560777538139024321421696009725) (((63 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((63 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 228 : Nat) : Int) + (-5100879150496757106509970627623616598560777538139024321421696009725 : Int) * 5) * (((315 * 2 ^ 228 : Nat) : Int) : Int) = (27150121844735361127491801354577669636033437690230201939345330651161103 : Int) * 5 * ((63 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G039082P03AtanDown ^ 2)) * q11EdgeS005G039082P03AtanH3)) = N3.frac (27150121844735361127491801354577669636033437690230201939345330651161103) (((315 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (27150121844735361127491801354577669636033437690230201939345330651161103 : Int) * ((315 * 2 ^ 228 : Nat) : Int) = (27150121844735361127491801354577669636033437690230201939345330651161103 : Int) * ((315 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G039082P03AtanDown ^ 2)) * q11EdgeS005G039082P03AtanH3)) = q11EdgeS005G039082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G039082P03AtanDown ^ 2) 2 3 q11EdgeS005G039082P03AtanH3 q11EdgeS005G039082P03AtanH2 q11EdgeS005G039082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_37396661b0bf4404 : q11EdgeS005G039082P03AtanH1 = N3.frac (683904466875118461207588130377704289238229636830454825690133411915444400363772827463556561821) (((63 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G039082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P03AtanH1_exact : hsum (-q11EdgeS005G039082P03AtanDown ^ 2) 1 5 = q11EdgeS005G039082P03AtanH1 := by
  have hBridge1 : q11EdgeS005G039082P03AtanDown = N3.frac (9968816495) (274877906944) := by simp only [q11EdgeS005G039082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9968816495 : Int) * (9968816495 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (99377302310984085025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G039082P03AtanDown * q11EdgeS005G039082P03AtanDown) = N3.frac (99377302310984085025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P03AtanDown ^ 2) = (q11EdgeS005G039082P03AtanDown * q11EdgeS005G039082P03AtanDown) := pow_two q11EdgeS005G039082P03AtanDown
  have hBridge8 : (q11EdgeS005G039082P03AtanDown ^ 2) = N3.frac (99377302310984085025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082P03AtanDown ^ 2)) = N3.frac (-99377302310984085025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (99377302310984085025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082P03AtanH1 = N3.frac (683904466875118461207588130377704289238229636830454825690133411915444400363772827463556561821) (((63 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_37396661b0bf4404
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G039082P03AtanH2 = N3.frac (27150121844735361127491801354577669636033437690230201939345330651161103) (((315 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_3f959b8d988ece8a
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((63 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-99377302310984085025 : Int) * (27150121844735361127491801354577669636033437690230201939345330651161103 : Int) * (((63 * 2 ^ 304 : Nat) : Int) : Int) = (-539621173268863778609620927846772875063743441299754523609779067627716356708305814064956515 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((315 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G039082P03AtanDown ^ 2)) * q11EdgeS005G039082P03AtanH2) = N3.frac (-539621173268863778609620927846772875063743441299754523609779067627716356708305814064956515) (((63 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((63 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((63 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 304 : Nat) : Int) + (-539621173268863778609620927846772875063743441299754523609779067627716356708305814064956515 : Int) * 3) * (((63 * 2 ^ 304 : Nat) : Int) : Int) = (683904466875118461207588130377704289238229636830454825690133411915444400363772827463556561821 : Int) * 3 * ((63 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G039082P03AtanDown ^ 2)) * q11EdgeS005G039082P03AtanH2)) = N3.frac (683904466875118461207588130377704289238229636830454825690133411915444400363772827463556561821) (((63 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (683904466875118461207588130377704289238229636830454825690133411915444400363772827463556561821 : Int) * ((63 * 2 ^ 304 : Nat) : Int) = (683904466875118461207588130377704289238229636830454825690133411915444400363772827463556561821 : Int) * ((63 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G039082P03AtanDown ^ 2)) * q11EdgeS005G039082P03AtanH2)) = q11EdgeS005G039082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G039082P03AtanDown ^ 2) 1 4 q11EdgeS005G039082P03AtanH2 q11EdgeS005G039082P03AtanH1 q11EdgeS005G039082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_3517e95165adc187 : q11EdgeS005G039082P03AtanH0 = N3.frac (155077434817346780849867849488394191112970589704844277025175882497699475955356401310796045954265476819823859179002563) (((63 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G039082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P03AtanH0_exact : hsum (-q11EdgeS005G039082P03AtanDown ^ 2) 0 6 = q11EdgeS005G039082P03AtanH0 := by
  have hBridge1 : q11EdgeS005G039082P03AtanDown = N3.frac (9968816495) (274877906944) := by simp only [q11EdgeS005G039082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9968816495 : Int) * (9968816495 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (99377302310984085025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G039082P03AtanDown * q11EdgeS005G039082P03AtanDown) = N3.frac (99377302310984085025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P03AtanDown ^ 2) = (q11EdgeS005G039082P03AtanDown * q11EdgeS005G039082P03AtanDown) := pow_two q11EdgeS005G039082P03AtanDown
  have hBridge8 : (q11EdgeS005G039082P03AtanDown ^ 2) = N3.frac (99377302310984085025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082P03AtanDown ^ 2)) = N3.frac (-99377302310984085025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (99377302310984085025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082P03AtanH0 = N3.frac (155077434817346780849867849488394191112970589704844277025175882497699475955356401310796045954265476819823859179002563) (((63 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_3517e95165adc187
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G039082P03AtanH1 = N3.frac (683904466875118461207588130377704289238229636830454825690133411915444400363772827463556561821) (((63 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_37396661b0bf4404
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-99377302310984085025 : Int) * (683904466875118461207588130377704289238229636830454825690133411915444400363772827463556561821 : Int) * (((63 * 2 ^ 380 : Nat) : Int) : Int) = (-67964580956481048480870905921288244530883672613419229870522781518053519913865471647627424343878515852238532830525 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((63 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G039082P03AtanDown ^ 2)) * q11EdgeS005G039082P03AtanH1) = N3.frac (-67964580956481048480870905921288244530883672613419229870522781518053519913865471647627424343878515852238532830525) (((63 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((63 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((63 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 380 : Nat) : Int) + (-67964580956481048480870905921288244530883672613419229870522781518053519913865471647627424343878515852238532830525 : Int) * 1) * (((63 * 2 ^ 380 : Nat) : Int) : Int) = (155077434817346780849867849488394191112970589704844277025175882497699475955356401310796045954265476819823859179002563 : Int) * 1 * ((63 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G039082P03AtanDown ^ 2)) * q11EdgeS005G039082P03AtanH1)) = N3.frac (155077434817346780849867849488394191112970589704844277025175882497699475955356401310796045954265476819823859179002563) (((63 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (155077434817346780849867849488394191112970589704844277025175882497699475955356401310796045954265476819823859179002563 : Int) * ((63 * 2 ^ 380 : Nat) : Int) = (155077434817346780849867849488394191112970589704844277025175882497699475955356401310796045954265476819823859179002563 : Int) * ((63 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G039082P03AtanDown ^ 2)) * q11EdgeS005G039082P03AtanH1)) = q11EdgeS005G039082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G039082P03AtanDown ^ 2) 0 5 q11EdgeS005G039082P03AtanH1 q11EdgeS005G039082P03AtanH0 q11EdgeS005G039082P03AtanH1_exact hBridge33
theorem q11EdgeS005G039082P03AtanP0_exact : (q11EdgeS005G039082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G039082P03AtanP0 := by
  have hBridge1 : q11EdgeS005G039082P03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G039082P03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G039082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e701e6b72f1803e6 : q11EdgeS005G039082P03AtanP1 = N3.frac (99377302310984085025) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G039082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P03AtanP1_exact : (q11EdgeS005G039082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G039082P03AtanP1 := by
  have hBridge1 : q11EdgeS005G039082P03AtanP1 = N3.frac (99377302310984085025) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_e701e6b72f1803e6
  have hBridge2 : q11EdgeS005G039082P03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G039082P03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082P03AtanDown = N3.frac (9968816495) (274877906944) := by simp only [q11EdgeS005G039082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9968816495 : Int) * (9968816495 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (99377302310984085025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G039082P03AtanDown * q11EdgeS005G039082P03AtanDown) = N3.frac (99377302310984085025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P03AtanDown ^ 2) = (q11EdgeS005G039082P03AtanDown * q11EdgeS005G039082P03AtanDown) := pow_two q11EdgeS005G039082P03AtanDown
  have hBridge10 : (q11EdgeS005G039082P03AtanDown ^ 2) = N3.frac (99377302310984085025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (99377302310984085025 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (99377302310984085025 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G039082P03AtanP0 * (q11EdgeS005G039082P03AtanDown ^ 2)) = N3.frac (99377302310984085025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (99377302310984085025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (99377302310984085025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G039082P03AtanP0 * (q11EdgeS005G039082P03AtanDown ^ 2)) = q11EdgeS005G039082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P03AtanDown ^ 2) 0 q11EdgeS005G039082P03AtanP0 q11EdgeS005G039082P03AtanP1 q11EdgeS005G039082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_47499f1e5ac86074 : q11EdgeS005G039082P03AtanP2 = N3.frac (9875848214608722766157306238836429250625) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G039082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P03AtanP2_exact : (q11EdgeS005G039082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G039082P03AtanP2 := by
  have hBridge1 : q11EdgeS005G039082P03AtanP2 = N3.frac (9875848214608722766157306238836429250625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_47499f1e5ac86074
  have hBridge2 : q11EdgeS005G039082P03AtanP1 = N3.frac (99377302310984085025) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_e701e6b72f1803e6
  have hBridge3 : q11EdgeS005G039082P03AtanDown = N3.frac (9968816495) (274877906944) := by simp only [q11EdgeS005G039082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9968816495 : Int) * (9968816495 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (99377302310984085025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G039082P03AtanDown * q11EdgeS005G039082P03AtanDown) = N3.frac (99377302310984085025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P03AtanDown ^ 2) = (q11EdgeS005G039082P03AtanDown * q11EdgeS005G039082P03AtanDown) := pow_two q11EdgeS005G039082P03AtanDown
  have hBridge10 : (q11EdgeS005G039082P03AtanDown ^ 2) = N3.frac (99377302310984085025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (99377302310984085025 : Int) * (99377302310984085025 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (9875848214608722766157306238836429250625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G039082P03AtanP1 * (q11EdgeS005G039082P03AtanDown ^ 2)) = N3.frac (9875848214608722766157306238836429250625) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9875848214608722766157306238836429250625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (9875848214608722766157306238836429250625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G039082P03AtanP1 * (q11EdgeS005G039082P03AtanDown ^ 2)) = q11EdgeS005G039082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P03AtanDown ^ 2) 1 q11EdgeS005G039082P03AtanP1 q11EdgeS005G039082P03AtanP2 q11EdgeS005G039082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_932df82091e998ab : q11EdgeS005G039082P03AtanP3 = N3.frac (981435153600563475032563489420648874144265384893762034390625) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G039082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P03AtanP3_exact : (q11EdgeS005G039082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G039082P03AtanP3 := by
  have hBridge1 : q11EdgeS005G039082P03AtanP3 = N3.frac (981435153600563475032563489420648874144265384893762034390625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_932df82091e998ab
  have hBridge2 : q11EdgeS005G039082P03AtanP2 = N3.frac (9875848214608722766157306238836429250625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_47499f1e5ac86074
  have hBridge3 : q11EdgeS005G039082P03AtanDown = N3.frac (9968816495) (274877906944) := by simp only [q11EdgeS005G039082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9968816495 : Int) * (9968816495 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (99377302310984085025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G039082P03AtanDown * q11EdgeS005G039082P03AtanDown) = N3.frac (99377302310984085025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P03AtanDown ^ 2) = (q11EdgeS005G039082P03AtanDown * q11EdgeS005G039082P03AtanDown) := pow_two q11EdgeS005G039082P03AtanDown
  have hBridge10 : (q11EdgeS005G039082P03AtanDown ^ 2) = N3.frac (99377302310984085025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9875848214608722766157306238836429250625 : Int) * (99377302310984085025 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (981435153600563475032563489420648874144265384893762034390625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G039082P03AtanP2 * (q11EdgeS005G039082P03AtanDown ^ 2)) = N3.frac (981435153600563475032563489420648874144265384893762034390625) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (981435153600563475032563489420648874144265384893762034390625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (981435153600563475032563489420648874144265384893762034390625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G039082P03AtanP2 * (q11EdgeS005G039082P03AtanDown ^ 2)) = q11EdgeS005G039082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P03AtanDown ^ 2) 2 q11EdgeS005G039082P03AtanP2 q11EdgeS005G039082P03AtanP3 q11EdgeS005G039082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ad75d38e84909ac4 : q11EdgeS005G039082P03AtanP4 = N3.frac (97532377957990297082322088329765817039496410190284378179737569688801099062890625) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G039082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P03AtanP4_exact : (q11EdgeS005G039082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G039082P03AtanP4 := by
  have hBridge1 : q11EdgeS005G039082P03AtanP4 = N3.frac (97532377957990297082322088329765817039496410190284378179737569688801099062890625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_ad75d38e84909ac4
  have hBridge2 : q11EdgeS005G039082P03AtanP3 = N3.frac (981435153600563475032563489420648874144265384893762034390625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_932df82091e998ab
  have hBridge3 : q11EdgeS005G039082P03AtanDown = N3.frac (9968816495) (274877906944) := by simp only [q11EdgeS005G039082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9968816495 : Int) * (9968816495 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (99377302310984085025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G039082P03AtanDown * q11EdgeS005G039082P03AtanDown) = N3.frac (99377302310984085025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P03AtanDown ^ 2) = (q11EdgeS005G039082P03AtanDown * q11EdgeS005G039082P03AtanDown) := pow_two q11EdgeS005G039082P03AtanDown
  have hBridge10 : (q11EdgeS005G039082P03AtanDown ^ 2) = N3.frac (99377302310984085025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (981435153600563475032563489420648874144265384893762034390625 : Int) * (99377302310984085025 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (97532377957990297082322088329765817039496410190284378179737569688801099062890625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G039082P03AtanP3 * (q11EdgeS005G039082P03AtanDown ^ 2)) = N3.frac (97532377957990297082322088329765817039496410190284378179737569688801099062890625) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (97532377957990297082322088329765817039496410190284378179737569688801099062890625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (97532377957990297082322088329765817039496410190284378179737569688801099062890625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G039082P03AtanP3 * (q11EdgeS005G039082P03AtanDown ^ 2)) = q11EdgeS005G039082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P03AtanDown ^ 2) 3 q11EdgeS005G039082P03AtanP3 q11EdgeS005G039082P03AtanP4 q11EdgeS005G039082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5e5faac2b5ce5ca6 : q11EdgeS005G039082P03AtanP5 = N3.frac (9692504609440362385797731459191674930790233767945113526047664236486795943793782414881175947275390625) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G039082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P03AtanP5_exact : (q11EdgeS005G039082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G039082P03AtanP5 := by
  have hBridge1 : q11EdgeS005G039082P03AtanP5 = N3.frac (9692504609440362385797731459191674930790233767945113526047664236486795943793782414881175947275390625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_5e5faac2b5ce5ca6
  have hBridge2 : q11EdgeS005G039082P03AtanP4 = N3.frac (97532377957990297082322088329765817039496410190284378179737569688801099062890625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_ad75d38e84909ac4
  have hBridge3 : q11EdgeS005G039082P03AtanDown = N3.frac (9968816495) (274877906944) := by simp only [q11EdgeS005G039082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9968816495 : Int) * (9968816495 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (99377302310984085025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G039082P03AtanDown * q11EdgeS005G039082P03AtanDown) = N3.frac (99377302310984085025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P03AtanDown ^ 2) = (q11EdgeS005G039082P03AtanDown * q11EdgeS005G039082P03AtanDown) := pow_two q11EdgeS005G039082P03AtanDown
  have hBridge10 : (q11EdgeS005G039082P03AtanDown ^ 2) = N3.frac (99377302310984085025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (97532377957990297082322088329765817039496410190284378179737569688801099062890625 : Int) * (99377302310984085025 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (9692504609440362385797731459191674930790233767945113526047664236486795943793782414881175947275390625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G039082P03AtanP4 * (q11EdgeS005G039082P03AtanDown ^ 2)) = N3.frac (9692504609440362385797731459191674930790233767945113526047664236486795943793782414881175947275390625) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9692504609440362385797731459191674930790233767945113526047664236486795943793782414881175947275390625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (9692504609440362385797731459191674930790233767945113526047664236486795943793782414881175947275390625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G039082P03AtanP4 * (q11EdgeS005G039082P03AtanDown ^ 2)) = q11EdgeS005G039082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P03AtanDown ^ 2) 4 q11EdgeS005G039082P03AtanP4 q11EdgeS005G039082P03AtanP5 q11EdgeS005G039082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_744809838da008e0 : q11EdgeS005G039082P03AtanP6 = N3.frac (963214960722961621370267743986725328040351314256710514832592899541632106641031197840526667803280017368068745215087890625) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS005G039082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P03AtanP6_exact : (q11EdgeS005G039082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G039082P03AtanP6 := by
  have hBridge1 : q11EdgeS005G039082P03AtanP6 = N3.frac (963214960722961621370267743986725328040351314256710514832592899541632106641031197840526667803280017368068745215087890625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_744809838da008e0
  have hBridge2 : q11EdgeS005G039082P03AtanP5 = N3.frac (9692504609440362385797731459191674930790233767945113526047664236486795943793782414881175947275390625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_5e5faac2b5ce5ca6
  have hBridge3 : q11EdgeS005G039082P03AtanDown = N3.frac (9968816495) (274877906944) := by simp only [q11EdgeS005G039082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9968816495 : Int) * (9968816495 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (99377302310984085025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G039082P03AtanDown * q11EdgeS005G039082P03AtanDown) = N3.frac (99377302310984085025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P03AtanDown ^ 2) = (q11EdgeS005G039082P03AtanDown * q11EdgeS005G039082P03AtanDown) := pow_two q11EdgeS005G039082P03AtanDown
  have hBridge10 : (q11EdgeS005G039082P03AtanDown ^ 2) = N3.frac (99377302310984085025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9692504609440362385797731459191674930790233767945113526047664236486795943793782414881175947275390625 : Int) * (99377302310984085025 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (963214960722961621370267743986725328040351314256710514832592899541632106641031197840526667803280017368068745215087890625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G039082P03AtanP5 * (q11EdgeS005G039082P03AtanDown ^ 2)) = N3.frac (963214960722961621370267743986725328040351314256710514832592899541632106641031197840526667803280017368068745215087890625) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (963214960722961621370267743986725328040351314256710514832592899541632106641031197840526667803280017368068745215087890625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (963214960722961621370267743986725328040351314256710514832592899541632106641031197840526667803280017368068745215087890625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G039082P03AtanP5 * (q11EdgeS005G039082P03AtanDown ^ 2)) = q11EdgeS005G039082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P03AtanDown ^ 2) 5 q11EdgeS005G039082P03AtanP5 q11EdgeS005G039082P03AtanP6 q11EdgeS005G039082P03AtanP5_exact hBridge19
def q11EdgeS005G039082P03AtanSeries : QI := ⟨((1518501527034591479684522595600240249572496744310692708921510669509039236904441407628230142190047644444760746252397730692210852054627875222397303433455 : Rat) / (819 * 2 ^ 494)), ((1518501527072689459467067388149689060269105958174857542894867599058564107217283673385865018311106841513096956115905788807303864430051206255457007523601 : Rat) / (819 * 2 ^ 494))⟩
def q11EdgeS005G039082P03AtanShifted : QI := ⟨((1518501527034591479684522595600240249572496744310692708921510669509039236904441407628230142190047644444760746252397730692210852054627875222397303433455 : Rat) / (819 * 2 ^ 494)), ((1518501527072689459467067388149689060269105958174857542894867599058564107217283673385865018311106841513096956115905788807303864430051206255457007523601 : Rat) / (819 * 2 ^ 494))⟩
def q11EdgeS005G039082P03AtanPositive : QI := ⟨((6130299904381933602484941728341771230837081648180261715647521054691618840381291183443714667790146779817360828531074051626719738998292270249990686863744094193925889983 : Rat) / (78105926513671875 * 2 ^ 494)), ((6130299904385566908987473795137745343649193922194936688990270520201444698874374873790257115547904877040732853513256872129982666774166187109764331262380829699616137281 : Rat) / (78105926513671875 * 2 ^ 494))⟩
def q11EdgeS005G039082P03AtanValue : QI := ⟨((-843625514183 : Rat) / 549755813888), ((-421812757091 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_08afa5c4ab559303 : q11EdgeS005G039082P03AtanSeries.lo = N3.frac (1518501527034591479684522595600240249572496744310692708921510669509039236904441407628230142190047644444760746252397730692210852054627875222397303433455) (((819 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G039082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9b0be90a62c0dfce : q11EdgeS005G039082P03AtanSeries.hi = N3.frac (1518501527072689459467067388149689060269105958174857542894867599058564107217283673385865018311106841513096956115905788807303864430051206255457007523601) (((819 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G039082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P03AtanSeries_exact : atser q11EdgeS005G039082P03AtanRatio = q11EdgeS005G039082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G039082P03AtanRatio q11EdgeS005G039082P03AtanDown q11EdgeS005G039082P03AtanUp q11EdgeS005G039082P03AtanH0 q11EdgeS005G039082P03AtanP6 q11EdgeS005G039082P03AtanSeries
    q11EdgeS005G039082P03AtanDown_exact q11EdgeS005G039082P03AtanUp_exact q11EdgeS005G039082P03AtanH0_exact q11EdgeS005G039082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082P03AtanDown = N3.frac (9968816495) (274877906944) := by simp only [q11EdgeS005G039082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G039082P03AtanUp = N3.frac (39875265981) (1099511627776) := by simp only [q11EdgeS005G039082P03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G039082P03AtanH0 = N3.frac (155077434817346780849867849488394191112970589704844277025175882497699475955356401310796045954265476819823859179002563) (((63 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_3517e95165adc187
  have hBridge7 : q11EdgeS005G039082P03AtanP6 = N3.frac (963214960722961621370267743986725328040351314256710514832592899541632106641031197840526667803280017368068745215087890625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_744809838da008e0
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 274877906944 ≤ (9968816495 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G039082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((63 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt14 : (((63 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt15 : (9968816495 : Int) * (155077434817346780849867849488394191112970589704844277025175882497699475955356401310796045954265476819823859179002563 : Int) * (((63 * 2 ^ 418 : Nat) : Int) : Int) = (1545938490209453901071312736550081323429163623099528810214922867719248335456612776990903244489659700930500230378197907681676685 : Int) * 274877906944 * ((63 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G039082P03AtanDown * q11EdgeS005G039082P03AtanH0) = N3.frac (1545938490209453901071312736550081323429163623099528810214922867719248335456612776990903244489659700930500230378197907681676685) (((63 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (9968816495 : Int) * (963214960722961621370267743986725328040351314256710514832592899541632106641031197840526667803280017368068745215087890625 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (9602113188685836936367869588821304511202940207157224444703094260570500083904710848842250625484723252242690193594120486937255859375 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G039082P03AtanDown * q11EdgeS005G039082P03AtanP6) = N3.frac (9602113188685836936367869588821304511202940207157224444703094260570500083904710848842250625484723252242690193594120486937255859375) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (9602113188685836936367869588821304511202940207157224444703094260570500083904710848842250625484723252242690193594120486937255859375 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (9602113188685836936367869588821304511202940207157224444703094260570500083904710848842250625484723252242690193594120486937255859375 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G039082P03AtanDown * q11EdgeS005G039082P03AtanP6) / (13 : Rat)) = N3.frac (9602113188685836936367869588821304511202940207157224444703094260570500083904710848842250625484723252242690193594120486937255859375) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((63 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((819 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt32 : ((1545938490209453901071312736550081323429163623099528810214922867719248335456612776990903244489659700930500230378197907681676685 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (9602113188685836936367869588821304511202940207157224444703094260570500083904710848842250625484723252242690193594120486937255859375 : Int) * ((63 * 2 ^ 418 : Nat) : Int)) * (((819 * 2 ^ 494 : Nat) : Int) : Int) = (1518501527034591479684522595600240249572496744310692708921510669509039236904441407628230142190047644444760746252397730692210852054627875222397303433455 : Int) * ((63 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G039082P03AtanDown * q11EdgeS005G039082P03AtanH0) - ((q11EdgeS005G039082P03AtanDown * q11EdgeS005G039082P03AtanP6) / (13 : Rat))) = N3.frac (1518501527034591479684522595600240249572496744310692708921510669509039236904441407628230142190047644444760746252397730692210852054627875222397303433455) (((819 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((63 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((819 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt37 : ((1545938490209453901071312736550081323429163623099528810214922867719248335456612776990903244489659700930500230378197907681676685 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (9602113188685836936367869588821304511202940207157224444703094260570500083904710848842250625484723252242690193594120486937255859375 : Int) * ((63 * 2 ^ 418 : Nat) : Int)) * (((819 * 2 ^ 494 : Nat) : Int) : Int) = (1518501527034591480894388857374655703554848312502177077333081135610849516937031284460113152762041211398884325063472860474789816447487056576491541714705 : Int) * ((63 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G039082P03AtanDown * q11EdgeS005G039082P03AtanH0) + ((q11EdgeS005G039082P03AtanDown * q11EdgeS005G039082P03AtanP6) / (13 : Rat))) = N3.frac (1518501527034591480894388857374655703554848312502177077333081135610849516937031284460113152762041211398884325063472860474789816447487056576491541714705) (((819 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((39875265981 : Int) * 274877906944 - (9968816495 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge43 : (q11EdgeS005G039082P03AtanUp - q11EdgeS005G039082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((819 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((819 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt47 : ((1518501527034591480894388857374655703554848312502177077333081135610849516937031284460113152762041211398884325063472860474789816447487056576491541714705 : Int) * 1099511627776 + (1 : Int) * ((819 * 2 ^ 494 : Nat) : Int)) * (((819 * 2 ^ 494 : Nat) : Int) : Int) = (1518501527072689459467067388149689060269105958174857542894867599058564107217283673385865018311106841513096956115905788807303864430051206255457007523601 : Int) * ((819 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G039082P03AtanDown * q11EdgeS005G039082P03AtanH0) + ((q11EdgeS005G039082P03AtanDown * q11EdgeS005G039082P03AtanP6) / (13 : Rat))) + (q11EdgeS005G039082P03AtanUp - q11EdgeS005G039082P03AtanDown)) = N3.frac (1518501527072689459467067388149689060269105958174857542894867599058564107217283673385865018311106841513096956115905788807303864430051206255457007523601) (((819 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G039082P03AtanSeries.lo = N3.frac (1518501527034591479684522595600240249572496744310692708921510669509039236904441407628230142190047644444760746252397730692210852054627875222397303433455) (((819 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_08afa5c4ab559303
  have hBridge52 : q11EdgeS005G039082P03AtanSeries.hi = N3.frac (1518501527072689459467067388149689060269105958174857542894867599058564107217283673385865018311106841513096956115905788807303864430051206255457007523601) (((819 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9b0be90a62c0dfce
  have hInt53 : (((819 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt54 : (((819 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt55 : (1518501527034591479684522595600240249572496744310692708921510669509039236904441407628230142190047644444760746252397730692210852054627875222397303433455 : Int) * ((819 * 2 ^ 494 : Nat) : Int) = (1518501527034591479684522595600240249572496744310692708921510669509039236904441407628230142190047644444760746252397730692210852054627875222397303433455 : Int) * ((819 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G039082P03AtanDown * q11EdgeS005G039082P03AtanH0) - ((q11EdgeS005G039082P03AtanDown * q11EdgeS005G039082P03AtanP6) / (13 : Rat))) = q11EdgeS005G039082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((819 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt58 : (((819 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt59 : (1518501527072689459467067388149689060269105958174857542894867599058564107217283673385865018311106841513096956115905788807303864430051206255457007523601 : Int) * ((819 * 2 ^ 494 : Nat) : Int) = (1518501527072689459467067388149689060269105958174857542894867599058564107217283673385865018311106841513096956115905788807303864430051206255457007523601 : Int) * ((819 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G039082P03AtanDown * q11EdgeS005G039082P03AtanH0) + ((q11EdgeS005G039082P03AtanDown * q11EdgeS005G039082P03AtanP6) / (13 : Rat))) + (q11EdgeS005G039082P03AtanUp - q11EdgeS005G039082P03AtanDown)) = q11EdgeS005G039082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_739f175699a2b059 : q11EdgeS005G039082P03AtanShifted.lo = N3.frac (1518501527034591479684522595600240249572496744310692708921510669509039236904441407628230142190047644444760746252397730692210852054627875222397303433455) (((819 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G039082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0198aba5db1caab1 : q11EdgeS005G039082P03AtanShifted.hi = N3.frac (1518501527072689459467067388149689060269105958174857542894867599058564107217283673385865018311106841513096956115905788807303864430051206255457007523601) (((819 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G039082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P03AtanShifted_exact : atanS q11EdgeS005G039082P03AtanReduced = q11EdgeS005G039082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G039082P03AtanReduced q11EdgeS005G039082P03AtanRatio q11EdgeS005G039082P03AtanIndex q11EdgeS005G039082P03AtanSeries q11EdgeS005G039082P03AtanShifted
    q11EdgeS005G039082P03AtanIndex_exact q11EdgeS005G039082P03AtanRatio_exact q11EdgeS005G039082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082P03AtanSeries.lo = N3.frac (1518501527034591479684522595600240249572496744310692708921510669509039236904441407628230142190047644444760746252397730692210852054627875222397303433455) (((819 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_08afa5c4ab559303
  have hBridge5 : q11EdgeS005G039082P03AtanSeries.hi = N3.frac (1518501527072689459467067388149689060269105958174857542894867599058564107217283673385865018311106841513096956115905788807303864430051206255457007523601) (((819 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9b0be90a62c0dfce
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (((819 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt8 : (((819 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt9 : ((0 : Int) * ((819 * 2 ^ 494 : Nat) : Int) + (1518501527034591479684522595600240249572496744310692708921510669509039236904441407628230142190047644444760746252397730692210852054627875222397303433455 : Int) * 1) * (((819 * 2 ^ 494 : Nat) : Int) : Int) = (1518501527034591479684522595600240249572496744310692708921510669509039236904441407628230142190047644444760746252397730692210852054627875222397303433455 : Int) * 1 * ((819 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS005G039082P03AtanSeries.lo) = N3.frac (1518501527034591479684522595600240249572496744310692708921510669509039236904441407628230142190047644444760746252397730692210852054627875222397303433455) (((819 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((819 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt13 : (((819 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt14 : ((0 : Int) * ((819 * 2 ^ 494 : Nat) : Int) + (1518501527072689459467067388149689060269105958174857542894867599058564107217283673385865018311106841513096956115905788807303864430051206255457007523601 : Int) * 1) * (((819 * 2 ^ 494 : Nat) : Int) : Int) = (1518501527072689459467067388149689060269105958174857542894867599058564107217283673385865018311106841513096956115905788807303864430051206255457007523601 : Int) * 1 * ((819 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS005G039082P03AtanSeries.hi) = N3.frac (1518501527072689459467067388149689060269105958174857542894867599058564107217283673385865018311106841513096956115905788807303864430051206255457007523601) (((819 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS005G039082P03AtanShifted.lo = N3.frac (1518501527034591479684522595600240249572496744310692708921510669509039236904441407628230142190047644444760746252397730692210852054627875222397303433455) (((819 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_739f175699a2b059
  have hBridge17 : q11EdgeS005G039082P03AtanShifted.hi = N3.frac (1518501527072689459467067388149689060269105958174857542894867599058564107217283673385865018311106841513096956115905788807303864430051206255457007523601) (((819 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0198aba5db1caab1
  have hInt18 : (((819 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt19 : (((819 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt20 : (1518501527034591479684522595600240249572496744310692708921510669509039236904441407628230142190047644444760746252397730692210852054627875222397303433455 : Int) * ((819 * 2 ^ 494 : Nat) : Int) = (1518501527034591479684522595600240249572496744310692708921510669509039236904441407628230142190047644444760746252397730692210852054627875222397303433455 : Int) * ((819 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS005G039082P03AtanSeries.lo) = q11EdgeS005G039082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((819 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt23 : (((819 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt24 : (1518501527072689459467067388149689060269105958174857542894867599058564107217283673385865018311106841513096956115905788807303864430051206255457007523601 : Int) * ((819 * 2 ^ 494 : Nat) : Int) = (1518501527072689459467067388149689060269105958174857542894867599058564107217283673385865018311106841513096956115905788807303864430051206255457007523601 : Int) * ((819 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS005G039082P03AtanSeries.hi) = q11EdgeS005G039082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS005G039082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_3d21475f96e24844 : q11EdgeS005G039082P03AtanPositive.lo = N3.frac (6130299904381933602484941728341771230837081648180261715647521054691618840381291183443714667790146779817360828531074051626719738998292270249990686863744094193925889983) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G039082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_556d0e17b8064dc3 : q11EdgeS005G039082P03AtanPositive.hi = N3.frac (6130299904385566908987473795137745343649193922194936688990270520201444698874374873790257115547904877040732853513256872129982666774166187109764331262380829699616137281) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G039082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P03AtanPositive_exact : atanP q11EdgeS005G039082P03AtanMagnitude = q11EdgeS005G039082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G039082P03AtanMagnitude q11EdgeS005G039082P03AtanReduced q11EdgeS005G039082P03AtanShifted q11EdgeS005G039082P03AtanPositive
    q11EdgeS005G039082P03AtanReduced_exact q11EdgeS005G039082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082P03AtanMagnitude = N3.frac (2143822204386026633120227) (77748591697512500000000) := by simp only [q11EdgeS005G039082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (77748591697512500000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 77748591697512500000000 < (2143822204386026633120227 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G039082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G039082P03AtanShifted.lo = N3.frac (1518501527034591479684522595600240249572496744310692708921510669509039236904441407628230142190047644444760746252397730692210852054627875222397303433455) (((819 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_739f175699a2b059
  have hBridge24 : q11EdgeS005G039082P03AtanShifted.hi = N3.frac (1518501527072689459467067388149689060269105958174857542894867599058564107217283673385865018311106841513096956115905788807303864430051206255457007523601) (((819 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0198aba5db1caab1
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((819 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt32 : (((78105926513671875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((819 * 2 ^ 494 : Nat) : Int) - (1518501527072689459467067388149689060269105958174857542894867599058564107217283673385865018311106841513096956115905788807303864430051206255457007523601 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 494 : Nat) : Int) : Int) = (6130299904381933602484941728341771230837081648180261715647521054691618840381291183443714667790146779817360828531074051626719738998292270249990686863744094193925889983 : Int) * 100000000000000000000 * ((819 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G039082P03AtanShifted.hi) = N3.frac (6130299904381933602484941728341771230837081648180261715647521054691618840381291183443714667790146779817360828531074051626719738998292270249990686863744094193925889983) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((819 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt42 : (((78105926513671875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt43 : ((314159265358979323847 : Int) * ((819 * 2 ^ 494 : Nat) : Int) - (1518501527034591479684522595600240249572496744310692708921510669509039236904441407628230142190047644444760746252397730692210852054627875222397303433455 : Int) * 200000000000000000000) * (((78105926513671875 * 2 ^ 494 : Nat) : Int) : Int) = (6130299904385566908987473795137745343649193922194936688990270520201444698874374873790257115547904877040732853513256872129982666774166187109764331262380829699616137281 : Int) * 200000000000000000000 * ((819 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G039082P03AtanShifted.lo) = N3.frac (6130299904385566908987473795137745343649193922194936688990270520201444698874374873790257115547904877040732853513256872129982666774166187109764331262380829699616137281) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G039082P03AtanPositive.lo = N3.frac (6130299904381933602484941728341771230837081648180261715647521054691618840381291183443714667790146779817360828531074051626719738998292270249990686863744094193925889983) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3d21475f96e24844
  have hBridge46 : q11EdgeS005G039082P03AtanPositive.hi = N3.frac (6130299904385566908987473795137745343649193922194936688990270520201444698874374873790257115547904877040732853513256872129982666774166187109764331262380829699616137281) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_556d0e17b8064dc3
  have hInt47 : (((78105926513671875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (6130299904381933602484941728341771230837081648180261715647521054691618840381291183443714667790146779817360828531074051626719738998292270249990686863744094193925889983 : Int) * ((78105926513671875 * 2 ^ 494 : Nat) : Int) = (6130299904381933602484941728341771230837081648180261715647521054691618840381291183443714667790146779817360828531074051626719738998292270249990686863744094193925889983 : Int) * ((78105926513671875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G039082P03AtanShifted.hi) = q11EdgeS005G039082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((78105926513671875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt52 : (((78105926513671875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt53 : (6130299904385566908987473795137745343649193922194936688990270520201444698874374873790257115547904877040732853513256872129982666774166187109764331262380829699616137281 : Int) * ((78105926513671875 * 2 ^ 494 : Nat) : Int) = (6130299904385566908987473795137745343649193922194936688990270520201444698874374873790257115547904877040732853513256872129982666774166187109764331262380829699616137281 : Int) * ((78105926513671875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G039082P03AtanShifted.lo) = q11EdgeS005G039082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G039082P03AtanValue_exact : atanI q11EdgeS005G039082P03AtanArgument = q11EdgeS005G039082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G039082P03AtanArgument q11EdgeS005G039082P03AtanMagnitude q11EdgeS005G039082P03AtanPositive q11EdgeS005G039082P03AtanValue
    q11EdgeS005G039082P03AtanMagnitude_exact q11EdgeS005G039082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082P03AtanArgument = N3.frac (-2143822204386026633120227) (77748591697512500000000) := by simp only [q11EdgeS005G039082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (77748591697512500000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-2143822204386026633120227 : Int) * 1 < (0 : Int) * 77748591697512500000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G039082P03AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G039082P03AtanPositive.lo = N3.frac (6130299904381933602484941728341771230837081648180261715647521054691618840381291183443714667790146779817360828531074051626719738998292270249990686863744094193925889983) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3d21475f96e24844
  have hBridge10 : q11EdgeS005G039082P03AtanPositive.hi = N3.frac (6130299904385566908987473795137745343649193922194936688990270520201444698874374873790257115547904877040732853513256872129982666774166187109764331262380829699616137281) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_556d0e17b8064dc3
  have hBridge11 : (-q11EdgeS005G039082P03AtanPositive.hi) = N3.frac (-6130299904385566908987473795137745343649193922194936688990270520201444698874374873790257115547904877040732853513256872129982666774166187109764331262380829699616137281) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (6130299904385566908987473795137745343649193922194936688990270520201444698874374873790257115547904877040732853513256872129982666774166187109764331262380829699616137281) (((78105926513671875 * 2 ^ 494 : Nat) : Int)))
  have hInt12 : 0 < ((78105926513671875 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt13 : (-1687251028366 : Int) * ((78105926513671875 * 2 ^ 494 : Nat) : Int) ≤ (-6130299904385566908987473795137745343649193922194936688990270520201444698874374873790257115547904877040732853513256872129982666774166187109764331262380829699616137281 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 805500325254072052540648811155285789804229118718725367864029749870339378016439626989906912909015826556431705533803181632400330525832324433952497357615775810211282944 rfl
  have hInt14 : (-6130299904385566908987473795137745343649193922194936688990270520201444698874374873790257115547904877040732853513256872129982666774166187109764331262380829699616137281 : Int) * 1099511627776 < ((-1687251028366 : Int)+1) * ((78105926513671875 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3189362272728424256055488893845656717083430066972854901751047671900253519004479190007797303355046555287159320385621856104118250851256903168940712242384224189788717055 rfl
  have hBridge15 : (rdn (-q11EdgeS005G039082P03AtanPositive.hi)) = N3.frac (-1687251028366) 1099511627776 := root129_rdn_cert (-1687251028366 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G039082P03AtanPositive.lo) = N3.frac (-6130299904381933602484941728341771230837081648180261715647521054691618840381291183443714667790146779817360828531074051626719738998292270249990686863744094193925889983) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (6130299904381933602484941728341771230837081648180261715647521054691618840381291183443714667790146779817360828531074051626719738998292270249990686863744094193925889983) (((78105926513671875 * 2 ^ 494 : Nat) : Int)))
  have hInt17 : 0 < ((78105926513671875 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt18 : ((-1687251028364 : Int)-1) * ((78105926513671875 * 2 ^ 494 : Nat) : Int) < (-6130299904381933602484941728341771230837081648180261715647521054691618840381291183443714667790146779817360828531074051626719738998292270249990686863744094193925889983 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 805500474079733972423568767757366533660796384683017888311551722126829291719545077604249507159194504494011048779827382062535376579353184479920978929874092882177032191 rfl
  have hInt19 : (-6130299904381933602484941728341771230837081648180261715647521054691618840381291183443714667790146779817360828531074051626719738998292270249990686863744094193925889983 : Int) * 1099511627776 ≤ (-1687251028364 : Int) * ((78105926513671875 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3189362123902762336172568937243575973226862801008562381303525699643763605301373739393454709104867877349579977139597655673983204797736043122972230670125907117822967808 rfl
  have hBridge20 : (rup (-q11EdgeS005G039082P03AtanPositive.lo)) = N3.frac (-1687251028364) 1099511627776 := root129_rup_cert (-1687251028364 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G039082P03AtanValue.lo = N3.frac (-843625514183) (549755813888) := by simp only [q11EdgeS005G039082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G039082P03AtanValue.hi = N3.frac (-421812757091) (274877906944) := by simp only [q11EdgeS005G039082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1687251028366 : Int) * 549755813888 = (-843625514183 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G039082P03AtanPositive.hi)) = q11EdgeS005G039082P03AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1687251028364 : Int) * 274877906944 = (-421812757091 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G039082P03AtanPositive.lo)) = q11EdgeS005G039082P03AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G039082P03 : EV := ⟨⟨((510648838113 : Rat) / 549755813888), ((1021297676227 : Rat) / 1099511627776)⟩, ⟨((-559593795659 : Rat) / 2199023255552), ((-559593795657 : Rat) / 2199023255552)⟩, ⟨((-843625514183 : Rat) / 549755813888), ((-421812757091 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS005G039082P03AtU_exact : edge q11EdgeS005G039082P03U q11EdgeS005G039082Y = q11EdgeS005G039082P03 := by
  refine q11Edge082_exact q11EdgeS005G039082P03U q11EdgeS005G039082Y q11EdgeS005G039082P03LogArgument q11EdgeS005G039082P03AtanArgument q11EdgeS005G039082P03LogValue q11EdgeS005G039082P03AtanValue q11EdgeS005G039082P03
    q11EdgeS005G039082P03LogArgument_exact q11EdgeS005G039082P03AtanArgument_exact q11EdgeS005G039082P03LogValue_exact q11EdgeS005G039082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082P03U = N3.frac (-6431466613158079899360681) (8300648043289576753561250) := by simp only [q11EdgeS005G039082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G039082Y = N3.frac (186596620074030000000) (6640518434631661402849) := by simp only [q11EdgeS005G039082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (8300648043289576753561250 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-6431466613158079899360681 : Int) * 1 < (0 : Int) * 8300648043289576753561250 := by decide +kernel
  have hBridge19 : q11EdgeS005G039082P03U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (6640518434631661402849 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 6640518434631661402849 ≤ (186596620074030000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G039082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G039082P03LogValue.lo = N3.frac (-559593795659) (1099511627776) := by simp only [q11EdgeS005G039082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G039082P03LogValue.hi = N3.frac (-559593795657) (1099511627776) := by simp only [q11EdgeS005G039082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-559593795659 : Int) * (2199023255552 : Int) = (-559593795659 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P03LogValue.lo) = N3.frac (-559593795659) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-559593795657 : Int) * (2199023255552 : Int) = (-559593795657 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P03LogValue.hi) = N3.frac (-559593795657) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G039082P03AtanValue.lo = N3.frac (-843625514183) (549755813888) := by simp only [q11EdgeS005G039082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G039082P03AtanValue.hi = N3.frac (-421812757091) (274877906944) := by simp only [q11EdgeS005G039082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-559593795657 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2758617051209 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P03LogValue.hi) - (1 : Rat)) = N3.frac (-2758617051209) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (8300648043289576753561250 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (18253318083345983700084439184834560000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-6431466613158079899360681 : Int) * (-2758617051209 : Int) * (18253318083345983700084439184834560000 : Int) = (17741953463339276690946777304538113329 : Int) * 8300648043289576753561250 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G039082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P03LogValue.hi) - (1 : Rat))) = N3.frac (17741953463339276690946777304538113329) (18253318083345983700084439184834560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (6640518434631661402849 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (28520809505228099531381936226304 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (186596620074030000000 : Int) * (-843625514183 : Int) * (28520809505228099531381936226304 : Int) = (-1229825543396589517773183515625 : Int) * 6640518434631661402849 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G039082Y * q11EdgeS005G039082P03AtanValue.lo) = N3.frac (-1229825543396589517773183515625) (28520809505228099531381936226304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (18253318083345983700084439184834560000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (28520809505228099531381936226304 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (1404101391026614130775726091141120000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((17741953463339276690946777304538113329 : Int) * 28520809505228099531381936226304 + (-1229825543396589517773183515625 : Int) * 18253318083345983700084439184834560000) * (1404101391026614130775726091141120000 : Int) = (1304220393505035338428610758041393333 : Int) * 18253318083345983700084439184834560000 * 28520809505228099531381936226304 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G039082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G039082Y * q11EdgeS005G039082P03AtanValue.lo)) = N3.frac (1304220393505035338428610758041393333) (1404101391026614130775726091141120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-559593795659 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2758617051211 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P03LogValue.lo) - (1 : Rat)) = N3.frac (-2758617051211) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (8300648043289576753561250 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (18253318083345983700084439184834560000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-6431466613158079899360681 : Int) * (-2758617051211 : Int) * (18253318083345983700084439184834560000 : Int) = (17741953463352139624173093464336834691 : Int) * 8300648043289576753561250 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G039082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P03LogValue.lo) - (1 : Rat))) = N3.frac (17741953463352139624173093464336834691) (18253318083345983700084439184834560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (6640518434631661402849 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (14260404752614049765690968113152 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (186596620074030000000 : Int) * (-421812757091 : Int) * (14260404752614049765690968113152 : Int) = (-614912771697565865839427578125 : Int) * 6640518434631661402849 * 274877906944 := by decide +kernel
  have hBridge72 : (q11EdgeS005G039082Y * q11EdgeS005G039082P03AtanValue.hi) = N3.frac (-614912771697565865839427578125) (14260404752614049765690968113152) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (18253318083345983700084439184834560000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (14260404752614049765690968113152 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1404101391026614130775726091141120000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((17741953463352139624173093464336834691 : Int) * 14260404752614049765690968113152 + (-614912771697565865839427578125 : Int) * 18253318083345983700084439184834560000) * (1404101391026614130775726091141120000 : Int) = (1304220393506096562761432781872064207 : Int) * 18253318083345983700084439184834560000 * 14260404752614049765690968113152 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G039082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G039082Y * q11EdgeS005G039082P03AtanValue.hi)) = N3.frac (1304220393506096562761432781872064207) (1404101391026614130775726091141120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1404101391026614130775726091141120000 : Nat) := by decide +kernel
  have hInt79 : (1021297676226 : Int) * 1404101391026614130775726091141120000 ≤ (1304220393505035338428610758041393333 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (1304220393505035338428610758041393333 : Int) * 1099511627776 < ((1021297676226 : Int)+1) * 1404101391026614130775726091141120000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G039082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G039082Y * q11EdgeS005G039082P03AtanValue.lo))) = N3.frac (1021297676226) 1099511627776 := root129_rdn_cert (1021297676226 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1404101391026614130775726091141120000 : Nat) := by decide +kernel
  have hInt83 : ((1021297676227 : Int)-1) * 1404101391026614130775726091141120000 < (1304220393506096562761432781872064207 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (1304220393506096562761432781872064207 : Int) * 1099511627776 ≤ (1021297676227 : Int) * 1404101391026614130775726091141120000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G039082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G039082Y * q11EdgeS005G039082P03AtanValue.hi))) = N3.frac (1021297676227) 1099511627776 := root129_rup_cert (1021297676227 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G039082P03.g.lo = N3.frac (510648838113) (549755813888) := by simp only [q11EdgeS005G039082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1021297676226 : Int) * 549755813888 = (510648838113 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G039082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G039082Y * q11EdgeS005G039082P03AtanValue.lo))) = q11EdgeS005G039082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G039082P03.g.hi = N3.frac (1021297676227) (1099511627776) := by simp only [q11EdgeS005G039082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1021297676227 : Int) * 1099511627776 = (1021297676227 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G039082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G039082Y * q11EdgeS005G039082P03AtanValue.hi))) = q11EdgeS005G039082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G039082P03.l.lo = N3.frac (-559593795659) (2199023255552) := by simp only [q11EdgeS005G039082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-559593795659 : Int) * 2199023255552 = (-559593795659 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P03LogValue.lo) = q11EdgeS005G039082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G039082P03.l.hi = N3.frac (-559593795657) (2199023255552) := by simp only [q11EdgeS005G039082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-559593795657 : Int) * 2199023255552 = (-559593795657 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P03LogValue.hi) = q11EdgeS005G039082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G039082P03.a.lo = N3.frac (-843625514183) (549755813888) := by simp only [q11EdgeS005G039082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-843625514183 : Int) * 549755813888 = (-843625514183 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G039082P03AtanValue.lo = q11EdgeS005G039082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G039082P03.a.hi = N3.frac (-421812757091) (274877906944) := by simp only [q11EdgeS005G039082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-421812757091 : Int) * 274877906944 = (-421812757091 : Int) * 274877906944 := by decide +kernel
  have hBridge115 : q11EdgeS005G039082P03AtanValue.hi = q11EdgeS005G039082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G039082P03_exact : edge (q11EdgeS005G039082X - pinnedEdge 3) q11EdgeS005G039082Y = q11EdgeS005G039082P03 := by
  rw [q11EdgeS005G039082P03U_exact]
  exact q11EdgeS005G039082P03AtU_exact

end Li2Lean.P0.Q11Data
end
