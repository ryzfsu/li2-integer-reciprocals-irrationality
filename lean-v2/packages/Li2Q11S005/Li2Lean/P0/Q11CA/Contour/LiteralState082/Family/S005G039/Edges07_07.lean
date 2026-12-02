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

def q11EdgeS005G039082P07U : Rat := ((-5290895317401434138070653 : Rat) / 4150324021644788376780625)
def q11EdgeS005G039082P07LogArgument : Rat := ((28007174157600052138269220160099092596309219846409 : Rat) / 17225189484641769818644205220617643228639375390625)
def q11EdgeS005G039082P07AtanArgument : Rat := ((-5290895317401434138070653 : Rat) / 116622887546268750000000)
theorem q11EdgeS005G039082P07U_exact : q11EdgeS005G039082X - pinnedEdge 7 = q11EdgeS005G039082P07U := by
  have hBridge1 : q11EdgeS005G039082X = N3.frac (-4974246344408377713539599) (33202592173158307014245000) := by simp only [q11EdgeS005G039082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4150324021644788376780625 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-4974246344408377713539599 : Int) * 32 - (36 : Int) * 33202592173158307014245000) * (4150324021644788376780625 : Int) = (-5290895317401434138070653 : Int) * 33202592173158307014245000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G039082X - pinnedEdge 7) = N3.frac (-5290895317401434138070653) (4150324021644788376780625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G039082P07U = N3.frac (-5290895317401434138070653) (4150324021644788376780625) := by simp only [q11EdgeS005G039082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (4150324021644788376780625 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (4150324021644788376780625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-5290895317401434138070653 : Int) * 4150324021644788376780625 = (-5290895317401434138070653 : Int) * 4150324021644788376780625 := by decide +kernel
  have hBridge12 : (q11EdgeS005G039082X - pinnedEdge 7) = q11EdgeS005G039082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G039082P07LogArgument_exact : q11EdgeS005G039082P07U ^ 2 + q11EdgeS005G039082Y ^ 2 = q11EdgeS005G039082P07LogArgument := by
  have hBridge1 : q11EdgeS005G039082P07U = N3.frac (-5290895317401434138070653) (4150324021644788376780625) := by simp only [q11EdgeS005G039082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (4150324021644788376780625 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (4150324021644788376780625 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (17225189484641769818644205220617643228639375390625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-5290895317401434138070653 : Int) * (-5290895317401434138070653 : Int) * (17225189484641769818644205220617643228639375390625 : Int) = (27993573259700422491565048112872530096309219846409 : Int) * 4150324021644788376780625 * 4150324021644788376780625 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082P07U * q11EdgeS005G039082P07U) = N3.frac (27993573259700422491565048112872530096309219846409) (17225189484641769818644205220617643228639375390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P07U ^ 2) = (q11EdgeS005G039082P07U * q11EdgeS005G039082P07U) := pow_two q11EdgeS005G039082P07U
  have hBridge8 : (q11EdgeS005G039082P07U ^ 2) = N3.frac (27993573259700422491565048112872530096309219846409) (17225189484641769818644205220617643228639375390625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082Y = N3.frac (186596620074030000000) (6640518434631661402849) := by simp only [q11EdgeS005G039082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (6640518434631661402849 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (6640518434631661402849 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (44096485080682930735729165364781166665316801 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (186596620074030000000 : Int) * (186596620074030000000 : Int) * (44096485080682930735729165364781166665316801 : Int) = (34818298623051895562680440900000000000000 : Int) * 6640518434631661402849 * 6640518434631661402849 := by decide +kernel
  have hBridge14 : (q11EdgeS005G039082Y * q11EdgeS005G039082Y) = N3.frac (34818298623051895562680440900000000000000) (44096485080682930735729165364781166665316801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G039082Y ^ 2) = (q11EdgeS005G039082Y * q11EdgeS005G039082Y) := pow_two q11EdgeS005G039082Y
  have hBridge16 : (q11EdgeS005G039082Y ^ 2) = N3.frac (34818298623051895562680440900000000000000) (44096485080682930735729165364781166665316801) := hBridge15.trans hBridge14
  have hInt17 : (17225189484641769818644205220617643228639375390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (44096485080682930735729165364781166665316801 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (17225189484641769818644205220617643228639375390625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((27993573259700422491565048112872530096309219846409 : Int) * 44096485080682930735729165364781166665316801 + (34818298623051895562680440900000000000000 : Int) * 17225189484641769818644205220617643228639375390625) * (17225189484641769818644205220617643228639375390625 : Int) = (28007174157600052138269220160099092596309219846409 : Int) * 17225189484641769818644205220617643228639375390625 * 44096485080682930735729165364781166665316801 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G039082P07U ^ 2) + (q11EdgeS005G039082Y ^ 2)) = N3.frac (28007174157600052138269220160099092596309219846409) (17225189484641769818644205220617643228639375390625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G039082P07LogArgument = N3.frac (28007174157600052138269220160099092596309219846409) (17225189484641769818644205220617643228639375390625) := by simp only [q11EdgeS005G039082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (17225189484641769818644205220617643228639375390625 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (17225189484641769818644205220617643228639375390625 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (28007174157600052138269220160099092596309219846409 : Int) * 17225189484641769818644205220617643228639375390625 = (28007174157600052138269220160099092596309219846409 : Int) * 17225189484641769818644205220617643228639375390625 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G039082P07U ^ 2) + (q11EdgeS005G039082Y ^ 2)) = q11EdgeS005G039082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G039082P07AtanArgument_exact : q11EdgeS005G039082P07U / q11EdgeS005G039082Y = q11EdgeS005G039082P07AtanArgument := by
  have hBridge1 : q11EdgeS005G039082P07U = N3.frac (-5290895317401434138070653) (4150324021644788376780625) := by simp only [q11EdgeS005G039082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082Y = N3.frac (186596620074030000000) (6640518434631661402849) := by simp only [q11EdgeS005G039082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (4150324021644788376780625 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6640518434631661402849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (116622887546268750000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (186596620074030000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-5290895317401434138070653 : Int) * 6640518434631661402849 * (116622887546268750000000 : Int) = (-5290895317401434138070653 : Int) * 4150324021644788376780625 * (186596620074030000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082P07U / q11EdgeS005G039082Y) = N3.frac (-5290895317401434138070653) (116622887546268750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G039082P07AtanArgument = N3.frac (-5290895317401434138070653) (116622887546268750000000) := by simp only [q11EdgeS005G039082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (116622887546268750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (116622887546268750000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-5290895317401434138070653 : Int) * 116622887546268750000000 = (-5290895317401434138070653 : Int) * 116622887546268750000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G039082P07U / q11EdgeS005G039082Y) = q11EdgeS005G039082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G039082P07LogK : Int := 1
def q11EdgeS005G039082P07LogDown : Rat := ((893871550001 : Rat) / 1099511627776)
def q11EdgeS005G039082P07LogUp : Rat := ((446935775001 : Rat) / 549755813888)
def q11EdgeS005G039082P07LogY : Rat := ((-205640077775 : Rat) / 1993383177777)
theorem q11EdgeS005G039082P07LogK_exact : logRed q11EdgeS005G039082P07LogArgument = q11EdgeS005G039082P07LogK := by
  have hBridge1 : q11EdgeS005G039082P07LogArgument = N3.frac (28007174157600052138269220160099092596309219846409) (17225189484641769818644205220617643228639375390625) := by simp only [q11EdgeS005G039082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (17225189484641769818644205220617643228639375390625 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (5607377726076704206940998068198664088608147162614 : Int) * 28007174157600052138269220160099092596309219846409 + (-9117275875641474689379214285478423094407902958981 : Int) * 17225189484641769818644205220617643228639375390625 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G039082P07LogArgument.num = (28007174157600052138269220160099092596309219846409 : Int) ∧ q11EdgeS005G039082P07LogArgument.den = (17225189484641769818644205220617643228639375390625 : Nat) := N3.canonical hInt2 (5607377726076704206940998068198664088608147162614) (-9117275875641474689379214285478423094407902958981) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 164 ≤ 28007174157600052138269220160099092596309219846409 := by decide +kernel
  have hInt6 : (28007174157600052138269220160099092596309219846409 : Nat) < 2 ^ (164 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 28007174157600052138269220160099092596309219846409 = 164 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 163 ≤ 17225189484641769818644205220617643228639375390625 := by decide +kernel
  have hInt9 : (17225189484641769818644205220617643228639375390625 : Nat) < 2 ^ (163 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 17225189484641769818644205220617643228639375390625 = 163 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (17225189484641769818644205220617643228639375390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (34450378969283539637288410441235286457278750781250 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (28007174157600052138269220160099092596309219846409 : Int) * 1 * (34450378969283539637288410441235286457278750781250 : Int) = (28007174157600052138269220160099092596309219846409 : Int) * 17225189484641769818644205220617643228639375390625 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G039082P07LogArgument / pow2z (1 : Int)) = N3.frac (28007174157600052138269220160099092596309219846409) (34450378969283539637288410441235286457278750781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (34450378969283539637288410441235286457278750781250 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (28007174157600052138269220160099092596309219846409 : Int) * 3 ≤ (4 : Int) * 34450378969283539637288410441235286457278750781250 := by decide +kernel
  have hBridge42 : (q11EdgeS005G039082P07LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (34450378969283539637288410441235286457278750781250 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 34450378969283539637288410441235286457278750781250 ≤ (28007174157600052138269220160099092596309219846409 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G039082P07LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (164 : Int) - 163 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G039082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G039082P07LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 28007174157600052138269220160099092596309219846409 : Int) - (Nat.log2 17225189484641769818644205220617643228639375390625 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G039082P07LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G039082P07LogDown_exact : rdn (q11EdgeS005G039082P07LogArgument / pow2z q11EdgeS005G039082P07LogK) = q11EdgeS005G039082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G039082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G039082P07LogK]
  have hBridge8 : pow2z q11EdgeS005G039082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082P07LogArgument = N3.frac (28007174157600052138269220160099092596309219846409) (17225189484641769818644205220617643228639375390625) := by simp only [q11EdgeS005G039082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (17225189484641769818644205220617643228639375390625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (34450378969283539637288410441235286457278750781250 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (28007174157600052138269220160099092596309219846409 : Int) * 1 * (34450378969283539637288410441235286457278750781250 : Int) = (28007174157600052138269220160099092596309219846409 : Int) * 17225189484641769818644205220617643228639375390625 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082P07LogArgument / pow2z q11EdgeS005G039082P07LogK) = N3.frac (28007174157600052138269220160099092596309219846409) (34450378969283539637288410441235286457278750781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (34450378969283539637288410441235286457278750781250 : Nat) := by decide +kernel
  have hInt17 : (893871550001 : Int) * 34450378969283539637288410441235286457278750781250 ≤ (28007174157600052138269220160099092596309219846409 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (28007174157600052138269220160099092596309219846409 : Int) * 1099511627776 < ((893871550001 : Int)+1) * 34450378969283539637288410441235286457278750781250 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G039082P07LogArgument / pow2z q11EdgeS005G039082P07LogK)) = N3.frac (893871550001) 1099511627776 := root129_rdn_cert (893871550001 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G039082P07LogDown = N3.frac (893871550001) (1099511627776) := by simp only [q11EdgeS005G039082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (893871550001 : Int) * 1099511627776 = (893871550001 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G039082P07LogArgument / pow2z q11EdgeS005G039082P07LogK)) = q11EdgeS005G039082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G039082P07LogUp_exact : rup (q11EdgeS005G039082P07LogArgument / pow2z q11EdgeS005G039082P07LogK) = q11EdgeS005G039082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G039082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G039082P07LogK]
  have hBridge8 : pow2z q11EdgeS005G039082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082P07LogArgument = N3.frac (28007174157600052138269220160099092596309219846409) (17225189484641769818644205220617643228639375390625) := by simp only [q11EdgeS005G039082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (17225189484641769818644205220617643228639375390625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (34450378969283539637288410441235286457278750781250 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (28007174157600052138269220160099092596309219846409 : Int) * 1 * (34450378969283539637288410441235286457278750781250 : Int) = (28007174157600052138269220160099092596309219846409 : Int) * 17225189484641769818644205220617643228639375390625 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082P07LogArgument / pow2z q11EdgeS005G039082P07LogK) = N3.frac (28007174157600052138269220160099092596309219846409) (34450378969283539637288410441235286457278750781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (34450378969283539637288410441235286457278750781250 : Nat) := by decide +kernel
  have hInt17 : ((893871550002 : Int)-1) * 34450378969283539637288410441235286457278750781250 < (28007174157600052138269220160099092596309219846409 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (28007174157600052138269220160099092596309219846409 : Int) * 1099511627776 ≤ (893871550002 : Int) * 34450378969283539637288410441235286457278750781250 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G039082P07LogArgument / pow2z q11EdgeS005G039082P07LogK)) = N3.frac (893871550002) 1099511627776 := root129_rup_cert (893871550002 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G039082P07LogUp = N3.frac (446935775001) (549755813888) := by simp only [q11EdgeS005G039082P07LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (893871550002 : Int) * 549755813888 = (446935775001 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G039082P07LogArgument / pow2z q11EdgeS005G039082P07LogK)) = q11EdgeS005G039082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G039082P07LogY_exact : logCoordinate q11EdgeS005G039082P07LogDown = q11EdgeS005G039082P07LogY := by
  have hBridge1 : q11EdgeS005G039082P07LogDown = N3.frac (893871550001) (1099511627776) := by simp only [q11EdgeS005G039082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((893871550001 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-205640077775 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G039082P07LogDown - (1 : Rat)) = N3.frac (-205640077775) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((893871550001 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1993383177777 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G039082P07LogDown + (1 : Rat)) = N3.frac (1993383177777) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1993383177777 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1993383177777 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-205640077775 : Int) * 1099511627776 * (1993383177777 : Int) = (-205640077775 : Int) * 1099511627776 * (1993383177777 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G039082P07LogDown - (1 : Rat)) / (q11EdgeS005G039082P07LogDown + (1 : Rat))) = N3.frac (-205640077775) (1993383177777) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G039082P07LogDown = ((q11EdgeS005G039082P07LogDown - (1 : Rat)) / (q11EdgeS005G039082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G039082P07LogDown = N3.frac (-205640077775) (1993383177777) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G039082P07LogY = N3.frac (-205640077775) (1993383177777) := by simp only [q11EdgeS005G039082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1993383177777 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1993383177777 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-205640077775 : Int) * 1993383177777 = (-205640077775 : Int) * 1993383177777 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G039082P07LogDown = q11EdgeS005G039082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G039082P07LogH0 : Rat := ((6959110073899190130862543825974151433303565975975376317614912228429659937107159722358030954999341959041189529068716706515668 : Rat) / 6934352730219564517116607305292621626471917189155435449378978264267839036819954663474935638767874246127620012349542552597543)
def q11EdgeS005G039082P07LogH1 : Rat := ((585448269534193831373172044847784086560640035586673436890897771262314038098450365396037074545731789 : Rat) / 1745116204925202546230701437146785376822607605957778371786520685216691851505887405668164426091167367)
def q11EdgeS005G039082P07LogH2 : Rat := ((442546575087318383008572179710361806329446845429455737866256537872039030048 : Rat) / 2195901107987127974085844354434719528996756831016535960152878305966897322115)
def q11EdgeS005G039082P07LogH3 : Rat := ((15921141224210128126958436973525587633497088351941 : Rat) / 110525171044773406510315429095737574508711112886087)
def q11EdgeS005G039082P07LogH4 : Rat := ((445352848506802132260956 : Rat) / 3973576493444330786661729)
def q11EdgeS005G039082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G039082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G039082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G039082P07LogP1 : Rat := ((42287841587308048950625 : Rat) / 3973576493444330786661729)
def q11EdgeS005G039082P07LogP2 : Rat := ((1788261546113260129019238063439731163687890625 : Rat) / 15789310149253343787187918442248224929815873269441)
def q11EdgeS005G039082P07LogP3 : Rat := ((75621720978712111988811950732322036167780351823088586687051025390625 : Rat) / 62740031656775084973881267269563415114193052314758170290082237313339923489)
def q11EdgeS005G039082P07LogP4 : Rat := ((3197879357307387582853032102963013909295931074816944836704326650680025208569287261962890625 : Rat) / 249302314989314649461528776735255053831801086565396910255217240745241693072269629381166346584452481)
def q11EdgeS005G039082P07LogP5 : Rat := ((135231415677137280348743749243183437299301113383475498778049836782374471653283857355532005121259269809722900390625 : Rat) / 990621818602794931016658186470374518067416741307919349911282609181119862402850666210705091252553463732517144621363221799649)
def q11EdgeS005G039082P07LogP6 : Rat := ((5718644683782187544730559095467689282086383384367567667845657341258234172991652730683625071769908549385059688028369302809238433837890625 : Rat) / 3936311572293139813931402040072347223893329232897931344668454296901441260162382837956730886142568573024650639963683071388171252377837438092373933121)
theorem q11EdgeS005G039082P07LogH6_exact : hsum (q11EdgeS005G039082P07LogY ^ 2) 6 0 = q11EdgeS005G039082P07LogH6 := by
  have hBridge1 : q11EdgeS005G039082P07LogY = N3.frac (-205640077775) (1993383177777) := by simp only [q11EdgeS005G039082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1993383177777 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1993383177777 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3973576493444330786661729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-205640077775 : Int) * (-205640077775 : Int) * (3973576493444330786661729 : Int) = (42287841587308048950625 : Int) * 1993383177777 * 1993383177777 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082P07LogY * q11EdgeS005G039082P07LogY) = N3.frac (42287841587308048950625) (3973576493444330786661729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P07LogY ^ 2) = (q11EdgeS005G039082P07LogY * q11EdgeS005G039082P07LogY) := pow_two q11EdgeS005G039082P07LogY
  have hBridge8 : (q11EdgeS005G039082P07LogY ^ 2) = N3.frac (42287841587308048950625) (3973576493444330786661729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082P07LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G039082P07LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G039082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G039082P07LogH5_exact : hsum (q11EdgeS005G039082P07LogY ^ 2) 5 1 = q11EdgeS005G039082P07LogH5 := by
  have hBridge1 : q11EdgeS005G039082P07LogY = N3.frac (-205640077775) (1993383177777) := by simp only [q11EdgeS005G039082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1993383177777 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1993383177777 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3973576493444330786661729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-205640077775 : Int) * (-205640077775 : Int) * (3973576493444330786661729 : Int) = (42287841587308048950625 : Int) * 1993383177777 * 1993383177777 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082P07LogY * q11EdgeS005G039082P07LogY) = N3.frac (42287841587308048950625) (3973576493444330786661729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P07LogY ^ 2) = (q11EdgeS005G039082P07LogY * q11EdgeS005G039082P07LogY) := pow_two q11EdgeS005G039082P07LogY
  have hBridge8 : (q11EdgeS005G039082P07LogY ^ 2) = N3.frac (42287841587308048950625) (3973576493444330786661729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082P07LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G039082P07LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G039082P07LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G039082P07LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3973576493444330786661729 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (42287841587308048950625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3973576493444330786661729 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G039082P07LogY ^ 2) * q11EdgeS005G039082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G039082P07LogY ^ 2) * q11EdgeS005G039082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G039082P07LogY ^ 2) * q11EdgeS005G039082P07LogH6)) = q11EdgeS005G039082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G039082P07LogY ^ 2) 5 0 q11EdgeS005G039082P07LogH6 q11EdgeS005G039082P07LogH5 q11EdgeS005G039082P07LogH6_exact hBridge32
theorem q11EdgeS005G039082P07LogH4_exact : hsum (q11EdgeS005G039082P07LogY ^ 2) 4 2 = q11EdgeS005G039082P07LogH4 := by
  have hBridge1 : q11EdgeS005G039082P07LogY = N3.frac (-205640077775) (1993383177777) := by simp only [q11EdgeS005G039082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1993383177777 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1993383177777 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3973576493444330786661729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-205640077775 : Int) * (-205640077775 : Int) * (3973576493444330786661729 : Int) = (42287841587308048950625 : Int) * 1993383177777 * 1993383177777 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082P07LogY * q11EdgeS005G039082P07LogY) = N3.frac (42287841587308048950625) (3973576493444330786661729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P07LogY ^ 2) = (q11EdgeS005G039082P07LogY * q11EdgeS005G039082P07LogY) := pow_two q11EdgeS005G039082P07LogY
  have hBridge8 : (q11EdgeS005G039082P07LogY ^ 2) = N3.frac (42287841587308048950625) (3973576493444330786661729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082P07LogH4 = N3.frac (445352848506802132260956) (3973576493444330786661729) := by simp only [q11EdgeS005G039082P07LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G039082P07LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G039082P07LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3973576493444330786661729 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3973576493444330786661729 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (42287841587308048950625 : Int) * (1 : Int) * (3973576493444330786661729 : Int) = (3844349235209822631875 : Int) * 3973576493444330786661729 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G039082P07LogY ^ 2) * q11EdgeS005G039082P07LogH5) = N3.frac (3844349235209822631875) (3973576493444330786661729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3973576493444330786661729 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3973576493444330786661729 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3973576493444330786661729 + (3844349235209822631875 : Int) * 9) * (3973576493444330786661729 : Int) = (445352848506802132260956 : Int) * 9 * 3973576493444330786661729 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G039082P07LogY ^ 2) * q11EdgeS005G039082P07LogH5)) = N3.frac (445352848506802132260956) (3973576493444330786661729) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3973576493444330786661729 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3973576493444330786661729 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (445352848506802132260956 : Int) * 3973576493444330786661729 = (445352848506802132260956 : Int) * 3973576493444330786661729 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G039082P07LogY ^ 2) * q11EdgeS005G039082P07LogH5)) = q11EdgeS005G039082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G039082P07LogY ^ 2) 4 1 q11EdgeS005G039082P07LogH5 q11EdgeS005G039082P07LogH4 q11EdgeS005G039082P07LogH5_exact hBridge32
theorem q11EdgeS005G039082P07LogH3_exact : hsum (q11EdgeS005G039082P07LogY ^ 2) 3 3 = q11EdgeS005G039082P07LogH3 := by
  have hBridge1 : q11EdgeS005G039082P07LogY = N3.frac (-205640077775) (1993383177777) := by simp only [q11EdgeS005G039082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1993383177777 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1993383177777 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3973576493444330786661729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-205640077775 : Int) * (-205640077775 : Int) * (3973576493444330786661729 : Int) = (42287841587308048950625 : Int) * 1993383177777 * 1993383177777 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082P07LogY * q11EdgeS005G039082P07LogY) = N3.frac (42287841587308048950625) (3973576493444330786661729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P07LogY ^ 2) = (q11EdgeS005G039082P07LogY * q11EdgeS005G039082P07LogY) := pow_two q11EdgeS005G039082P07LogY
  have hBridge8 : (q11EdgeS005G039082P07LogY ^ 2) = N3.frac (42287841587308048950625) (3973576493444330786661729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082P07LogH3 = N3.frac (15921141224210128126958436973525587633497088351941) (110525171044773406510315429095737574508711112886087) := by simp only [q11EdgeS005G039082P07LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G039082P07LogH4 = N3.frac (445352848506802132260956) (3973576493444330786661729) := by simp only [q11EdgeS005G039082P07LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3973576493444330786661729 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3973576493444330786661729 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (15789310149253343787187918442248224929815873269441 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (42287841587308048950625 : Int) * (445352848506802132260956 : Int) * (15789310149253343787187918442248224929815873269441 : Int) = (18833010708112048538645504468194671954459297500 : Int) * 3973576493444330786661729 * 3973576493444330786661729 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G039082P07LogY ^ 2) * q11EdgeS005G039082P07LogH4) = N3.frac (18833010708112048538645504468194671954459297500) (15789310149253343787187918442248224929815873269441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (15789310149253343787187918442248224929815873269441 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (110525171044773406510315429095737574508711112886087 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 15789310149253343787187918442248224929815873269441 + (18833010708112048538645504468194671954459297500 : Int) * 7) * (110525171044773406510315429095737574508711112886087 : Int) = (15921141224210128126958436973525587633497088351941 : Int) * 7 * 15789310149253343787187918442248224929815873269441 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G039082P07LogY ^ 2) * q11EdgeS005G039082P07LogH4)) = N3.frac (15921141224210128126958436973525587633497088351941) (110525171044773406510315429095737574508711112886087) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (110525171044773406510315429095737574508711112886087 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (110525171044773406510315429095737574508711112886087 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (15921141224210128126958436973525587633497088351941 : Int) * 110525171044773406510315429095737574508711112886087 = (15921141224210128126958436973525587633497088351941 : Int) * 110525171044773406510315429095737574508711112886087 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G039082P07LogY ^ 2) * q11EdgeS005G039082P07LogH4)) = q11EdgeS005G039082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G039082P07LogY ^ 2) 3 2 q11EdgeS005G039082P07LogH4 q11EdgeS005G039082P07LogH3 q11EdgeS005G039082P07LogH4_exact hBridge32
theorem q11EdgeS005G039082P07LogH2_exact : hsum (q11EdgeS005G039082P07LogY ^ 2) 2 4 = q11EdgeS005G039082P07LogH2 := by
  have hBridge1 : q11EdgeS005G039082P07LogY = N3.frac (-205640077775) (1993383177777) := by simp only [q11EdgeS005G039082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1993383177777 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1993383177777 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3973576493444330786661729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-205640077775 : Int) * (-205640077775 : Int) * (3973576493444330786661729 : Int) = (42287841587308048950625 : Int) * 1993383177777 * 1993383177777 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082P07LogY * q11EdgeS005G039082P07LogY) = N3.frac (42287841587308048950625) (3973576493444330786661729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P07LogY ^ 2) = (q11EdgeS005G039082P07LogY * q11EdgeS005G039082P07LogY) := pow_two q11EdgeS005G039082P07LogY
  have hBridge8 : (q11EdgeS005G039082P07LogY ^ 2) = N3.frac (42287841587308048950625) (3973576493444330786661729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082P07LogH2 = N3.frac (442546575087318383008572179710361806329446845429455737866256537872039030048) (2195901107987127974085844354434719528996756831016535960152878305966897322115) := by simp only [q11EdgeS005G039082P07LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G039082P07LogH3 = N3.frac (15921141224210128126958436973525587633497088351941) (110525171044773406510315429095737574508711112886087) := by simp only [q11EdgeS005G039082P07LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3973576493444330786661729 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (110525171044773406510315429095737574508711112886087 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (439180221597425594817168870886943905799351366203307192030575661193379464423 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (42287841587308048950625 : Int) * (15921141224210128126958436973525587633497088351941 : Int) * (439180221597425594817168870886943905799351366203307192030575661193379464423 : Int) = (673270697978557638280661764683580106019095845229709167136175335731913125 : Int) * 3973576493444330786661729 * 110525171044773406510315429095737574508711112886087 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G039082P07LogY ^ 2) * q11EdgeS005G039082P07LogH3) = N3.frac (673270697978557638280661764683580106019095845229709167136175335731913125) (439180221597425594817168870886943905799351366203307192030575661193379464423) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (439180221597425594817168870886943905799351366203307192030575661193379464423 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2195901107987127974085844354434719528996756831016535960152878305966897322115 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 439180221597425594817168870886943905799351366203307192030575661193379464423 + (673270697978557638280661764683580106019095845229709167136175335731913125 : Int) * 5) * (2195901107987127974085844354434719528996756831016535960152878305966897322115 : Int) = (442546575087318383008572179710361806329446845429455737866256537872039030048 : Int) * 5 * 439180221597425594817168870886943905799351366203307192030575661193379464423 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G039082P07LogY ^ 2) * q11EdgeS005G039082P07LogH3)) = N3.frac (442546575087318383008572179710361806329446845429455737866256537872039030048) (2195901107987127974085844354434719528996756831016535960152878305966897322115) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2195901107987127974085844354434719528996756831016535960152878305966897322115 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2195901107987127974085844354434719528996756831016535960152878305966897322115 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (442546575087318383008572179710361806329446845429455737866256537872039030048 : Int) * 2195901107987127974085844354434719528996756831016535960152878305966897322115 = (442546575087318383008572179710361806329446845429455737866256537872039030048 : Int) * 2195901107987127974085844354434719528996756831016535960152878305966897322115 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G039082P07LogY ^ 2) * q11EdgeS005G039082P07LogH3)) = q11EdgeS005G039082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G039082P07LogY ^ 2) 2 3 q11EdgeS005G039082P07LogH3 q11EdgeS005G039082P07LogH2 q11EdgeS005G039082P07LogH3_exact hBridge32
theorem q11EdgeS005G039082P07LogH1_exact : hsum (q11EdgeS005G039082P07LogY ^ 2) 1 5 = q11EdgeS005G039082P07LogH1 := by
  have hBridge1 : q11EdgeS005G039082P07LogY = N3.frac (-205640077775) (1993383177777) := by simp only [q11EdgeS005G039082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1993383177777 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1993383177777 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3973576493444330786661729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-205640077775 : Int) * (-205640077775 : Int) * (3973576493444330786661729 : Int) = (42287841587308048950625 : Int) * 1993383177777 * 1993383177777 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082P07LogY * q11EdgeS005G039082P07LogY) = N3.frac (42287841587308048950625) (3973576493444330786661729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P07LogY ^ 2) = (q11EdgeS005G039082P07LogY * q11EdgeS005G039082P07LogY) := pow_two q11EdgeS005G039082P07LogY
  have hBridge8 : (q11EdgeS005G039082P07LogY ^ 2) = N3.frac (42287841587308048950625) (3973576493444330786661729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082P07LogH1 = N3.frac (585448269534193831373172044847784086560640035586673436890897771262314038098450365396037074545731789) (1745116204925202546230701437146785376822607605957778371786520685216691851505887405668164426091167367) := by simp only [q11EdgeS005G039082P07LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G039082P07LogH2 = N3.frac (442546575087318383008572179710361806329446845429455737866256537872039030048) (2195901107987127974085844354434719528996756831016535960152878305966897322115) := by simp only [q11EdgeS005G039082P07LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3973576493444330786661729 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2195901107987127974085844354434719528996756831016535960152878305966897322115 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1745116204925202546230701437146785376822607605957778371786520685216691851505887405668164426091167367 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (42287841587308048950625 : Int) * (442546575087318383008572179710361806329446845429455737866256537872039030048 : Int) * (1745116204925202546230701437146785376822607605957778371786520685216691851505887405668164426091167367 : Int) = (3742867892459649296271565798855627619770833600747312962057542856750087596487896839982265848676000 : Int) * 3973576493444330786661729 * 2195901107987127974085844354434719528996756831016535960152878305966897322115 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G039082P07LogY ^ 2) * q11EdgeS005G039082P07LogH2) = N3.frac (3742867892459649296271565798855627619770833600747312962057542856750087596487896839982265848676000) (1745116204925202546230701437146785376822607605957778371786520685216691851505887405668164426091167367) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1745116204925202546230701437146785376822607605957778371786520685216691851505887405668164426091167367 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1745116204925202546230701437146785376822607605957778371786520685216691851505887405668164426091167367 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1745116204925202546230701437146785376822607605957778371786520685216691851505887405668164426091167367 + (3742867892459649296271565798855627619770833600747312962057542856750087596487896839982265848676000 : Int) * 3) * (1745116204925202546230701437146785376822607605957778371786520685216691851505887405668164426091167367 : Int) = (585448269534193831373172044847784086560640035586673436890897771262314038098450365396037074545731789 : Int) * 3 * 1745116204925202546230701437146785376822607605957778371786520685216691851505887405668164426091167367 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G039082P07LogY ^ 2) * q11EdgeS005G039082P07LogH2)) = N3.frac (585448269534193831373172044847784086560640035586673436890897771262314038098450365396037074545731789) (1745116204925202546230701437146785376822607605957778371786520685216691851505887405668164426091167367) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1745116204925202546230701437146785376822607605957778371786520685216691851505887405668164426091167367 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1745116204925202546230701437146785376822607605957778371786520685216691851505887405668164426091167367 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (585448269534193831373172044847784086560640035586673436890897771262314038098450365396037074545731789 : Int) * 1745116204925202546230701437146785376822607605957778371786520685216691851505887405668164426091167367 = (585448269534193831373172044847784086560640035586673436890897771262314038098450365396037074545731789 : Int) * 1745116204925202546230701437146785376822607605957778371786520685216691851505887405668164426091167367 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G039082P07LogY ^ 2) * q11EdgeS005G039082P07LogH2)) = q11EdgeS005G039082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G039082P07LogY ^ 2) 1 4 q11EdgeS005G039082P07LogH2 q11EdgeS005G039082P07LogH1 q11EdgeS005G039082P07LogH2_exact hBridge32
theorem q11EdgeS005G039082P07LogH0_exact : hsum (q11EdgeS005G039082P07LogY ^ 2) 0 6 = q11EdgeS005G039082P07LogH0 := by
  have hBridge1 : q11EdgeS005G039082P07LogY = N3.frac (-205640077775) (1993383177777) := by simp only [q11EdgeS005G039082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1993383177777 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1993383177777 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3973576493444330786661729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-205640077775 : Int) * (-205640077775 : Int) * (3973576493444330786661729 : Int) = (42287841587308048950625 : Int) * 1993383177777 * 1993383177777 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082P07LogY * q11EdgeS005G039082P07LogY) = N3.frac (42287841587308048950625) (3973576493444330786661729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P07LogY ^ 2) = (q11EdgeS005G039082P07LogY * q11EdgeS005G039082P07LogY) := pow_two q11EdgeS005G039082P07LogY
  have hBridge8 : (q11EdgeS005G039082P07LogY ^ 2) = N3.frac (42287841587308048950625) (3973576493444330786661729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082P07LogH0 = N3.frac (6959110073899190130862543825974151433303565975975376317614912228429659937107159722358030954999341959041189529068716706515668) (6934352730219564517116607305292621626471917189155435449378978264267839036819954663474935638767874246127620012349542552597543) := by simp only [q11EdgeS005G039082P07LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G039082P07LogH1 = N3.frac (585448269534193831373172044847784086560640035586673436890897771262314038098450365396037074545731789) (1745116204925202546230701437146785376822607605957778371786520685216691851505887405668164426091167367) := by simp only [q11EdgeS005G039082P07LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3973576493444330786661729 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1745116204925202546230701437146785376822607605957778371786520685216691851505887405668164426091167367 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (6934352730219564517116607305292621626471917189155435449378978264267839036819954663474935638767874246127620012349542552597543 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (42287841587308048950625 : Int) * (585448269534193831373172044847784086560640035586673436890897771262314038098450365396037074545731789 : Int) * (6934352730219564517116607305292621626471917189155435449378978264267839036819954663474935638767874246127620012349542552597543 : Int) = (24757343679625613745936520681529806831648786819940868235933964161820900287205058883095316231467712913569516719174153918125 : Int) * 3973576493444330786661729 * 1745116204925202546230701437146785376822607605957778371786520685216691851505887405668164426091167367 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G039082P07LogY ^ 2) * q11EdgeS005G039082P07LogH1) = N3.frac (24757343679625613745936520681529806831648786819940868235933964161820900287205058883095316231467712913569516719174153918125) (6934352730219564517116607305292621626471917189155435449378978264267839036819954663474935638767874246127620012349542552597543) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (6934352730219564517116607305292621626471917189155435449378978264267839036819954663474935638767874246127620012349542552597543 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (6934352730219564517116607305292621626471917189155435449378978264267839036819954663474935638767874246127620012349542552597543 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 6934352730219564517116607305292621626471917189155435449378978264267839036819954663474935638767874246127620012349542552597543 + (24757343679625613745936520681529806831648786819940868235933964161820900287205058883095316231467712913569516719174153918125 : Int) * 1) * (6934352730219564517116607305292621626471917189155435449378978264267839036819954663474935638767874246127620012349542552597543 : Int) = (6959110073899190130862543825974151433303565975975376317614912228429659937107159722358030954999341959041189529068716706515668 : Int) * 1 * 6934352730219564517116607305292621626471917189155435449378978264267839036819954663474935638767874246127620012349542552597543 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G039082P07LogY ^ 2) * q11EdgeS005G039082P07LogH1)) = N3.frac (6959110073899190130862543825974151433303565975975376317614912228429659937107159722358030954999341959041189529068716706515668) (6934352730219564517116607305292621626471917189155435449378978264267839036819954663474935638767874246127620012349542552597543) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6934352730219564517116607305292621626471917189155435449378978264267839036819954663474935638767874246127620012349542552597543 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (6934352730219564517116607305292621626471917189155435449378978264267839036819954663474935638767874246127620012349542552597543 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (6959110073899190130862543825974151433303565975975376317614912228429659937107159722358030954999341959041189529068716706515668 : Int) * 6934352730219564517116607305292621626471917189155435449378978264267839036819954663474935638767874246127620012349542552597543 = (6959110073899190130862543825974151433303565975975376317614912228429659937107159722358030954999341959041189529068716706515668 : Int) * 6934352730219564517116607305292621626471917189155435449378978264267839036819954663474935638767874246127620012349542552597543 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G039082P07LogY ^ 2) * q11EdgeS005G039082P07LogH1)) = q11EdgeS005G039082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G039082P07LogY ^ 2) 0 5 q11EdgeS005G039082P07LogH1 q11EdgeS005G039082P07LogH0 q11EdgeS005G039082P07LogH1_exact hBridge32
theorem q11EdgeS005G039082P07LogP0_exact : (q11EdgeS005G039082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G039082P07LogP0 := by
  have hBridge1 : q11EdgeS005G039082P07LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G039082P07LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G039082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G039082P07LogP1_exact : (q11EdgeS005G039082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G039082P07LogP1 := by
  have hBridge1 : q11EdgeS005G039082P07LogP1 = N3.frac (42287841587308048950625) (3973576493444330786661729) := by simp only [q11EdgeS005G039082P07LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082P07LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G039082P07LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082P07LogY = N3.frac (-205640077775) (1993383177777) := by simp only [q11EdgeS005G039082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1993383177777 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1993383177777 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3973576493444330786661729 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-205640077775 : Int) * (-205640077775 : Int) * (3973576493444330786661729 : Int) = (42287841587308048950625 : Int) * 1993383177777 * 1993383177777 := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082P07LogY * q11EdgeS005G039082P07LogY) = N3.frac (42287841587308048950625) (3973576493444330786661729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P07LogY ^ 2) = (q11EdgeS005G039082P07LogY * q11EdgeS005G039082P07LogY) := pow_two q11EdgeS005G039082P07LogY
  have hBridge10 : (q11EdgeS005G039082P07LogY ^ 2) = N3.frac (42287841587308048950625) (3973576493444330786661729) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3973576493444330786661729 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3973576493444330786661729 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (42287841587308048950625 : Int) * (3973576493444330786661729 : Int) = (42287841587308048950625 : Int) * 1 * 3973576493444330786661729 := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082P07LogP0 * (q11EdgeS005G039082P07LogY ^ 2)) = N3.frac (42287841587308048950625) (3973576493444330786661729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3973576493444330786661729 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3973576493444330786661729 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (42287841587308048950625 : Int) * 3973576493444330786661729 = (42287841587308048950625 : Int) * 3973576493444330786661729 := by decide +kernel
  have hBridge19 : (q11EdgeS005G039082P07LogP0 * (q11EdgeS005G039082P07LogY ^ 2)) = q11EdgeS005G039082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P07LogY ^ 2) 0 q11EdgeS005G039082P07LogP0 q11EdgeS005G039082P07LogP1 q11EdgeS005G039082P07LogP0_exact hBridge19
theorem q11EdgeS005G039082P07LogP2_exact : (q11EdgeS005G039082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G039082P07LogP2 := by
  have hBridge1 : q11EdgeS005G039082P07LogP2 = N3.frac (1788261546113260129019238063439731163687890625) (15789310149253343787187918442248224929815873269441) := by simp only [q11EdgeS005G039082P07LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082P07LogP1 = N3.frac (42287841587308048950625) (3973576493444330786661729) := by simp only [q11EdgeS005G039082P07LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082P07LogY = N3.frac (-205640077775) (1993383177777) := by simp only [q11EdgeS005G039082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1993383177777 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1993383177777 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3973576493444330786661729 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-205640077775 : Int) * (-205640077775 : Int) * (3973576493444330786661729 : Int) = (42287841587308048950625 : Int) * 1993383177777 * 1993383177777 := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082P07LogY * q11EdgeS005G039082P07LogY) = N3.frac (42287841587308048950625) (3973576493444330786661729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P07LogY ^ 2) = (q11EdgeS005G039082P07LogY * q11EdgeS005G039082P07LogY) := pow_two q11EdgeS005G039082P07LogY
  have hBridge10 : (q11EdgeS005G039082P07LogY ^ 2) = N3.frac (42287841587308048950625) (3973576493444330786661729) := hBridge9.trans hBridge8
  have hInt11 : (3973576493444330786661729 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3973576493444330786661729 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (15789310149253343787187918442248224929815873269441 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (42287841587308048950625 : Int) * (42287841587308048950625 : Int) * (15789310149253343787187918442248224929815873269441 : Int) = (1788261546113260129019238063439731163687890625 : Int) * 3973576493444330786661729 * 3973576493444330786661729 := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082P07LogP1 * (q11EdgeS005G039082P07LogY ^ 2)) = N3.frac (1788261546113260129019238063439731163687890625) (15789310149253343787187918442248224929815873269441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15789310149253343787187918442248224929815873269441 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (15789310149253343787187918442248224929815873269441 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1788261546113260129019238063439731163687890625 : Int) * 15789310149253343787187918442248224929815873269441 = (1788261546113260129019238063439731163687890625 : Int) * 15789310149253343787187918442248224929815873269441 := by decide +kernel
  have hBridge19 : (q11EdgeS005G039082P07LogP1 * (q11EdgeS005G039082P07LogY ^ 2)) = q11EdgeS005G039082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P07LogY ^ 2) 1 q11EdgeS005G039082P07LogP1 q11EdgeS005G039082P07LogP2 q11EdgeS005G039082P07LogP1_exact hBridge19
theorem q11EdgeS005G039082P07LogP3_exact : (q11EdgeS005G039082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G039082P07LogP3 := by
  have hBridge1 : q11EdgeS005G039082P07LogP3 = N3.frac (75621720978712111988811950732322036167780351823088586687051025390625) (62740031656775084973881267269563415114193052314758170290082237313339923489) := by simp only [q11EdgeS005G039082P07LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082P07LogP2 = N3.frac (1788261546113260129019238063439731163687890625) (15789310149253343787187918442248224929815873269441) := by simp only [q11EdgeS005G039082P07LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082P07LogY = N3.frac (-205640077775) (1993383177777) := by simp only [q11EdgeS005G039082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1993383177777 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1993383177777 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3973576493444330786661729 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-205640077775 : Int) * (-205640077775 : Int) * (3973576493444330786661729 : Int) = (42287841587308048950625 : Int) * 1993383177777 * 1993383177777 := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082P07LogY * q11EdgeS005G039082P07LogY) = N3.frac (42287841587308048950625) (3973576493444330786661729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P07LogY ^ 2) = (q11EdgeS005G039082P07LogY * q11EdgeS005G039082P07LogY) := pow_two q11EdgeS005G039082P07LogY
  have hBridge10 : (q11EdgeS005G039082P07LogY ^ 2) = N3.frac (42287841587308048950625) (3973576493444330786661729) := hBridge9.trans hBridge8
  have hInt11 : (15789310149253343787187918442248224929815873269441 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3973576493444330786661729 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (62740031656775084973881267269563415114193052314758170290082237313339923489 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1788261546113260129019238063439731163687890625 : Int) * (42287841587308048950625 : Int) * (62740031656775084973881267269563415114193052314758170290082237313339923489 : Int) = (75621720978712111988811950732322036167780351823088586687051025390625 : Int) * 15789310149253343787187918442248224929815873269441 * 3973576493444330786661729 := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082P07LogP2 * (q11EdgeS005G039082P07LogY ^ 2)) = N3.frac (75621720978712111988811950732322036167780351823088586687051025390625) (62740031656775084973881267269563415114193052314758170290082237313339923489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (62740031656775084973881267269563415114193052314758170290082237313339923489 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (62740031656775084973881267269563415114193052314758170290082237313339923489 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (75621720978712111988811950732322036167780351823088586687051025390625 : Int) * 62740031656775084973881267269563415114193052314758170290082237313339923489 = (75621720978712111988811950732322036167780351823088586687051025390625 : Int) * 62740031656775084973881267269563415114193052314758170290082237313339923489 := by decide +kernel
  have hBridge19 : (q11EdgeS005G039082P07LogP2 * (q11EdgeS005G039082P07LogY ^ 2)) = q11EdgeS005G039082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P07LogY ^ 2) 2 q11EdgeS005G039082P07LogP2 q11EdgeS005G039082P07LogP3 q11EdgeS005G039082P07LogP2_exact hBridge19
theorem q11EdgeS005G039082P07LogP4_exact : (q11EdgeS005G039082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G039082P07LogP4 := by
  have hBridge1 : q11EdgeS005G039082P07LogP4 = N3.frac (3197879357307387582853032102963013909295931074816944836704326650680025208569287261962890625) (249302314989314649461528776735255053831801086565396910255217240745241693072269629381166346584452481) := by simp only [q11EdgeS005G039082P07LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082P07LogP3 = N3.frac (75621720978712111988811950732322036167780351823088586687051025390625) (62740031656775084973881267269563415114193052314758170290082237313339923489) := by simp only [q11EdgeS005G039082P07LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082P07LogY = N3.frac (-205640077775) (1993383177777) := by simp only [q11EdgeS005G039082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1993383177777 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1993383177777 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3973576493444330786661729 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-205640077775 : Int) * (-205640077775 : Int) * (3973576493444330786661729 : Int) = (42287841587308048950625 : Int) * 1993383177777 * 1993383177777 := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082P07LogY * q11EdgeS005G039082P07LogY) = N3.frac (42287841587308048950625) (3973576493444330786661729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P07LogY ^ 2) = (q11EdgeS005G039082P07LogY * q11EdgeS005G039082P07LogY) := pow_two q11EdgeS005G039082P07LogY
  have hBridge10 : (q11EdgeS005G039082P07LogY ^ 2) = N3.frac (42287841587308048950625) (3973576493444330786661729) := hBridge9.trans hBridge8
  have hInt11 : (62740031656775084973881267269563415114193052314758170290082237313339923489 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3973576493444330786661729 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (249302314989314649461528776735255053831801086565396910255217240745241693072269629381166346584452481 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (75621720978712111988811950732322036167780351823088586687051025390625 : Int) * (42287841587308048950625 : Int) * (249302314989314649461528776735255053831801086565396910255217240745241693072269629381166346584452481 : Int) = (3197879357307387582853032102963013909295931074816944836704326650680025208569287261962890625 : Int) * 62740031656775084973881267269563415114193052314758170290082237313339923489 * 3973576493444330786661729 := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082P07LogP3 * (q11EdgeS005G039082P07LogY ^ 2)) = N3.frac (3197879357307387582853032102963013909295931074816944836704326650680025208569287261962890625) (249302314989314649461528776735255053831801086565396910255217240745241693072269629381166346584452481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (249302314989314649461528776735255053831801086565396910255217240745241693072269629381166346584452481 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (249302314989314649461528776735255053831801086565396910255217240745241693072269629381166346584452481 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3197879357307387582853032102963013909295931074816944836704326650680025208569287261962890625 : Int) * 249302314989314649461528776735255053831801086565396910255217240745241693072269629381166346584452481 = (3197879357307387582853032102963013909295931074816944836704326650680025208569287261962890625 : Int) * 249302314989314649461528776735255053831801086565396910255217240745241693072269629381166346584452481 := by decide +kernel
  have hBridge19 : (q11EdgeS005G039082P07LogP3 * (q11EdgeS005G039082P07LogY ^ 2)) = q11EdgeS005G039082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P07LogY ^ 2) 3 q11EdgeS005G039082P07LogP3 q11EdgeS005G039082P07LogP4 q11EdgeS005G039082P07LogP3_exact hBridge19
theorem q11EdgeS005G039082P07LogP5_exact : (q11EdgeS005G039082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G039082P07LogP5 := by
  have hBridge1 : q11EdgeS005G039082P07LogP5 = N3.frac (135231415677137280348743749243183437299301113383475498778049836782374471653283857355532005121259269809722900390625) (990621818602794931016658186470374518067416741307919349911282609181119862402850666210705091252553463732517144621363221799649) := by simp only [q11EdgeS005G039082P07LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082P07LogP4 = N3.frac (3197879357307387582853032102963013909295931074816944836704326650680025208569287261962890625) (249302314989314649461528776735255053831801086565396910255217240745241693072269629381166346584452481) := by simp only [q11EdgeS005G039082P07LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082P07LogY = N3.frac (-205640077775) (1993383177777) := by simp only [q11EdgeS005G039082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1993383177777 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1993383177777 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3973576493444330786661729 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-205640077775 : Int) * (-205640077775 : Int) * (3973576493444330786661729 : Int) = (42287841587308048950625 : Int) * 1993383177777 * 1993383177777 := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082P07LogY * q11EdgeS005G039082P07LogY) = N3.frac (42287841587308048950625) (3973576493444330786661729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P07LogY ^ 2) = (q11EdgeS005G039082P07LogY * q11EdgeS005G039082P07LogY) := pow_two q11EdgeS005G039082P07LogY
  have hBridge10 : (q11EdgeS005G039082P07LogY ^ 2) = N3.frac (42287841587308048950625) (3973576493444330786661729) := hBridge9.trans hBridge8
  have hInt11 : (249302314989314649461528776735255053831801086565396910255217240745241693072269629381166346584452481 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3973576493444330786661729 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (990621818602794931016658186470374518067416741307919349911282609181119862402850666210705091252553463732517144621363221799649 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3197879357307387582853032102963013909295931074816944836704326650680025208569287261962890625 : Int) * (42287841587308048950625 : Int) * (990621818602794931016658186470374518067416741307919349911282609181119862402850666210705091252553463732517144621363221799649 : Int) = (135231415677137280348743749243183437299301113383475498778049836782374471653283857355532005121259269809722900390625 : Int) * 249302314989314649461528776735255053831801086565396910255217240745241693072269629381166346584452481 * 3973576493444330786661729 := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082P07LogP4 * (q11EdgeS005G039082P07LogY ^ 2)) = N3.frac (135231415677137280348743749243183437299301113383475498778049836782374471653283857355532005121259269809722900390625) (990621818602794931016658186470374518067416741307919349911282609181119862402850666210705091252553463732517144621363221799649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (990621818602794931016658186470374518067416741307919349911282609181119862402850666210705091252553463732517144621363221799649 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (990621818602794931016658186470374518067416741307919349911282609181119862402850666210705091252553463732517144621363221799649 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (135231415677137280348743749243183437299301113383475498778049836782374471653283857355532005121259269809722900390625 : Int) * 990621818602794931016658186470374518067416741307919349911282609181119862402850666210705091252553463732517144621363221799649 = (135231415677137280348743749243183437299301113383475498778049836782374471653283857355532005121259269809722900390625 : Int) * 990621818602794931016658186470374518067416741307919349911282609181119862402850666210705091252553463732517144621363221799649 := by decide +kernel
  have hBridge19 : (q11EdgeS005G039082P07LogP4 * (q11EdgeS005G039082P07LogY ^ 2)) = q11EdgeS005G039082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P07LogY ^ 2) 4 q11EdgeS005G039082P07LogP4 q11EdgeS005G039082P07LogP5 q11EdgeS005G039082P07LogP4_exact hBridge19
theorem q11EdgeS005G039082P07LogP6_exact : (q11EdgeS005G039082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G039082P07LogP6 := by
  have hBridge1 : q11EdgeS005G039082P07LogP6 = N3.frac (5718644683782187544730559095467689282086383384367567667845657341258234172991652730683625071769908549385059688028369302809238433837890625) (3936311572293139813931402040072347223893329232897931344668454296901441260162382837956730886142568573024650639963683071388171252377837438092373933121) := by simp only [q11EdgeS005G039082P07LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082P07LogP5 = N3.frac (135231415677137280348743749243183437299301113383475498778049836782374471653283857355532005121259269809722900390625) (990621818602794931016658186470374518067416741307919349911282609181119862402850666210705091252553463732517144621363221799649) := by simp only [q11EdgeS005G039082P07LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082P07LogY = N3.frac (-205640077775) (1993383177777) := by simp only [q11EdgeS005G039082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1993383177777 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1993383177777 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3973576493444330786661729 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-205640077775 : Int) * (-205640077775 : Int) * (3973576493444330786661729 : Int) = (42287841587308048950625 : Int) * 1993383177777 * 1993383177777 := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082P07LogY * q11EdgeS005G039082P07LogY) = N3.frac (42287841587308048950625) (3973576493444330786661729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P07LogY ^ 2) = (q11EdgeS005G039082P07LogY * q11EdgeS005G039082P07LogY) := pow_two q11EdgeS005G039082P07LogY
  have hBridge10 : (q11EdgeS005G039082P07LogY ^ 2) = N3.frac (42287841587308048950625) (3973576493444330786661729) := hBridge9.trans hBridge8
  have hInt11 : (990621818602794931016658186470374518067416741307919349911282609181119862402850666210705091252553463732517144621363221799649 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3973576493444330786661729 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3936311572293139813931402040072347223893329232897931344668454296901441260162382837956730886142568573024650639963683071388171252377837438092373933121 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (135231415677137280348743749243183437299301113383475498778049836782374471653283857355532005121259269809722900390625 : Int) * (42287841587308048950625 : Int) * (3936311572293139813931402040072347223893329232897931344668454296901441260162382837956730886142568573024650639963683071388171252377837438092373933121 : Int) = (5718644683782187544730559095467689282086383384367567667845657341258234172991652730683625071769908549385059688028369302809238433837890625 : Int) * 990621818602794931016658186470374518067416741307919349911282609181119862402850666210705091252553463732517144621363221799649 * 3973576493444330786661729 := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082P07LogP5 * (q11EdgeS005G039082P07LogY ^ 2)) = N3.frac (5718644683782187544730559095467689282086383384367567667845657341258234172991652730683625071769908549385059688028369302809238433837890625) (3936311572293139813931402040072347223893329232897931344668454296901441260162382837956730886142568573024650639963683071388171252377837438092373933121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3936311572293139813931402040072347223893329232897931344668454296901441260162382837956730886142568573024650639963683071388171252377837438092373933121 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3936311572293139813931402040072347223893329232897931344668454296901441260162382837956730886142568573024650639963683071388171252377837438092373933121 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5718644683782187544730559095467689282086383384367567667845657341258234172991652730683625071769908549385059688028369302809238433837890625 : Int) * 3936311572293139813931402040072347223893329232897931344668454296901441260162382837956730886142568573024650639963683071388171252377837438092373933121 = (5718644683782187544730559095467689282086383384367567667845657341258234172991652730683625071769908549385059688028369302809238433837890625 : Int) * 3936311572293139813931402040072347223893329232897931344668454296901441260162382837956730886142568573024650639963683071388171252377837438092373933121 := by decide +kernel
  have hBridge19 : (q11EdgeS005G039082P07LogP5 * (q11EdgeS005G039082P07LogY ^ 2)) = q11EdgeS005G039082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P07LogY ^ 2) 5 q11EdgeS005G039082P07LogP5 q11EdgeS005G039082P07LogP6 q11EdgeS005G039082P07LogP5_exact hBridge19
def q11EdgeS005G039082P07LogPositive : QI := ⟨((267229638019 : Rat) / 549755813888), ((534459276041 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G039082P07LogPositive_exact : logPos q11EdgeS005G039082P07LogArgument q11EdgeS005G039082P07LogK = q11EdgeS005G039082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G039082P07LogArgument q11EdgeS005G039082P07LogK q11EdgeS005G039082P07LogDown q11EdgeS005G039082P07LogUp q11EdgeS005G039082P07LogY q11EdgeS005G039082P07LogH0 q11EdgeS005G039082P07LogP6 q11EdgeS005G039082P07LogPositive
    q11EdgeS005G039082P07LogDown_exact q11EdgeS005G039082P07LogUp_exact q11EdgeS005G039082P07LogY_exact q11EdgeS005G039082P07LogH0_exact q11EdgeS005G039082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082P07LogDown = N3.frac (893871550001) (1099511627776) := by simp only [q11EdgeS005G039082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G039082P07LogUp = N3.frac (446935775001) (549755813888) := by simp only [q11EdgeS005G039082P07LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G039082P07LogY = N3.frac (-205640077775) (1993383177777) := by simp only [q11EdgeS005G039082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G039082P07LogH0 = N3.frac (6959110073899190130862543825974151433303565975975376317614912228429659937107159722358030954999341959041189529068716706515668) (6934352730219564517116607305292621626471917189155435449378978264267839036819954663474935638767874246127620012349542552597543) := by simp only [q11EdgeS005G039082P07LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G039082P07LogP6 = N3.frac (5718644683782187544730559095467689282086383384367567667845657341258234172991652730683625071769908549385059688028369302809238433837890625) (3936311572293139813931402040072347223893329232897931344668454296901441260162382837956730886142568573024650639963683071388171252377837438092373933121) := by simp only [q11EdgeS005G039082P07LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (893871550001 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G039082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1993383177777 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-205640077775 : Int) * 1 < (0 : Int) * 1993383177777 := by decide +kernel
  have hBridge16 : q11EdgeS005G039082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G039082P07LogY) = N3.frac (205640077775) (1993383177777) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-205640077775) (1993383177777))
  have hInt18 : (1993383177777 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (6934352730219564517116607305292621626471917189155435449378978264267839036819954663474935638767874246127620012349542552597543 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (13822822081191691496066975179485218888647864591568251518875263713607636669476892135682737836997654521604993416907271117589174431102401911 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-205640077775 : Int) * (6959110073899190130862543825974151433303565975975376317614912228429659937107159722358030954999341959041189529068716706515668 : Int) * (13822822081191691496066975179485218888647864591568251518875263713607636669476892135682737836997654521604993416907271117589174431102401911 : Int) = (-1431071936841415456020085940207670565884173032484420167439223653154073835583517933815052891981922205531051079186206526847323816776078700 : Int) * 1993383177777 * 6934352730219564517116607305292621626471917189155435449378978264267839036819954663474935638767874246127620012349542552597543 := by decide +kernel
  have hBridge22 : (q11EdgeS005G039082P07LogY * q11EdgeS005G039082P07LogH0) = N3.frac (-1431071936841415456020085940207670565884173032484420167439223653154073835583517933815052891981922205531051079186206526847323816776078700) (13822822081191691496066975179485218888647864591568251518875263713607636669476892135682737836997654521604993416907271117589174431102401911) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (13822822081191691496066975179485218888647864591568251518875263713607636669476892135682737836997654521604993416907271117589174431102401911 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (13822822081191691496066975179485218888647864591568251518875263713607636669476892135682737836997654521604993416907271117589174431102401911 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-1431071936841415456020085940207670565884173032484420167439223653154073835583517933815052891981922205531051079186206526847323816776078700 : Int) * (13822822081191691496066975179485218888647864591568251518875263713607636669476892135682737836997654521604993416907271117589174431102401911 : Int) = (-2862143873682830912040171880415341131768346064968840334878447306308147671167035867630105783963844411062102158372413053694647633552157400 : Int) * 1 * 13822822081191691496066975179485218888647864591568251518875263713607636669476892135682737836997654521604993416907271117589174431102401911 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G039082P07LogY * q11EdgeS005G039082P07LogH0)) = N3.frac (-2862143873682830912040171880415341131768346064968840334878447306308147671167035867630105783963844411062102158372413053694647633552157400) (13822822081191691496066975179485218888647864591568251518875263713607636669476892135682737836997654521604993416907271117589174431102401911) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1993383177777 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (3936311572293139813931402040072347223893329232897931344668454296901441260162382837956730886142568573024650639963683071388171252377837438092373933121 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (7846577270698078309271536694128396204147828728346168114524778092844085223753794096562635867445278515569010373246043272716652357753611459831696859674499051452017 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (205640077775 : Int) * (5718644683782187544730559095467689282086383384367567667845657341258234172991652730683625071769908549385059688028369302809238433837890625 : Int) * (7846577270698078309271536694128396204147828728346168114524778092844085223753794096562635867445278515569010373246043272716652357753611459831696859674499051452017 : Int) = (1175982537540559327858028463811209273967777793429814334403356342352342991693166271963571788677703951000181102669171099836114317522943019866943359375 : Int) * 1993383177777 * 3936311572293139813931402040072347223893329232897931344668454296901441260162382837956730886142568573024650639963683071388171252377837438092373933121 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G039082P07LogY) * q11EdgeS005G039082P07LogP6) = N3.frac (1175982537540559327858028463811209273967777793429814334403356342352342991693166271963571788677703951000181102669171099836114317522943019866943359375) (7846577270698078309271536694128396204147828728346168114524778092844085223753794096562635867445278515569010373246043272716652357753611459831696859674499051452017) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1993383177777 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1993383177777 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3973576493444330786661729 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-205640077775 : Int) * (-205640077775 : Int) * (3973576493444330786661729 : Int) = (42287841587308048950625 : Int) * 1993383177777 * 1993383177777 := by decide +kernel
  have hBridge37 : (q11EdgeS005G039082P07LogY * q11EdgeS005G039082P07LogY) = N3.frac (42287841587308048950625) (3973576493444330786661729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G039082P07LogY ^ 2) = (q11EdgeS005G039082P07LogY * q11EdgeS005G039082P07LogY) := pow_two q11EdgeS005G039082P07LogY
  have hBridge39 : (q11EdgeS005G039082P07LogY ^ 2) = N3.frac (42287841587308048950625) (3973576493444330786661729) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (3973576493444330786661729 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (3973576493444330786661729 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 3973576493444330786661729 - (42287841587308048950625 : Int) * 1) * (3973576493444330786661729 : Int) = (3931288651857022737711104 : Int) * 1 * 3973576493444330786661729 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G039082P07LogY ^ 2)) = N3.frac (3931288651857022737711104) (3973576493444330786661729) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (7846577270698078309271536694128396204147828728346168114524778092844085223753794096562635867445278515569010373246043272716652357753611459831696859674499051452017 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3973576493444330786661729 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (7763071940632510022413959199978801347492125952177537960304585380495893129022431515734084959683636912053467467477711953702093818369429326410134681241984687931392 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3931288651857022737711104 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1175982537540559327858028463811209273967777793429814334403356342352342991693166271963571788677703951000181102669171099836114317522943019866943359375 : Int) * 3973576493444330786661729 * (7763071940632510022413959199978801347492125952177537960304585380495893129022431515734084959683636912053467467477711953702093818369429326410134681241984687931392 : Int) = (1175982537540559327858028463811209273967777793429814334403356342352342991693166271963571788677703951000181102669171099836114317522943019866943359375 : Int) * 7846577270698078309271536694128396204147828728346168114524778092844085223753794096562635867445278515569010373246043272716652357753611459831696859674499051452017 * (3931288651857022737711104 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G039082P07LogY) * q11EdgeS005G039082P07LogP6) / ((1 : Rat) - (q11EdgeS005G039082P07LogY ^ 2))) = N3.frac (1175982537540559327858028463811209273967777793429814334403356342352342991693166271963571788677703951000181102669171099836114317522943019866943359375) (7763071940632510022413959199978801347492125952177537960304585380495893129022431515734084959683636912053467467477711953702093818369429326410134681241984687931392) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (7763071940632510022413959199978801347492125952177537960304585380495893129022431515734084959683636912053467467477711953702093818369429326410134681241984687931392 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (3881535970316255011206979599989400673746062976088768980152292690247946564511215757867042479841818456026733733738855976851046909184714663205067340620992343965696 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (1175982537540559327858028463811209273967777793429814334403356342352342991693166271963571788677703951000181102669171099836114317522943019866943359375 : Int) * (3881535970316255011206979599989400673746062976088768980152292690247946564511215757867042479841818456026733733738855976851046909184714663205067340620992343965696 : Int) = (1175982537540559327858028463811209273967777793429814334403356342352342991693166271963571788677703951000181102669171099836114317522943019866943359375 : Int) * 1 * 7763071940632510022413959199978801347492125952177537960304585380495893129022431515734084959683636912053467467477711953702093818369429326410134681241984687931392 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G039082P07LogY) * q11EdgeS005G039082P07LogP6) / ((1 : Rat) - (q11EdgeS005G039082P07LogY ^ 2)))) = N3.frac (1175982537540559327858028463811209273967777793429814334403356342352342991693166271963571788677703951000181102669171099836114317522943019866943359375) (3881535970316255011206979599989400673746062976088768980152292690247946564511215757867042479841818456026733733738855976851046909184714663205067340620992343965696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G039082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G039082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G039082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G039082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((446935775001 : Int) * 1099511627776 - (893871550001 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G039082P07LogUp - q11EdgeS005G039082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (893871550001 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (893871550001 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (893871550001 : Int) = (1 : Int) * 1099511627776 * (893871550001 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G039082P07LogUp - q11EdgeS005G039082P07LogDown) / q11EdgeS005G039082P07LogDown) = N3.frac (1) (893871550001) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (13822822081191691496066975179485218888647864591568251518875263713607636669476892135682737836997654521604993416907271117589174431102401911 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (3881535970316255011206979599989400673746062976088768980152292690247946564511215757867042479841818456026733733738855976851046909184714663205067340620992343965696 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (27170751792213785078448857199925804716222440832621382861066048831735625951578510305069297358892729192187136136171991837957328364293002642435471384346946407759872 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-2862143873682830912040171880415341131768346064968840334878447306308147671167035867630105783963844411062102158372413053694647633552157400 : Int) * 3881535970316255011206979599989400673746062976088768980152292690247946564511215757867042479841818456026733733738855976851046909184714663205067340620992343965696 - (1175982537540559327858028463811209273967777793429814334403356342352342991693166271963571788677703951000181102669171099836114317522943019866943359375 : Int) * 13822822081191691496066975179485218888647864591568251518875263713607636669476892135682737836997654521604993416907271117589174431102401911) * (27170751792213785078448857199925804716222440832621382861066048831735625951578510305069297358892729192187136136171991837957328364293002642435471384346946407759872 : Int) = (-5625956865303938435963899387726201153943579057237857950487235042084757173769935154728287783622548084383586158168248044868614125212240046461455140145207171400425 : Int) * 13822822081191691496066975179485218888647864591568251518875263713607636669476892135682737836997654521604993416907271117589174431102401911 * 3881535970316255011206979599989400673746062976088768980152292690247946564511215757867042479841818456026733733738855976851046909184714663205067340620992343965696 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G039082P07LogY * q11EdgeS005G039082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G039082P07LogY) * q11EdgeS005G039082P07LogP6) / ((1 : Rat) - (q11EdgeS005G039082P07LogY ^ 2))))) = N3.frac (-5625956865303938435963899387726201153943579057237857950487235042084757173769935154728287783622548084383586158168248044868614125212240046461455140145207171400425) (27170751792213785078448857199925804716222440832621382861066048831735625951578510305069297358892729192187136136171991837957328364293002642435471384346946407759872) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G039082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (27170751792213785078448857199925804716222440832621382861066048831735625951578510305069297358892729192187136136171991837957328364293002642435471384346946407759872 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (12956024070841686763023785209620382650481434265433017187626861968868077255048041489157341651388516040891235416494365614870704824587346383302436535047028736000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-5625956865303938435963899387726201153943579057237857950487235042084757173769935154728287783622548084383586158168248044868614125212240046461455140145207171400425 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 27170751792213785078448857199925804716222440832621382861066048831735625951578510305069297358892729192187136136171991837957328364293002642435471384346946407759872) * (12956024070841686763023785209620382650481434265433017187626861968868077255048041489157341651388516040891235416494365614870704824587346383302436535047028736000000000000000000000 : Int) = (6297766272145809015117959943671154764918903832377623605147449413645332286673241736617202471549675870388305392707003829636789706452218143969514866329242473370485606543149078787 : Int) * 27170751792213785078448857199925804716222440832621382861066048831735625951578510305069297358892729192187136136171991837957328364293002642435471384346946407759872 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G039082P07LogY * q11EdgeS005G039082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G039082P07LogY) * q11EdgeS005G039082P07LogP6) / ((1 : Rat) - (q11EdgeS005G039082P07LogY ^ 2))))) + ((q11EdgeS005G039082P07LogK : Rat) * L2.lo)) = N3.frac (6297766272145809015117959943671154764918903832377623605147449413645332286673241736617202471549675870388305392707003829636789706452218143969514866329242473370485606543149078787) (12956024070841686763023785209620382650481434265433017187626861968868077255048041489157341651388516040891235416494365614870704824587346383302436535047028736000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (13822822081191691496066975179485218888647864591568251518875263713607636669476892135682737836997654521604993416907271117589174431102401911 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (3881535970316255011206979599989400673746062976088768980152292690247946564511215757867042479841818456026733733738855976851046909184714663205067340620992343965696 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (9056917264071261692816285733308601572074146944207127620355349610578541983859503435023099119630909730729045378723997279319109454764334214145157128115648802586624 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-2862143873682830912040171880415341131768346064968840334878447306308147671167035867630105783963844411062102158372413053694647633552157400 : Int) * 3881535970316255011206979599989400673746062976088768980152292690247946564511215757867042479841818456026733733738855976851046909184714663205067340620992343965696 + (1175982537540559327858028463811209273967777793429814334403356342352342991693166271963571788677703951000181102669171099836114317522943019866943359375 : Int) * 13822822081191691496066975179485218888647864591568251518875263713607636669476892135682737836997654521604993416907271117589174431102401911) * (9056917264071261692816285733308601572074146944207127620355349610578541983859503435023099119630909730729045378723997279319109454764334214145157128115648802586624 : Int) = (-1875318955095824893479443852378729585150074042467436353793072547134370061659000784281527818605019359780699434284748503143748576604844815338711312622356654789725 : Int) * 13822822081191691496066975179485218888647864591568251518875263713607636669476892135682737836997654521604993416907271117589174431102401911 * 3881535970316255011206979599989400673746062976088768980152292690247946564511215757867042479841818456026733733738855976851046909184714663205067340620992343965696 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G039082P07LogY * q11EdgeS005G039082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G039082P07LogY) * q11EdgeS005G039082P07LogP6) / ((1 : Rat) - (q11EdgeS005G039082P07LogY ^ 2))))) = N3.frac (-1875318955095824893479443852378729585150074042467436353793072547134370061659000784281527818605019359780699434284748503143748576604844815338711312622356654789725) (9056917264071261692816285733308601572074146944207127620355349610578541983859503435023099119630909730729045378723997279319109454764334214145157128115648802586624) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (9056917264071261692816285733308601572074146944207127620355349610578541983859503435023099119630909730729045378723997279319109454764334214145157128115648802586624 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (893871550001 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (9056917264071261692816285733308601572074146944207127620355349610578541983859503435023099119630909730729045378723997279319109454764334214145157128115648802586624 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-1875318955095824893479443852378729585150074042467436353793072547134370061659000784281527818605019359780699434284748503143748576604844815338711312622356654789725 : Int) * 893871550001 + (1 : Int) * 9056917264071261692816285733308601572074146944207127620355349610578541983859503435023099119630909730729045378723997279319109454764334214145157128115648802586624) * (9056917264071261692816285733308601572074146944207127620355349610578541983859503435023099119630909730729045378723997279319109454764334214145157128115648802586624 : Int) = (-1875318955085692657741477777211577974095732453946110436936578119379622911262700784764300535294004626359191729964919174562472924694077732749659712164151999403101 : Int) * 9056917264071261692816285733308601572074146944207127620355349610578541983859503435023099119630909730729045378723997279319109454764334214145157128115648802586624 * 893871550001 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G039082P07LogY * q11EdgeS005G039082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G039082P07LogY) * q11EdgeS005G039082P07LogP6) / ((1 : Rat) - (q11EdgeS005G039082P07LogY ^ 2))))) + ((q11EdgeS005G039082P07LogUp - q11EdgeS005G039082P07LogDown) / q11EdgeS005G039082P07LogDown)) = N3.frac (-1875318955085692657741477777211577974095732453946110436936578119379622911262700784764300535294004626359191729964919174562472924694077732749659712164151999403101) (9056917264071261692816285733308601572074146944207127620355349610578541983859503435023099119630909730729045378723997279319109454764334214145157128115648802586624) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G039082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (9056917264071261692816285733308601572074146944207127620355349610578541983859503435023099119630909730729045378723997279319109454764334214145157128115648802586624 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (4318674690280562254341261736540127550160478088477672395875620656289359085016013829719113883796172013630411805498121871623568274862448794434145511682342912000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-1875318955085692657741477777211577974095732453946110436936578119379622911262700784764300535294004626359191729964919174562472924694077732749659712164151999403101 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 9056917264071261692816285733308601572074146944207127620355349610578541983859503435023099119630909730729045378723997279319109454764334214145157128115648802586624) * (4318674690280562254341261736540127550160478088477672395875620656289359085016013829719113883796172013630411805498121871623568274862448794434145511682342912000000000000000000000 : Int) = (2099255424056051275005228795953358105706221193071659492361689719757023766597789304049390348006480307030305178413178403489404566086429123101614216640654832100457843481306254591 : Int) * 9056917264071261692816285733308601572074146944207127620355349610578541983859503435023099119630909730729045378723997279319109454764334214145157128115648802586624 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G039082P07LogY * q11EdgeS005G039082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G039082P07LogY) * q11EdgeS005G039082P07LogP6) / ((1 : Rat) - (q11EdgeS005G039082P07LogY ^ 2))))) + ((q11EdgeS005G039082P07LogUp - q11EdgeS005G039082P07LogDown) / q11EdgeS005G039082P07LogDown)) + ((q11EdgeS005G039082P07LogK : Rat) * L2.hi)) = N3.frac (2099255424056051275005228795953358105706221193071659492361689719757023766597789304049390348006480307030305178413178403489404566086429123101614216640654832100457843481306254591) (4318674690280562254341261736540127550160478088477672395875620656289359085016013829719113883796172013630411805498121871623568274862448794434145511682342912000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (12956024070841686763023785209620382650481434265433017187626861968868077255048041489157341651388516040891235416494365614870704824587346383302436535047028736000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (534459276038 : Int) * 12956024070841686763023785209620382650481434265433017187626861968868077255048041489157341651388516040891235416494365614870704824587346383302436535047028736000000000000000000000 ≤ (6297766272145809015117959943671154764918903832377623605147449413645332286673241736617202471549675870388305392707003829636789706452218143969514866329242473370485606543149078787 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (6297766272145809015117959943671154764918903832377623605147449413645332286673241736617202471549675870388305392707003829636789706452218143969514866329242473370485606543149078787 : Int) * 1099511627776 < ((534459276038 : Int)+1) * 12956024070841686763023785209620382650481434265433017187626861968868077255048041489157341651388516040891235416494365614870704824587346383302436535047028736000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G039082P07LogY * q11EdgeS005G039082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G039082P07LogY) * q11EdgeS005G039082P07LogP6) / ((1 : Rat) - (q11EdgeS005G039082P07LogY ^ 2))))) + ((q11EdgeS005G039082P07LogK : Rat) * L2.lo))) = N3.frac (534459276038) 1099511627776 := root129_rdn_cert (534459276038 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (4318674690280562254341261736540127550160478088477672395875620656289359085016013829719113883796172013630411805498121871623568274862448794434145511682342912000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((534459276041 : Int)-1) * 4318674690280562254341261736540127550160478088477672395875620656289359085016013829719113883796172013630411805498121871623568274862448794434145511682342912000000000000000000000 < (2099255424056051275005228795953358105706221193071659492361689719757023766597789304049390348006480307030305178413178403489404566086429123101614216640654832100457843481306254591 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (2099255424056051275005228795953358105706221193071659492361689719757023766597789304049390348006480307030305178413178403489404566086429123101614216640654832100457843481306254591 : Int) * 1099511627776 ≤ (534459276041 : Int) * 4318674690280562254341261736540127550160478088477672395875620656289359085016013829719113883796172013630411805498121871623568274862448794434145511682342912000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G039082P07LogY * q11EdgeS005G039082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G039082P07LogY) * q11EdgeS005G039082P07LogP6) / ((1 : Rat) - (q11EdgeS005G039082P07LogY ^ 2))))) + ((q11EdgeS005G039082P07LogUp - q11EdgeS005G039082P07LogDown) / q11EdgeS005G039082P07LogDown)) + ((q11EdgeS005G039082P07LogK : Rat) * L2.hi))) = N3.frac (534459276041) 1099511627776 := root129_rup_cert (534459276041 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G039082P07LogPositive.lo = N3.frac (267229638019) (549755813888) := by simp only [q11EdgeS005G039082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G039082P07LogPositive.hi = N3.frac (534459276041) (1099511627776) := by simp only [q11EdgeS005G039082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (534459276038 : Int) * 549755813888 = (267229638019 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G039082P07LogY * q11EdgeS005G039082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G039082P07LogY) * q11EdgeS005G039082P07LogP6) / ((1 : Rat) - (q11EdgeS005G039082P07LogY ^ 2))))) + ((q11EdgeS005G039082P07LogK : Rat) * L2.lo))) = q11EdgeS005G039082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (534459276041 : Int) * 1099511627776 = (534459276041 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G039082P07LogY * q11EdgeS005G039082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G039082P07LogY) * q11EdgeS005G039082P07LogP6) / ((1 : Rat) - (q11EdgeS005G039082P07LogY ^ 2))))) + ((q11EdgeS005G039082P07LogUp - q11EdgeS005G039082P07LogDown) / q11EdgeS005G039082P07LogDown)) + ((q11EdgeS005G039082P07LogK : Rat) * L2.hi))) = q11EdgeS005G039082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G039082P07LogValue : QI := ⟨((267229638019 : Rat) / 549755813888), ((534459276041 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G039082P07LogValue_exact : logI q11EdgeS005G039082P07LogArgument = q11EdgeS005G039082P07LogValue := by
  refine q11LogI082_exact q11EdgeS005G039082P07LogArgument q11EdgeS005G039082P07LogK q11EdgeS005G039082P07LogPositive q11EdgeS005G039082P07LogValue q11EdgeS005G039082P07LogK_exact q11EdgeS005G039082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082P07LogArgument = N3.frac (28007174157600052138269220160099092596309219846409) (17225189484641769818644205220617643228639375390625) := by simp only [q11EdgeS005G039082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (17225189484641769818644205220617643228639375390625 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 17225189484641769818644205220617643228639375390625 < (28007174157600052138269220160099092596309219846409 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G039082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G039082P07LogPositive.lo = N3.frac (267229638019) (549755813888) := by simp only [q11EdgeS005G039082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G039082P07LogPositive.hi = N3.frac (534459276041) (1099511627776) := by simp only [q11EdgeS005G039082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G039082P07LogValue.lo = N3.frac (267229638019) (549755813888) := by simp only [q11EdgeS005G039082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G039082P07LogValue.hi = N3.frac (534459276041) (1099511627776) := by simp only [q11EdgeS005G039082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (267229638019 : Int) * 549755813888 = (267229638019 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G039082P07LogPositive.lo = q11EdgeS005G039082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (534459276041 : Int) * 1099511627776 = (534459276041 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G039082P07LogPositive.hi = q11EdgeS005G039082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G039082P07AtanMagnitude : Rat := ((5290895317401434138070653 : Rat) / 116622887546268750000000)
def q11EdgeS005G039082P07AtanReduced : Rat := ((116622887546268750000000 : Rat) / 5290895317401434138070653)
def q11EdgeS005G039082P07AtanRatio : Rat := ((116622887546268750000000 : Rat) / 5290895317401434138070653)
def q11EdgeS005G039082P07AtanDown : Rat := ((6058909373 : Rat) / 274877906944)
def q11EdgeS005G039082P07AtanUp : Rat := ((24235637493 : Rat) / 1099511627776)
def q11EdgeS005G039082P07AtanIndex : Nat := 0
theorem q11EdgeS005G039082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G039082P07AtanArgument = q11EdgeS005G039082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS005G039082P07AtanArgument = N3.frac (-5290895317401434138070653) (116622887546268750000000) := by simp only [q11EdgeS005G039082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (116622887546268750000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-5290895317401434138070653 : Int) * 1 < (0 : Int) * 116622887546268750000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G039082P07AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G039082P07AtanArgument) = N3.frac (5290895317401434138070653) (116622887546268750000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-5290895317401434138070653) (116622887546268750000000))
  have hBridge8 : q11EdgeS005G039082P07AtanMagnitude = N3.frac (5290895317401434138070653) (116622887546268750000000) := by simp only [q11EdgeS005G039082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (116622887546268750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (116622887546268750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (5290895317401434138070653 : Int) * 116622887546268750000000 = (5290895317401434138070653 : Int) * 116622887546268750000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G039082P07AtanArgument) = q11EdgeS005G039082P07AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G039082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS005G039082P07AtanMagnitude = q11EdgeS005G039082P07AtanReduced := by
  have hBridge1 : q11EdgeS005G039082P07AtanMagnitude = N3.frac (5290895317401434138070653) (116622887546268750000000) := by simp only [q11EdgeS005G039082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (116622887546268750000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 116622887546268750000000 < (5290895317401434138070653 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G039082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (116622887546268750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (5290895317401434138070653 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (5290895317401434138070653 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 116622887546268750000000 * (5290895317401434138070653 : Int) = (116622887546268750000000 : Int) * 1 * (5290895317401434138070653 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G039082P07AtanMagnitude) = N3.frac (116622887546268750000000) (5290895317401434138070653) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G039082P07AtanReduced = N3.frac (116622887546268750000000) (5290895317401434138070653) := by simp only [q11EdgeS005G039082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (5290895317401434138070653 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5290895317401434138070653 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (116622887546268750000000 : Int) * 5290895317401434138070653 = (116622887546268750000000 : Int) * 5290895317401434138070653 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G039082P07AtanMagnitude) = q11EdgeS005G039082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G039082P07AtanIndex_exact : atIdx q11EdgeS005G039082P07AtanReduced = q11EdgeS005G039082P07AtanIndex := by
  have hBridge1 : q11EdgeS005G039082P07AtanReduced = N3.frac (116622887546268750000000) (5290895317401434138070653) := by simp only [q11EdgeS005G039082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (5290895317401434138070653 : Int) := by decide +kernel
  have hInt11 : 0 < (8 : Int) := by decide +kernel
  have hInt12 : (116622887546268750000000 : Int) * 8 < (1 : Int) * 5290895317401434138070653 := by decide +kernel
  have hBridge13 : q11EdgeS005G039082P07AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS005G039082P07AtanIndex]
theorem q11EdgeS005G039082P07AtanRatio_exact : (q11EdgeS005G039082P07AtanReduced - (q11EdgeS005G039082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS005G039082P07AtanReduced * ((q11EdgeS005G039082P07AtanIndex : Rat) / 4)) = q11EdgeS005G039082P07AtanRatio := by
  have hBridge1 : q11EdgeS005G039082P07AtanReduced = N3.frac (116622887546268750000000) (5290895317401434138070653) := by simp only [q11EdgeS005G039082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS005G039082P07AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS005G039082P07AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS005G039082P07AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G039082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5290895317401434138070653 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5290895317401434138070653 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((116622887546268750000000 : Int) * 1 - (0 : Int) * 5290895317401434138070653) * (5290895317401434138070653 : Int) = (116622887546268750000000 : Int) * 5290895317401434138070653 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeS005G039082P07AtanReduced - ((q11EdgeS005G039082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (116622887546268750000000) (5290895317401434138070653) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5290895317401434138070653 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (116622887546268750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5290895317401434138070653 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeS005G039082P07AtanReduced * ((q11EdgeS005G039082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G039082P07AtanReduced * ((q11EdgeS005G039082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5290895317401434138070653 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5290895317401434138070653 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (116622887546268750000000 : Int) * 1 * (5290895317401434138070653 : Int) = (116622887546268750000000 : Int) * 5290895317401434138070653 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G039082P07AtanReduced - ((q11EdgeS005G039082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G039082P07AtanReduced * ((q11EdgeS005G039082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (116622887546268750000000) (5290895317401434138070653) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G039082P07AtanRatio = N3.frac (116622887546268750000000) (5290895317401434138070653) := by simp only [q11EdgeS005G039082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (5290895317401434138070653 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (5290895317401434138070653 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (116622887546268750000000 : Int) * 5290895317401434138070653 = (116622887546268750000000 : Int) * 5290895317401434138070653 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G039082P07AtanReduced - ((q11EdgeS005G039082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G039082P07AtanReduced * ((q11EdgeS005G039082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G039082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G039082P07AtanDown_exact : rdn q11EdgeS005G039082P07AtanRatio = q11EdgeS005G039082P07AtanDown := by
  have hBridge1 : q11EdgeS005G039082P07AtanRatio = N3.frac (116622887546268750000000) (5290895317401434138070653) := by simp only [q11EdgeS005G039082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (5290895317401434138070653 : Nat) := by decide +kernel
  have hInt3 : (24235637492 : Int) * 5290895317401434138070653 ≤ (116622887546268750000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (116622887546268750000000 : Int) * 1099511627776 < ((24235637492 : Int)+1) * 5290895317401434138070653 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G039082P07AtanRatio) = N3.frac (24235637492) 1099511627776 := root129_rdn_cert (24235637492 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G039082P07AtanDown = N3.frac (6058909373) (274877906944) := by simp only [q11EdgeS005G039082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (24235637492 : Int) * 274877906944 = (6058909373 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G039082P07AtanRatio) = q11EdgeS005G039082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G039082P07AtanUp_exact : rup q11EdgeS005G039082P07AtanRatio = q11EdgeS005G039082P07AtanUp := by
  have hBridge1 : q11EdgeS005G039082P07AtanRatio = N3.frac (116622887546268750000000) (5290895317401434138070653) := by simp only [q11EdgeS005G039082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (5290895317401434138070653 : Nat) := by decide +kernel
  have hInt3 : ((24235637493 : Int)-1) * 5290895317401434138070653 < (116622887546268750000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (116622887546268750000000 : Int) * 1099511627776 ≤ (24235637493 : Int) * 5290895317401434138070653 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G039082P07AtanRatio) = N3.frac (24235637493) 1099511627776 := root129_rup_cert (24235637493 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G039082P07AtanUp = N3.frac (24235637493) (1099511627776) := by simp only [q11EdgeS005G039082P07AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (24235637493 : Int) * 1099511627776 = (24235637493 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G039082P07AtanRatio) = q11EdgeS005G039082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G039082P07AtanH0 : Rat := ((775601402579750107064324794641267746539614250738485082914681285031897699928348250557371534824603979794455910094545863 : Rat) / (315 * 2 ^ 380))
def q11EdgeS005G039082P07AtanH1 : Rat := ((3421223158687333964217385109255459035512820346628882155749242355374556074969360378380552504113 : Rat) / (315 * 2 ^ 304))
def q11EdgeS005G039082P07AtanH2 : Rat := ((27166198737326953106869356975906998459265095744807381983311307164566423 : Rat) / (315 * 2 ^ 228))
def q11EdgeS005G039082P07AtanH3 : Rat := ((51361508349084942012841299070492482021731934509 : Rat) / (63 * 2 ^ 152))
def q11EdgeS005G039082P07AtanH4 : Rat := ((75527827958176864757485 : Rat) / (9 * 2 ^ 76))
def q11EdgeS005G039082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G039082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G039082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G039082P07AtanP1 : Rat := ((36710382790227253129 : Rat) / (1 * 2 ^ 76))
def q11EdgeS005G039082P07AtanP2 : Rat := ((1347652204605013282811682143804640290641 : Rat) / (1 * 2 ^ 152))
def q11EdgeS005G039082P07AtanP3 : Rat := ((49472828299143696545351616460481688732620996939157636665689 : Rat) / (1 * 2 ^ 228))
def q11EdgeS005G039082P07AtanP4 : Rat := ((1816166464576752584426918588470105346405999126239587348074705444648832952190881 : Rat) / (1 * 2 ^ 304))
def q11EdgeS005G039082P07AtanP5 : Rat := ((66672166125386292221293908848373901659247873439591177005272618618074603739742794251921675112516649 : Rat) / (1 * 2 ^ 380))
def q11EdgeS005G039082P07AtanP6 : Rat := ((2447560739916553382431700624160171400171239333174868419995946765230440568142504622787548038127454919970311545549844721 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS005G039082P07AtanH6_exact : hsum (-q11EdgeS005G039082P07AtanDown ^ 2) 6 0 = q11EdgeS005G039082P07AtanH6 := by
  have hBridge1 : q11EdgeS005G039082P07AtanDown = N3.frac (6058909373) (274877906944) := by simp only [q11EdgeS005G039082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6058909373 : Int) * (6058909373 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (36710382790227253129 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G039082P07AtanDown * q11EdgeS005G039082P07AtanDown) = N3.frac (36710382790227253129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P07AtanDown ^ 2) = (q11EdgeS005G039082P07AtanDown * q11EdgeS005G039082P07AtanDown) := pow_two q11EdgeS005G039082P07AtanDown
  have hBridge8 : (q11EdgeS005G039082P07AtanDown ^ 2) = N3.frac (36710382790227253129) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082P07AtanDown ^ 2)) = N3.frac (-36710382790227253129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (36710382790227253129) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082P07AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G039082P07AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G039082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G039082P07AtanH5_exact : hsum (-q11EdgeS005G039082P07AtanDown ^ 2) 5 1 = q11EdgeS005G039082P07AtanH5 := by
  have hBridge1 : q11EdgeS005G039082P07AtanDown = N3.frac (6058909373) (274877906944) := by simp only [q11EdgeS005G039082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6058909373 : Int) * (6058909373 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (36710382790227253129 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G039082P07AtanDown * q11EdgeS005G039082P07AtanDown) = N3.frac (36710382790227253129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P07AtanDown ^ 2) = (q11EdgeS005G039082P07AtanDown * q11EdgeS005G039082P07AtanDown) := pow_two q11EdgeS005G039082P07AtanDown
  have hBridge8 : (q11EdgeS005G039082P07AtanDown ^ 2) = N3.frac (36710382790227253129) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082P07AtanDown ^ 2)) = N3.frac (-36710382790227253129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (36710382790227253129) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082P07AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G039082P07AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G039082P07AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G039082P07AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-36710382790227253129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G039082P07AtanDown ^ 2)) * q11EdgeS005G039082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G039082P07AtanDown ^ 2)) * q11EdgeS005G039082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G039082P07AtanDown ^ 2)) * q11EdgeS005G039082P07AtanH6)) = q11EdgeS005G039082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G039082P07AtanDown ^ 2) 5 0 q11EdgeS005G039082P07AtanH6 q11EdgeS005G039082P07AtanH5 q11EdgeS005G039082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a1c1ca9e811b9cba : q11EdgeS005G039082P07AtanH4 = N3.frac (75527827958176864757485) (((9 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G039082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P07AtanH4_exact : hsum (-q11EdgeS005G039082P07AtanDown ^ 2) 4 2 = q11EdgeS005G039082P07AtanH4 := by
  have hBridge1 : q11EdgeS005G039082P07AtanDown = N3.frac (6058909373) (274877906944) := by simp only [q11EdgeS005G039082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6058909373 : Int) * (6058909373 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (36710382790227253129 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G039082P07AtanDown * q11EdgeS005G039082P07AtanDown) = N3.frac (36710382790227253129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P07AtanDown ^ 2) = (q11EdgeS005G039082P07AtanDown * q11EdgeS005G039082P07AtanDown) := pow_two q11EdgeS005G039082P07AtanDown
  have hBridge8 : (q11EdgeS005G039082P07AtanDown ^ 2) = N3.frac (36710382790227253129) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082P07AtanDown ^ 2)) = N3.frac (-36710382790227253129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (36710382790227253129) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082P07AtanH4 = N3.frac (75527827958176864757485) (((9 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_a1c1ca9e811b9cba
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G039082P07AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G039082P07AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-36710382790227253129 : Int) * (1 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (-3337307526384295739 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G039082P07AtanDown ^ 2)) * q11EdgeS005G039082P07AtanH5) = N3.frac (-3337307526384295739) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 76 : Nat) : Int) + (-3337307526384295739 : Int) * 9) * (((9 * 2 ^ 76 : Nat) : Int) : Int) = (75527827958176864757485 : Int) * 9 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G039082P07AtanDown ^ 2)) * q11EdgeS005G039082P07AtanH5)) = N3.frac (75527827958176864757485) (((9 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (75527827958176864757485 : Int) * ((9 * 2 ^ 76 : Nat) : Int) = (75527827958176864757485 : Int) * ((9 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G039082P07AtanDown ^ 2)) * q11EdgeS005G039082P07AtanH5)) = q11EdgeS005G039082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G039082P07AtanDown ^ 2) 4 1 q11EdgeS005G039082P07AtanH5 q11EdgeS005G039082P07AtanH4 q11EdgeS005G039082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b047629845b9600c : q11EdgeS005G039082P07AtanH3 = N3.frac (51361508349084942012841299070492482021731934509) (((63 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G039082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P07AtanH3_exact : hsum (-q11EdgeS005G039082P07AtanDown ^ 2) 3 3 = q11EdgeS005G039082P07AtanH3 := by
  have hBridge1 : q11EdgeS005G039082P07AtanDown = N3.frac (6058909373) (274877906944) := by simp only [q11EdgeS005G039082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6058909373 : Int) * (6058909373 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (36710382790227253129 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G039082P07AtanDown * q11EdgeS005G039082P07AtanDown) = N3.frac (36710382790227253129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P07AtanDown ^ 2) = (q11EdgeS005G039082P07AtanDown * q11EdgeS005G039082P07AtanDown) := pow_two q11EdgeS005G039082P07AtanDown
  have hBridge8 : (q11EdgeS005G039082P07AtanDown ^ 2) = N3.frac (36710382790227253129) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082P07AtanDown ^ 2)) = N3.frac (-36710382790227253129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (36710382790227253129) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082P07AtanH3 = N3.frac (51361508349084942012841299070492482021731934509) (((63 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_b047629845b9600c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G039082P07AtanH4 = N3.frac (75527827958176864757485) (((9 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_a1c1ca9e811b9cba
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-36710382790227253129 : Int) * (75527827958176864757485 : Int) * (((9 * 2 ^ 152 : Nat) : Int) : Int) = (-2772655475659100750999404241334698292420565 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((9 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G039082P07AtanDown ^ 2)) * q11EdgeS005G039082P07AtanH4) = N3.frac (-2772655475659100750999404241334698292420565) (((9 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((9 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 152 : Nat) : Int) + (-2772655475659100750999404241334698292420565 : Int) * 7) * (((63 * 2 ^ 152 : Nat) : Int) : Int) = (51361508349084942012841299070492482021731934509 : Int) * 7 * ((9 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G039082P07AtanDown ^ 2)) * q11EdgeS005G039082P07AtanH4)) = N3.frac (51361508349084942012841299070492482021731934509) (((63 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (51361508349084942012841299070492482021731934509 : Int) * ((63 * 2 ^ 152 : Nat) : Int) = (51361508349084942012841299070492482021731934509 : Int) * ((63 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G039082P07AtanDown ^ 2)) * q11EdgeS005G039082P07AtanH4)) = q11EdgeS005G039082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G039082P07AtanDown ^ 2) 3 2 q11EdgeS005G039082P07AtanH4 q11EdgeS005G039082P07AtanH3 q11EdgeS005G039082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d7e1f39c9adfa020 : q11EdgeS005G039082P07AtanH2 = N3.frac (27166198737326953106869356975906998459265095744807381983311307164566423) (((315 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G039082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P07AtanH2_exact : hsum (-q11EdgeS005G039082P07AtanDown ^ 2) 2 4 = q11EdgeS005G039082P07AtanH2 := by
  have hBridge1 : q11EdgeS005G039082P07AtanDown = N3.frac (6058909373) (274877906944) := by simp only [q11EdgeS005G039082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6058909373 : Int) * (6058909373 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (36710382790227253129 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G039082P07AtanDown * q11EdgeS005G039082P07AtanDown) = N3.frac (36710382790227253129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P07AtanDown ^ 2) = (q11EdgeS005G039082P07AtanDown * q11EdgeS005G039082P07AtanDown) := pow_two q11EdgeS005G039082P07AtanDown
  have hBridge8 : (q11EdgeS005G039082P07AtanDown ^ 2) = N3.frac (36710382790227253129) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082P07AtanDown ^ 2)) = N3.frac (-36710382790227253129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (36710382790227253129) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082P07AtanH2 = N3.frac (27166198737326953106869356975906998459265095744807381983311307164566423) (((315 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_d7e1f39c9adfa020
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G039082P07AtanH3 = N3.frac (51361508349084942012841299070492482021731934509) (((63 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_b047629845b9600c
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-36710382790227253129 : Int) * (51361508349084942012841299070492482021731934509 : Int) * (((63 * 2 ^ 228 : Nat) : Int) : Int) = (-1885500632178361230998846361757851952229166622703015528226393328661 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((63 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G039082P07AtanDown ^ 2)) * q11EdgeS005G039082P07AtanH3) = N3.frac (-1885500632178361230998846361757851952229166622703015528226393328661) (((63 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((63 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 228 : Nat) : Int) + (-1885500632178361230998846361757851952229166622703015528226393328661 : Int) * 5) * (((315 * 2 ^ 228 : Nat) : Int) : Int) = (27166198737326953106869356975906998459265095744807381983311307164566423 : Int) * 5 * ((63 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G039082P07AtanDown ^ 2)) * q11EdgeS005G039082P07AtanH3)) = N3.frac (27166198737326953106869356975906998459265095744807381983311307164566423) (((315 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (27166198737326953106869356975906998459265095744807381983311307164566423 : Int) * ((315 * 2 ^ 228 : Nat) : Int) = (27166198737326953106869356975906998459265095744807381983311307164566423 : Int) * ((315 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G039082P07AtanDown ^ 2)) * q11EdgeS005G039082P07AtanH3)) = q11EdgeS005G039082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G039082P07AtanDown ^ 2) 2 3 q11EdgeS005G039082P07AtanH3 q11EdgeS005G039082P07AtanH2 q11EdgeS005G039082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_85c78b1f40c513be : q11EdgeS005G039082P07AtanH1 = N3.frac (3421223158687333964217385109255459035512820346628882155749242355374556074969360378380552504113) (((315 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G039082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P07AtanH1_exact : hsum (-q11EdgeS005G039082P07AtanDown ^ 2) 1 5 = q11EdgeS005G039082P07AtanH1 := by
  have hBridge1 : q11EdgeS005G039082P07AtanDown = N3.frac (6058909373) (274877906944) := by simp only [q11EdgeS005G039082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6058909373 : Int) * (6058909373 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (36710382790227253129 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G039082P07AtanDown * q11EdgeS005G039082P07AtanDown) = N3.frac (36710382790227253129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P07AtanDown ^ 2) = (q11EdgeS005G039082P07AtanDown * q11EdgeS005G039082P07AtanDown) := pow_two q11EdgeS005G039082P07AtanDown
  have hBridge8 : (q11EdgeS005G039082P07AtanDown ^ 2) = N3.frac (36710382790227253129) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082P07AtanDown ^ 2)) = N3.frac (-36710382790227253129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (36710382790227253129) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082P07AtanH1 = N3.frac (3421223158687333964217385109255459035512820346628882155749242355374556074969360378380552504113) (((315 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_85c78b1f40c513be
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G039082P07AtanH2 = N3.frac (27166198737326953106869356975906998459265095744807381983311307164566423) (((315 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_d7e1f39c9adfa020
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-36710382790227253129 : Int) * (27166198737326953106869356975906998459265095744807381983311307164566423 : Int) * (((315 * 2 ^ 304 : Nat) : Int) : Int) = (-997281554602660713603647272296275053646554729890745319473599540804508633045288007555087567 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((315 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G039082P07AtanDown ^ 2)) * q11EdgeS005G039082P07AtanH2) = N3.frac (-997281554602660713603647272296275053646554729890745319473599540804508633045288007555087567) (((315 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 304 : Nat) : Int) + (-997281554602660713603647272296275053646554729890745319473599540804508633045288007555087567 : Int) * 3) * (((315 * 2 ^ 304 : Nat) : Int) : Int) = (3421223158687333964217385109255459035512820346628882155749242355374556074969360378380552504113 : Int) * 3 * ((315 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G039082P07AtanDown ^ 2)) * q11EdgeS005G039082P07AtanH2)) = N3.frac (3421223158687333964217385109255459035512820346628882155749242355374556074969360378380552504113) (((315 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (3421223158687333964217385109255459035512820346628882155749242355374556074969360378380552504113 : Int) * ((315 * 2 ^ 304 : Nat) : Int) = (3421223158687333964217385109255459035512820346628882155749242355374556074969360378380552504113 : Int) * ((315 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G039082P07AtanDown ^ 2)) * q11EdgeS005G039082P07AtanH2)) = q11EdgeS005G039082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G039082P07AtanDown ^ 2) 1 4 q11EdgeS005G039082P07AtanH2 q11EdgeS005G039082P07AtanH1 q11EdgeS005G039082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2f53631d7eb3f7d0 : q11EdgeS005G039082P07AtanH0 = N3.frac (775601402579750107064324794641267746539614250738485082914681285031897699928348250557371534824603979794455910094545863) (((315 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G039082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P07AtanH0_exact : hsum (-q11EdgeS005G039082P07AtanDown ^ 2) 0 6 = q11EdgeS005G039082P07AtanH0 := by
  have hBridge1 : q11EdgeS005G039082P07AtanDown = N3.frac (6058909373) (274877906944) := by simp only [q11EdgeS005G039082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6058909373 : Int) * (6058909373 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (36710382790227253129 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G039082P07AtanDown * q11EdgeS005G039082P07AtanDown) = N3.frac (36710382790227253129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082P07AtanDown ^ 2) = (q11EdgeS005G039082P07AtanDown * q11EdgeS005G039082P07AtanDown) := pow_two q11EdgeS005G039082P07AtanDown
  have hBridge8 : (q11EdgeS005G039082P07AtanDown ^ 2) = N3.frac (36710382790227253129) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082P07AtanDown ^ 2)) = N3.frac (-36710382790227253129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (36710382790227253129) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082P07AtanH0 = N3.frac (775601402579750107064324794641267746539614250738485082914681285031897699928348250557371534824603979794455910094545863) (((315 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_2f53631d7eb3f7d0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G039082P07AtanH1 = N3.frac (3421223158687333964217385109255459035512820346628882155749242355374556074969360378380552504113) (((315 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_85c78b1f40c513be
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-36710382790227253129 : Int) * (3421223158687333964217385109255459035512820346628882155749242355374556074969360378380552504113 : Int) * (((315 * 2 ^ 380 : Nat) : Int) : Int) = (-125594411766202427418807330309650247893116148803398360550741364189947448003083354846832068442796883924578464619577 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((315 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G039082P07AtanDown ^ 2)) * q11EdgeS005G039082P07AtanH1) = N3.frac (-125594411766202427418807330309650247893116148803398360550741364189947448003083354846832068442796883924578464619577) (((315 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 380 : Nat) : Int) + (-125594411766202427418807330309650247893116148803398360550741364189947448003083354846832068442796883924578464619577 : Int) * 1) * (((315 * 2 ^ 380 : Nat) : Int) : Int) = (775601402579750107064324794641267746539614250738485082914681285031897699928348250557371534824603979794455910094545863 : Int) * 1 * ((315 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G039082P07AtanDown ^ 2)) * q11EdgeS005G039082P07AtanH1)) = N3.frac (775601402579750107064324794641267746539614250738485082914681285031897699928348250557371534824603979794455910094545863) (((315 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (775601402579750107064324794641267746539614250738485082914681285031897699928348250557371534824603979794455910094545863 : Int) * ((315 * 2 ^ 380 : Nat) : Int) = (775601402579750107064324794641267746539614250738485082914681285031897699928348250557371534824603979794455910094545863 : Int) * ((315 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G039082P07AtanDown ^ 2)) * q11EdgeS005G039082P07AtanH1)) = q11EdgeS005G039082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G039082P07AtanDown ^ 2) 0 5 q11EdgeS005G039082P07AtanH1 q11EdgeS005G039082P07AtanH0 q11EdgeS005G039082P07AtanH1_exact hBridge33
theorem q11EdgeS005G039082P07AtanP0_exact : (q11EdgeS005G039082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G039082P07AtanP0 := by
  have hBridge1 : q11EdgeS005G039082P07AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G039082P07AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G039082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d84e687099dff775 : q11EdgeS005G039082P07AtanP1 = N3.frac (36710382790227253129) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G039082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P07AtanP1_exact : (q11EdgeS005G039082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G039082P07AtanP1 := by
  have hBridge1 : q11EdgeS005G039082P07AtanP1 = N3.frac (36710382790227253129) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_d84e687099dff775
  have hBridge2 : q11EdgeS005G039082P07AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G039082P07AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082P07AtanDown = N3.frac (6058909373) (274877906944) := by simp only [q11EdgeS005G039082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6058909373 : Int) * (6058909373 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (36710382790227253129 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G039082P07AtanDown * q11EdgeS005G039082P07AtanDown) = N3.frac (36710382790227253129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P07AtanDown ^ 2) = (q11EdgeS005G039082P07AtanDown * q11EdgeS005G039082P07AtanDown) := pow_two q11EdgeS005G039082P07AtanDown
  have hBridge10 : (q11EdgeS005G039082P07AtanDown ^ 2) = N3.frac (36710382790227253129) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (36710382790227253129 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (36710382790227253129 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G039082P07AtanP0 * (q11EdgeS005G039082P07AtanDown ^ 2)) = N3.frac (36710382790227253129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (36710382790227253129 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (36710382790227253129 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G039082P07AtanP0 * (q11EdgeS005G039082P07AtanDown ^ 2)) = q11EdgeS005G039082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P07AtanDown ^ 2) 0 q11EdgeS005G039082P07AtanP0 q11EdgeS005G039082P07AtanP1 q11EdgeS005G039082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3bebda9f320653b1 : q11EdgeS005G039082P07AtanP2 = N3.frac (1347652204605013282811682143804640290641) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G039082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P07AtanP2_exact : (q11EdgeS005G039082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G039082P07AtanP2 := by
  have hBridge1 : q11EdgeS005G039082P07AtanP2 = N3.frac (1347652204605013282811682143804640290641) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_3bebda9f320653b1
  have hBridge2 : q11EdgeS005G039082P07AtanP1 = N3.frac (36710382790227253129) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_d84e687099dff775
  have hBridge3 : q11EdgeS005G039082P07AtanDown = N3.frac (6058909373) (274877906944) := by simp only [q11EdgeS005G039082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6058909373 : Int) * (6058909373 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (36710382790227253129 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G039082P07AtanDown * q11EdgeS005G039082P07AtanDown) = N3.frac (36710382790227253129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P07AtanDown ^ 2) = (q11EdgeS005G039082P07AtanDown * q11EdgeS005G039082P07AtanDown) := pow_two q11EdgeS005G039082P07AtanDown
  have hBridge10 : (q11EdgeS005G039082P07AtanDown ^ 2) = N3.frac (36710382790227253129) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (36710382790227253129 : Int) * (36710382790227253129 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (1347652204605013282811682143804640290641 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G039082P07AtanP1 * (q11EdgeS005G039082P07AtanDown ^ 2)) = N3.frac (1347652204605013282811682143804640290641) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1347652204605013282811682143804640290641 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (1347652204605013282811682143804640290641 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G039082P07AtanP1 * (q11EdgeS005G039082P07AtanDown ^ 2)) = q11EdgeS005G039082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P07AtanDown ^ 2) 1 q11EdgeS005G039082P07AtanP1 q11EdgeS005G039082P07AtanP2 q11EdgeS005G039082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_37d460ba303b1506 : q11EdgeS005G039082P07AtanP3 = N3.frac (49472828299143696545351616460481688732620996939157636665689) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G039082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P07AtanP3_exact : (q11EdgeS005G039082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G039082P07AtanP3 := by
  have hBridge1 : q11EdgeS005G039082P07AtanP3 = N3.frac (49472828299143696545351616460481688732620996939157636665689) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_37d460ba303b1506
  have hBridge2 : q11EdgeS005G039082P07AtanP2 = N3.frac (1347652204605013282811682143804640290641) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_3bebda9f320653b1
  have hBridge3 : q11EdgeS005G039082P07AtanDown = N3.frac (6058909373) (274877906944) := by simp only [q11EdgeS005G039082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6058909373 : Int) * (6058909373 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (36710382790227253129 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G039082P07AtanDown * q11EdgeS005G039082P07AtanDown) = N3.frac (36710382790227253129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P07AtanDown ^ 2) = (q11EdgeS005G039082P07AtanDown * q11EdgeS005G039082P07AtanDown) := pow_two q11EdgeS005G039082P07AtanDown
  have hBridge10 : (q11EdgeS005G039082P07AtanDown ^ 2) = N3.frac (36710382790227253129) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1347652204605013282811682143804640290641 : Int) * (36710382790227253129 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (49472828299143696545351616460481688732620996939157636665689 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G039082P07AtanP2 * (q11EdgeS005G039082P07AtanDown ^ 2)) = N3.frac (49472828299143696545351616460481688732620996939157636665689) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (49472828299143696545351616460481688732620996939157636665689 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (49472828299143696545351616460481688732620996939157636665689 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G039082P07AtanP2 * (q11EdgeS005G039082P07AtanDown ^ 2)) = q11EdgeS005G039082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P07AtanDown ^ 2) 2 q11EdgeS005G039082P07AtanP2 q11EdgeS005G039082P07AtanP3 q11EdgeS005G039082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7e7443189074b6eb : q11EdgeS005G039082P07AtanP4 = N3.frac (1816166464576752584426918588470105346405999126239587348074705444648832952190881) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G039082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P07AtanP4_exact : (q11EdgeS005G039082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G039082P07AtanP4 := by
  have hBridge1 : q11EdgeS005G039082P07AtanP4 = N3.frac (1816166464576752584426918588470105346405999126239587348074705444648832952190881) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_7e7443189074b6eb
  have hBridge2 : q11EdgeS005G039082P07AtanP3 = N3.frac (49472828299143696545351616460481688732620996939157636665689) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_37d460ba303b1506
  have hBridge3 : q11EdgeS005G039082P07AtanDown = N3.frac (6058909373) (274877906944) := by simp only [q11EdgeS005G039082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6058909373 : Int) * (6058909373 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (36710382790227253129 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G039082P07AtanDown * q11EdgeS005G039082P07AtanDown) = N3.frac (36710382790227253129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P07AtanDown ^ 2) = (q11EdgeS005G039082P07AtanDown * q11EdgeS005G039082P07AtanDown) := pow_two q11EdgeS005G039082P07AtanDown
  have hBridge10 : (q11EdgeS005G039082P07AtanDown ^ 2) = N3.frac (36710382790227253129) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (49472828299143696545351616460481688732620996939157636665689 : Int) * (36710382790227253129 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (1816166464576752584426918588470105346405999126239587348074705444648832952190881 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G039082P07AtanP3 * (q11EdgeS005G039082P07AtanDown ^ 2)) = N3.frac (1816166464576752584426918588470105346405999126239587348074705444648832952190881) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1816166464576752584426918588470105346405999126239587348074705444648832952190881 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (1816166464576752584426918588470105346405999126239587348074705444648832952190881 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G039082P07AtanP3 * (q11EdgeS005G039082P07AtanDown ^ 2)) = q11EdgeS005G039082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P07AtanDown ^ 2) 3 q11EdgeS005G039082P07AtanP3 q11EdgeS005G039082P07AtanP4 q11EdgeS005G039082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d6d1fbd69d14b54a : q11EdgeS005G039082P07AtanP5 = N3.frac (66672166125386292221293908848373901659247873439591177005272618618074603739742794251921675112516649) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G039082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P07AtanP5_exact : (q11EdgeS005G039082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G039082P07AtanP5 := by
  have hBridge1 : q11EdgeS005G039082P07AtanP5 = N3.frac (66672166125386292221293908848373901659247873439591177005272618618074603739742794251921675112516649) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_d6d1fbd69d14b54a
  have hBridge2 : q11EdgeS005G039082P07AtanP4 = N3.frac (1816166464576752584426918588470105346405999126239587348074705444648832952190881) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_7e7443189074b6eb
  have hBridge3 : q11EdgeS005G039082P07AtanDown = N3.frac (6058909373) (274877906944) := by simp only [q11EdgeS005G039082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6058909373 : Int) * (6058909373 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (36710382790227253129 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G039082P07AtanDown * q11EdgeS005G039082P07AtanDown) = N3.frac (36710382790227253129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P07AtanDown ^ 2) = (q11EdgeS005G039082P07AtanDown * q11EdgeS005G039082P07AtanDown) := pow_two q11EdgeS005G039082P07AtanDown
  have hBridge10 : (q11EdgeS005G039082P07AtanDown ^ 2) = N3.frac (36710382790227253129) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1816166464576752584426918588470105346405999126239587348074705444648832952190881 : Int) * (36710382790227253129 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (66672166125386292221293908848373901659247873439591177005272618618074603739742794251921675112516649 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G039082P07AtanP4 * (q11EdgeS005G039082P07AtanDown ^ 2)) = N3.frac (66672166125386292221293908848373901659247873439591177005272618618074603739742794251921675112516649) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (66672166125386292221293908848373901659247873439591177005272618618074603739742794251921675112516649 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (66672166125386292221293908848373901659247873439591177005272618618074603739742794251921675112516649 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G039082P07AtanP4 * (q11EdgeS005G039082P07AtanDown ^ 2)) = q11EdgeS005G039082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P07AtanDown ^ 2) 4 q11EdgeS005G039082P07AtanP4 q11EdgeS005G039082P07AtanP5 q11EdgeS005G039082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_bc5ede5927c75d3d : q11EdgeS005G039082P07AtanP6 = N3.frac (2447560739916553382431700624160171400171239333174868419995946765230440568142504622787548038127454919970311545549844721) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS005G039082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P07AtanP6_exact : (q11EdgeS005G039082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G039082P07AtanP6 := by
  have hBridge1 : q11EdgeS005G039082P07AtanP6 = N3.frac (2447560739916553382431700624160171400171239333174868419995946765230440568142504622787548038127454919970311545549844721) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_bc5ede5927c75d3d
  have hBridge2 : q11EdgeS005G039082P07AtanP5 = N3.frac (66672166125386292221293908848373901659247873439591177005272618618074603739742794251921675112516649) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_d6d1fbd69d14b54a
  have hBridge3 : q11EdgeS005G039082P07AtanDown = N3.frac (6058909373) (274877906944) := by simp only [q11EdgeS005G039082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6058909373 : Int) * (6058909373 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (36710382790227253129 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G039082P07AtanDown * q11EdgeS005G039082P07AtanDown) = N3.frac (36710382790227253129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082P07AtanDown ^ 2) = (q11EdgeS005G039082P07AtanDown * q11EdgeS005G039082P07AtanDown) := pow_two q11EdgeS005G039082P07AtanDown
  have hBridge10 : (q11EdgeS005G039082P07AtanDown ^ 2) = N3.frac (36710382790227253129) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (66672166125386292221293908848373901659247873439591177005272618618074603739742794251921675112516649 : Int) * (36710382790227253129 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (2447560739916553382431700624160171400171239333174868419995946765230440568142504622787548038127454919970311545549844721 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G039082P07AtanP5 * (q11EdgeS005G039082P07AtanDown ^ 2)) = N3.frac (2447560739916553382431700624160171400171239333174868419995946765230440568142504622787548038127454919970311545549844721) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2447560739916553382431700624160171400171239333174868419995946765230440568142504622787548038127454919970311545549844721 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (2447560739916553382431700624160171400171239333174868419995946765230440568142504622787548038127454919970311545549844721 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G039082P07AtanP5 * (q11EdgeS005G039082P07AtanDown ^ 2)) = q11EdgeS005G039082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082P07AtanDown ^ 2) 5 q11EdgeS005G039082P07AtanP5 q11EdgeS005G039082P07AtanP6 q11EdgeS005G039082P07AtanP5_exact hBridge19
def q11EdgeS005G039082P07AtanSeries : QI := ⟨((4615896529604258720863302201790145211837727882237646493268625074349037189048919681167878357032887728639440229195460073369842019491779989573295608477537 : Rat) / (4095 * 2 ^ 494)), ((4615896529794748613736037471351394344340818389800802849109921346742113812924493365557691845302055861079486466101040579761855403272789842457942663579807 : Rat) / (4095 * 2 ^ 494))⟩
def q11EdgeS005G039082P07AtanShifted : QI := ⟨((4615896529604258720863302201790145211837727882237646493268625074349037189048919681167878357032887728639440229195460073369842019491779989573295608477537 : Rat) / (4095 * 2 ^ 494)), ((4615896529794748613736037471351394344340818389800802849109921346742113812924493365557691845302055861079486466101040579761855403272789842457942663579807 : Rat) / (4095 * 2 ^ 494))⟩
def q11EdgeS005G039082P07AtanPositive : QI := ⟨((6187074255608143217879520651937143449102704958289848142675498361983616878161326679227933136384764210437287249019021293682129435937330855699578363370515143693437608733 : Rat) / (78105926513671875 * 2 ^ 494)), ((6187074255611776524266849076971604902441780360170168184873047319845841652370798353957136242171389497966337931296203050186531972514167090936262189475609780200104418531 : Rat) / (78105926513671875 * 2 ^ 494))⟩
def q11EdgeS005G039082P07AtanValue : QI := ⟨((-1702877112569 : Rat) / 1099511627776), ((-1702877112567 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_261f60760e1a2ea7 : q11EdgeS005G039082P07AtanSeries.lo = N3.frac (4615896529604258720863302201790145211837727882237646493268625074349037189048919681167878357032887728639440229195460073369842019491779989573295608477537) (((4095 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G039082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e1eaa6e83ceeffb2 : q11EdgeS005G039082P07AtanSeries.hi = N3.frac (4615896529794748613736037471351394344340818389800802849109921346742113812924493365557691845302055861079486466101040579761855403272789842457942663579807) (((4095 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G039082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P07AtanSeries_exact : atser q11EdgeS005G039082P07AtanRatio = q11EdgeS005G039082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G039082P07AtanRatio q11EdgeS005G039082P07AtanDown q11EdgeS005G039082P07AtanUp q11EdgeS005G039082P07AtanH0 q11EdgeS005G039082P07AtanP6 q11EdgeS005G039082P07AtanSeries
    q11EdgeS005G039082P07AtanDown_exact q11EdgeS005G039082P07AtanUp_exact q11EdgeS005G039082P07AtanH0_exact q11EdgeS005G039082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082P07AtanDown = N3.frac (6058909373) (274877906944) := by simp only [q11EdgeS005G039082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G039082P07AtanUp = N3.frac (24235637493) (1099511627776) := by simp only [q11EdgeS005G039082P07AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G039082P07AtanH0 = N3.frac (775601402579750107064324794641267746539614250738485082914681285031897699928348250557371534824603979794455910094545863) (((315 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_2f53631d7eb3f7d0
  have hBridge7 : q11EdgeS005G039082P07AtanP6 = N3.frac (2447560739916553382431700624160171400171239333174868419995946765230440568142504622787548038127454919970311545549844721) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_bc5ede5927c75d3d
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 274877906944 ≤ (6058909373 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G039082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (6058909373 : Int) * (775601402579750107064324794641267746539614250738485082914681285031897699928348250557371534824603979794455910094545863 : Int) * (((315 * 2 ^ 418 : Nat) : Int) : Int) = (4699298607802394303689791012168277322111457099603779440692444597187449578073010643710210866592188964189731527107089245509073899 : Int) * 274877906944 * ((315 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G039082P07AtanDown * q11EdgeS005G039082P07AtanH0) = N3.frac (4699298607802394303689791012168277322111457099603779440692444597187449578073010643710210866592188964189731527107089245509073899) (((315 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (6058909373 : Int) * (2447560739916553382431700624160171400171239333174868419995946765230440568142504622787548038127454919970311545549844721 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (14829548708067220526670284444054012749784055800799480117955142477863746863238066458703304195898197983243085505062070618761469933 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G039082P07AtanDown * q11EdgeS005G039082P07AtanP6) = N3.frac (14829548708067220526670284444054012749784055800799480117955142477863746863238066458703304195898197983243085505062070618761469933) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (14829548708067220526670284444054012749784055800799480117955142477863746863238066458703304195898197983243085505062070618761469933 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (14829548708067220526670284444054012749784055800799480117955142477863746863238066458703304195898197983243085505062070618761469933 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G039082P07AtanDown * q11EdgeS005G039082P07AtanP6) / (13 : Rat)) = N3.frac (14829548708067220526670284444054012749784055800799480117955142477863746863238066458703304195898197983243085505062070618761469933) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((315 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : ((4699298607802394303689791012168277322111457099603779440692444597187449578073010643710210866592188964189731527107089245509073899 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (14829548708067220526670284444054012749784055800799480117955142477863746863238066458703304195898197983243085505062070618761469933 : Int) * ((315 * 2 ^ 418 : Nat) : Int)) * (((4095 * 2 ^ 494 : Nat) : Int) : Int) = (4615896529604258720863302201790145211837727882237646493268625074349037189048919681167878357032887728639440229195460073369842019491779989573295608477537 : Int) * ((315 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G039082P07AtanDown * q11EdgeS005G039082P07AtanH0) - ((q11EdgeS005G039082P07AtanDown * q11EdgeS005G039082P07AtanP6) / (13 : Rat))) = N3.frac (4615896529604258720863302201790145211837727882237646493268625074349037189048919681167878357032887728639440229195460073369842019491779989573295608477537) (((4095 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((315 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt37 : ((4699298607802394303689791012168277322111457099603779440692444597187449578073010643710210866592188964189731527107089245509073899 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (14829548708067220526670284444054012749784055800799480117955142477863746863238066458703304195898197983243085505062070618761469933 : Int) * ((315 * 2 ^ 418 : Nat) : Int)) * (((4095 * 2 ^ 494 : Nat) : Int) : Int) = (4615896529604258720872644817476227560769530161437400521300989029503540861523231420928932517556727710508423310838875938099285163359969094063115334535327 : Int) * ((315 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G039082P07AtanDown * q11EdgeS005G039082P07AtanH0) + ((q11EdgeS005G039082P07AtanDown * q11EdgeS005G039082P07AtanP6) / (13 : Rat))) = N3.frac (4615896529604258720872644817476227560769530161437400521300989029503540861523231420928932517556727710508423310838875938099285163359969094063115334535327) (((4095 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((24235637493 : Int) * 274877906944 - (6058909373 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge43 : (q11EdgeS005G039082P07AtanUp - q11EdgeS005G039082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt47 : ((4615896529604258720872644817476227560769530161437400521300989029503540861523231420928932517556727710508423310838875938099285163359969094063115334535327 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 494 : Nat) : Int)) * (((4095 * 2 ^ 494 : Nat) : Int) : Int) = (4615896529794748613736037471351394344340818389800802849109921346742113812924493365557691845302055861079486466101040579761855403272789842457942663579807 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G039082P07AtanDown * q11EdgeS005G039082P07AtanH0) + ((q11EdgeS005G039082P07AtanDown * q11EdgeS005G039082P07AtanP6) / (13 : Rat))) + (q11EdgeS005G039082P07AtanUp - q11EdgeS005G039082P07AtanDown)) = N3.frac (4615896529794748613736037471351394344340818389800802849109921346742113812924493365557691845302055861079486466101040579761855403272789842457942663579807) (((4095 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G039082P07AtanSeries.lo = N3.frac (4615896529604258720863302201790145211837727882237646493268625074349037189048919681167878357032887728639440229195460073369842019491779989573295608477537) (((4095 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_261f60760e1a2ea7
  have hBridge52 : q11EdgeS005G039082P07AtanSeries.hi = N3.frac (4615896529794748613736037471351394344340818389800802849109921346742113812924493365557691845302055861079486466101040579761855403272789842457942663579807) (((4095 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e1eaa6e83ceeffb2
  have hInt53 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt54 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (4615896529604258720863302201790145211837727882237646493268625074349037189048919681167878357032887728639440229195460073369842019491779989573295608477537 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) = (4615896529604258720863302201790145211837727882237646493268625074349037189048919681167878357032887728639440229195460073369842019491779989573295608477537 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G039082P07AtanDown * q11EdgeS005G039082P07AtanH0) - ((q11EdgeS005G039082P07AtanDown * q11EdgeS005G039082P07AtanP6) / (13 : Rat))) = q11EdgeS005G039082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt58 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (4615896529794748613736037471351394344340818389800802849109921346742113812924493365557691845302055861079486466101040579761855403272789842457942663579807 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) = (4615896529794748613736037471351394344340818389800802849109921346742113812924493365557691845302055861079486466101040579761855403272789842457942663579807 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G039082P07AtanDown * q11EdgeS005G039082P07AtanH0) + ((q11EdgeS005G039082P07AtanDown * q11EdgeS005G039082P07AtanP6) / (13 : Rat))) + (q11EdgeS005G039082P07AtanUp - q11EdgeS005G039082P07AtanDown)) = q11EdgeS005G039082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_0b43303dc0a81322 : q11EdgeS005G039082P07AtanShifted.lo = N3.frac (4615896529604258720863302201790145211837727882237646493268625074349037189048919681167878357032887728639440229195460073369842019491779989573295608477537) (((4095 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G039082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b666dfbd2dd0dc82 : q11EdgeS005G039082P07AtanShifted.hi = N3.frac (4615896529794748613736037471351394344340818389800802849109921346742113812924493365557691845302055861079486466101040579761855403272789842457942663579807) (((4095 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G039082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P07AtanShifted_exact : atanS q11EdgeS005G039082P07AtanReduced = q11EdgeS005G039082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G039082P07AtanReduced q11EdgeS005G039082P07AtanRatio q11EdgeS005G039082P07AtanIndex q11EdgeS005G039082P07AtanSeries q11EdgeS005G039082P07AtanShifted
    q11EdgeS005G039082P07AtanIndex_exact q11EdgeS005G039082P07AtanRatio_exact q11EdgeS005G039082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082P07AtanSeries.lo = N3.frac (4615896529604258720863302201790145211837727882237646493268625074349037189048919681167878357032887728639440229195460073369842019491779989573295608477537) (((4095 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_261f60760e1a2ea7
  have hBridge5 : q11EdgeS005G039082P07AtanSeries.hi = N3.frac (4615896529794748613736037471351394344340818389800802849109921346742113812924493365557691845302055861079486466101040579761855403272789842457942663579807) (((4095 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e1eaa6e83ceeffb2
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt8 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt9 : ((0 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) + (4615896529604258720863302201790145211837727882237646493268625074349037189048919681167878357032887728639440229195460073369842019491779989573295608477537 : Int) * 1) * (((4095 * 2 ^ 494 : Nat) : Int) : Int) = (4615896529604258720863302201790145211837727882237646493268625074349037189048919681167878357032887728639440229195460073369842019491779989573295608477537 : Int) * 1 * ((4095 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS005G039082P07AtanSeries.lo) = N3.frac (4615896529604258720863302201790145211837727882237646493268625074349037189048919681167878357032887728639440229195460073369842019491779989573295608477537) (((4095 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt13 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt14 : ((0 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) + (4615896529794748613736037471351394344340818389800802849109921346742113812924493365557691845302055861079486466101040579761855403272789842457942663579807 : Int) * 1) * (((4095 * 2 ^ 494 : Nat) : Int) : Int) = (4615896529794748613736037471351394344340818389800802849109921346742113812924493365557691845302055861079486466101040579761855403272789842457942663579807 : Int) * 1 * ((4095 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS005G039082P07AtanSeries.hi) = N3.frac (4615896529794748613736037471351394344340818389800802849109921346742113812924493365557691845302055861079486466101040579761855403272789842457942663579807) (((4095 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS005G039082P07AtanShifted.lo = N3.frac (4615896529604258720863302201790145211837727882237646493268625074349037189048919681167878357032887728639440229195460073369842019491779989573295608477537) (((4095 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0b43303dc0a81322
  have hBridge17 : q11EdgeS005G039082P07AtanShifted.hi = N3.frac (4615896529794748613736037471351394344340818389800802849109921346742113812924493365557691845302055861079486466101040579761855403272789842457942663579807) (((4095 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b666dfbd2dd0dc82
  have hInt18 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt19 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt20 : (4615896529604258720863302201790145211837727882237646493268625074349037189048919681167878357032887728639440229195460073369842019491779989573295608477537 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) = (4615896529604258720863302201790145211837727882237646493268625074349037189048919681167878357032887728639440229195460073369842019491779989573295608477537 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS005G039082P07AtanSeries.lo) = q11EdgeS005G039082P07AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt23 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt24 : (4615896529794748613736037471351394344340818389800802849109921346742113812924493365557691845302055861079486466101040579761855403272789842457942663579807 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) = (4615896529794748613736037471351394344340818389800802849109921346742113812924493365557691845302055861079486466101040579761855403272789842457942663579807 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS005G039082P07AtanSeries.hi) = q11EdgeS005G039082P07AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS005G039082P07AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_519e083681337c8d : q11EdgeS005G039082P07AtanPositive.lo = N3.frac (6187074255608143217879520651937143449102704958289848142675498361983616878161326679227933136384764210437287249019021293682129435937330855699578363370515143693437608733) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G039082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_40d41c382bf4fefb : q11EdgeS005G039082P07AtanPositive.hi = N3.frac (6187074255611776524266849076971604902441780360170168184873047319845841652370798353957136242171389497966337931296203050186531972514167090936262189475609780200104418531) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G039082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082P07AtanPositive_exact : atanP q11EdgeS005G039082P07AtanMagnitude = q11EdgeS005G039082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G039082P07AtanMagnitude q11EdgeS005G039082P07AtanReduced q11EdgeS005G039082P07AtanShifted q11EdgeS005G039082P07AtanPositive
    q11EdgeS005G039082P07AtanReduced_exact q11EdgeS005G039082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082P07AtanMagnitude = N3.frac (5290895317401434138070653) (116622887546268750000000) := by simp only [q11EdgeS005G039082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (116622887546268750000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 116622887546268750000000 < (5290895317401434138070653 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G039082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G039082P07AtanShifted.lo = N3.frac (4615896529604258720863302201790145211837727882237646493268625074349037189048919681167878357032887728639440229195460073369842019491779989573295608477537) (((4095 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0b43303dc0a81322
  have hBridge24 : q11EdgeS005G039082P07AtanShifted.hi = N3.frac (4615896529794748613736037471351394344340818389800802849109921346742113812924493365557691845302055861079486466101040579761855403272789842457942663579807) (((4095 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b666dfbd2dd0dc82
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : (((78105926513671875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) - (4615896529794748613736037471351394344340818389800802849109921346742113812924493365557691845302055861079486466101040579761855403272789842457942663579807 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 494 : Nat) : Int) : Int) = (6187074255608143217879520651937143449102704958289848142675498361983616878161326679227933136384764210437287249019021293682129435937330855699578363370515143693437608733 : Int) * 100000000000000000000 * ((4095 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G039082P07AtanShifted.hi) = N3.frac (6187074255608143217879520651937143449102704958289848142675498361983616878161326679227933136384764210437287249019021293682129435937330855699578363370515143693437608733) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt42 : (((78105926513671875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt43 : ((314159265358979323847 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) - (4615896529604258720863302201790145211837727882237646493268625074349037189048919681167878357032887728639440229195460073369842019491779989573295608477537 : Int) * 200000000000000000000) * (((78105926513671875 * 2 ^ 494 : Nat) : Int) : Int) = (6187074255611776524266849076971604902441780360170168184873047319845841652370798353957136242171389497966337931296203050186531972514167090936262189475609780200104418531 : Int) * 200000000000000000000 * ((4095 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G039082P07AtanShifted.lo) = N3.frac (6187074255611776524266849076971604902441780360170168184873047319845841652370798353957136242171389497966337931296203050186531972514167090936262189475609780200104418531) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G039082P07AtanPositive.lo = N3.frac (6187074255608143217879520651937143449102704958289848142675498361983616878161326679227933136384764210437287249019021293682129435937330855699578363370515143693437608733) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_519e083681337c8d
  have hBridge46 : q11EdgeS005G039082P07AtanPositive.hi = N3.frac (6187074255611776524266849076971604902441780360170168184873047319845841652370798353957136242171389497966337931296203050186531972514167090936262189475609780200104418531) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_40d41c382bf4fefb
  have hInt47 : (((78105926513671875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (6187074255608143217879520651937143449102704958289848142675498361983616878161326679227933136384764210437287249019021293682129435937330855699578363370515143693437608733 : Int) * ((78105926513671875 * 2 ^ 494 : Nat) : Int) = (6187074255608143217879520651937143449102704958289848142675498361983616878161326679227933136384764210437287249019021293682129435937330855699578363370515143693437608733 : Int) * ((78105926513671875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G039082P07AtanShifted.hi) = q11EdgeS005G039082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((78105926513671875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt52 : (((78105926513671875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt53 : (6187074255611776524266849076971604902441780360170168184873047319845841652370798353957136242171389497966337931296203050186531972514167090936262189475609780200104418531 : Int) * ((78105926513671875 * 2 ^ 494 : Nat) : Int) = (6187074255611776524266849076971604902441780360170168184873047319845841652370798353957136242171389497966337931296203050186531972514167090936262189475609780200104418531 : Int) * ((78105926513671875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G039082P07AtanShifted.lo) = q11EdgeS005G039082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G039082P07AtanValue_exact : atanI q11EdgeS005G039082P07AtanArgument = q11EdgeS005G039082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G039082P07AtanArgument q11EdgeS005G039082P07AtanMagnitude q11EdgeS005G039082P07AtanPositive q11EdgeS005G039082P07AtanValue
    q11EdgeS005G039082P07AtanMagnitude_exact q11EdgeS005G039082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082P07AtanArgument = N3.frac (-5290895317401434138070653) (116622887546268750000000) := by simp only [q11EdgeS005G039082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (116622887546268750000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-5290895317401434138070653 : Int) * 1 < (0 : Int) * 116622887546268750000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G039082P07AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G039082P07AtanPositive.lo = N3.frac (6187074255608143217879520651937143449102704958289848142675498361983616878161326679227933136384764210437287249019021293682129435937330855699578363370515143693437608733) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_519e083681337c8d
  have hBridge10 : q11EdgeS005G039082P07AtanPositive.hi = N3.frac (6187074255611776524266849076971604902441780360170168184873047319845841652370798353957136242171389497966337931296203050186531972514167090936262189475609780200104418531) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_40d41c382bf4fefb
  have hBridge11 : (-q11EdgeS005G039082P07AtanPositive.hi) = N3.frac (-6187074255611776524266849076971604902441780360170168184873047319845841652370798353957136242171389497966337931296203050186531972514167090936262189475609780200104418531) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (6187074255611776524266849076971604902441780360170168184873047319845841652370798353957136242171389497966337931296203050186531972514167090936262189475609780200104418531) (((78105926513671875 * 2 ^ 494 : Nat) : Int)))
  have hInt12 : 0 < ((78105926513671875 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt13 : (-1702877112569 : Int) * ((78105926513671875 * 2 ^ 494 : Nat) : Int) ≤ (-6187074255611776524266849076971604902441780360170168184873047319845841652370798353957136242171389497966337931296203050186531972514167090936262189475609780200104418531 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3639249873105355421942864737529868107658831591362006498916747411204969392337592732395473551227356702610277390596635730513810294108986298655466184397615775810211282944 rfl
  have hInt14 : (-6187074255611776524266849076971604902441780360170168184873047319845841652370798353957136242171389497966337931296203050186531972514167090936262189475609780200104418531 : Int) * 1099511627776 < ((-1702877112569 : Int)+1) * ((78105926513671875 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 355612724877140886653272967471074399228827594329573770698330010565623504683326084602230665036705679233313635322789307222708287268102928947427025202384224189788717055 rfl
  have hBridge15 : (rdn (-q11EdgeS005G039082P07AtanPositive.hi)) = N3.frac (-1702877112569) 1099511627776 := root129_rdn_cert (-1702877112569 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G039082P07AtanPositive.lo) = N3.frac (-6187074255608143217879520651937143449102704958289848142675498361983616878161326679227933136384764210437287249019021293682129435937330855699578363370515143693437608733) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (6187074255608143217879520651937143449102704958289848142675498361983616878161326679227933136384764210437287249019021293682129435937330855699578363370515143693437608733) (((78105926513671875 * 2 ^ 494 : Nat) : Int)))
  have hInt17 : 0 < ((78105926513671875 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt18 : ((-1702877112567 : Int)-1) * ((78105926513671875 * 2 ^ 494 : Nat) : Int) < (-6187074255608143217879520651937143449102704958289848142675498361983616878161326679227933136384764210437287249019021293682129435937330855699578363370515143693437608733 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3639249895263273662901828488902391189003233142134489045848864621284641173787584762164864155793842879354193880643719394717879613997779340116898806769874092882177032191 rfl
  have hInt19 : (-6187074255608143217879520651937143449102704958289848142675498361983616878161326679227933136384764210437287249019021293682129435937330855699578363370515143693437608733 : Int) * 1099511627776 ≤ (-1702877112567 : Int) * ((78105926513671875 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 355612702719222645694309216098551317884426043557091223766212800485951723233334054832840060470219502489397145275705643018638967379309887485994402830125907117822967808 rfl
  have hBridge20 : (rup (-q11EdgeS005G039082P07AtanPositive.lo)) = N3.frac (-1702877112567) 1099511627776 := root129_rup_cert (-1702877112567 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G039082P07AtanValue.lo = N3.frac (-1702877112569) (1099511627776) := by simp only [q11EdgeS005G039082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G039082P07AtanValue.hi = N3.frac (-1702877112567) (1099511627776) := by simp only [q11EdgeS005G039082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1702877112569 : Int) * 1099511627776 = (-1702877112569 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G039082P07AtanPositive.hi)) = q11EdgeS005G039082P07AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1702877112567 : Int) * 1099511627776 = (-1702877112567 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G039082P07AtanPositive.lo)) = q11EdgeS005G039082P07AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G039082P07 : EV := ⟨⟨((253288804345 : Rat) / 274877906944), ((1013155217383 : Rat) / 1099511627776)⟩, ⟨((267229638019 : Rat) / 1099511627776), ((534459276041 : Rat) / 2199023255552)⟩, ⟨((-1702877112569 : Rat) / 1099511627776), ((-1702877112567 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G039082P07AtU_exact : edge q11EdgeS005G039082P07U q11EdgeS005G039082Y = q11EdgeS005G039082P07 := by
  refine q11Edge082_exact q11EdgeS005G039082P07U q11EdgeS005G039082Y q11EdgeS005G039082P07LogArgument q11EdgeS005G039082P07AtanArgument q11EdgeS005G039082P07LogValue q11EdgeS005G039082P07AtanValue q11EdgeS005G039082P07
    q11EdgeS005G039082P07LogArgument_exact q11EdgeS005G039082P07AtanArgument_exact q11EdgeS005G039082P07LogValue_exact q11EdgeS005G039082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082P07U = N3.frac (-5290895317401434138070653) (4150324021644788376780625) := by simp only [q11EdgeS005G039082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (4150324021644788376780625 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-5290895317401434138070653 : Int) * 1 < (0 : Int) * 4150324021644788376780625 := by decide +kernel
  have hBridge19 : q11EdgeS005G039082P07U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (6640518434631661402849 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 6640518434631661402849 ≤ (186596620074030000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G039082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G039082P07LogValue.lo = N3.frac (267229638019) (549755813888) := by simp only [q11EdgeS005G039082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G039082P07LogValue.hi = N3.frac (534459276041) (1099511627776) := by simp only [q11EdgeS005G039082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (267229638019 : Int) * (1099511627776 : Int) = (267229638019 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P07LogValue.lo) = N3.frac (267229638019) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (534459276041 : Int) * (2199023255552 : Int) = (534459276041 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P07LogValue.hi) = N3.frac (534459276041) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G039082P07AtanValue.lo = N3.frac (-1702877112569) (1099511627776) := by simp only [q11EdgeS005G039082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G039082P07AtanValue.hi = N3.frac (-1702877112567) (1099511627776) := by simp only [q11EdgeS005G039082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((534459276041 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1664563979511 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1664563979511) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (4150324021644788376780625 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (9126659041672991850042219592417280000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-5290895317401434138070653 : Int) * (-1664563979511 : Int) * (9126659041672991850042219592417280000 : Int) = (8807033764709846656365454385362390683 : Int) * 4150324021644788376780625 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G039082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P07LogValue.hi) - (1 : Rat))) = N3.frac (8807033764709846656365454385362390683) (9126659041672991850042219592417280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (6640518434631661402849 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (57041619010456199062763872452608 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (186596620074030000000 : Int) * (-1702877112569 : Int) * (57041619010456199062763872452608 : Int) = (-2482430575053116479870961484375 : Int) * 6640518434631661402849 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G039082Y * q11EdgeS005G039082P07AtanValue.lo) = N3.frac (-2482430575053116479870961484375) (57041619010456199062763872452608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (9126659041672991850042219592417280000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (57041619010456199062763872452608 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (702050695513307065387863045570560000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((8807033764709846656365454385362390683 : Int) * 57041619010456199062763872452608 + (-2482430575053116479870961484375 : Int) * 9126659041672991850042219592417280000) * (702050695513307065387863045570560000 : Int) = (646911144053949847660469272912491591 : Int) * 9126659041672991850042219592417280000 * 57041619010456199062763872452608 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G039082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G039082Y * q11EdgeS005G039082P07AtanValue.lo)) = N3.frac (646911144053949847660469272912491591) (702050695513307065387863045570560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((267229638019 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-832281989757 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P07LogValue.lo) - (1 : Rat)) = N3.frac (-832281989757) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (4150324021644788376780625 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (4563329520836495925021109796208640000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-5290895317401434138070653 : Int) * (-832281989757 : Int) * (4563329520836495925021109796208640000 : Int) = (4403516882362859671158829343888301321 : Int) * 4150324021644788376780625 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G039082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P07LogValue.lo) - (1 : Rat))) = N3.frac (4403516882362859671158829343888301321) (4563329520836495925021109796208640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (6640518434631661402849 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (57041619010456199062763872452608 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (186596620074030000000 : Int) * (-1702877112567 : Int) * (57041619010456199062763872452608 : Int) = (-2482430575050200907682304765625 : Int) * 6640518434631661402849 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G039082Y * q11EdgeS005G039082P07AtanValue.hi) = N3.frac (-2482430575050200907682304765625) (57041619010456199062763872452608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (4563329520836495925021109796208640000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (57041619010456199062763872452608 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (4563329520836495925021109796208640000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((4403516882362859671158829343888301321 : Int) * 57041619010456199062763872452608 + (-2482430575050200907682304765625 : Int) * 4563329520836495925021109796208640000) * (4563329520836495925021109796208640000 : Int) = (4204922436358843598544244962638301321 : Int) * 4563329520836495925021109796208640000 * 57041619010456199062763872452608 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G039082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G039082Y * q11EdgeS005G039082P07AtanValue.hi)) = N3.frac (4204922436358843598544244962638301321) (4563329520836495925021109796208640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (702050695513307065387863045570560000 : Nat) := by decide +kernel
  have hInt79 : (1013155217380 : Int) * 702050695513307065387863045570560000 ≤ (646911144053949847660469272912491591 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (646911144053949847660469272912491591 : Int) * 1099511627776 < ((1013155217380 : Int)+1) * 702050695513307065387863045570560000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G039082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G039082Y * q11EdgeS005G039082P07AtanValue.lo))) = N3.frac (1013155217380) 1099511627776 := root129_rdn_cert (1013155217380 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (4563329520836495925021109796208640000 : Nat) := by decide +kernel
  have hInt83 : ((1013155217383 : Int)-1) * 4563329520836495925021109796208640000 < (4204922436358843598544244962638301321 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (4204922436358843598544244962638301321 : Int) * 1099511627776 ≤ (1013155217383 : Int) * 4563329520836495925021109796208640000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G039082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G039082Y * q11EdgeS005G039082P07AtanValue.hi))) = N3.frac (1013155217383) 1099511627776 := root129_rup_cert (1013155217383 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G039082P07.g.lo = N3.frac (253288804345) (274877906944) := by simp only [q11EdgeS005G039082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1013155217380 : Int) * 274877906944 = (253288804345 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G039082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G039082Y * q11EdgeS005G039082P07AtanValue.lo))) = q11EdgeS005G039082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G039082P07.g.hi = N3.frac (1013155217383) (1099511627776) := by simp only [q11EdgeS005G039082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1013155217383 : Int) * 1099511627776 = (1013155217383 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G039082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G039082Y * q11EdgeS005G039082P07AtanValue.hi))) = q11EdgeS005G039082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G039082P07.l.lo = N3.frac (267229638019) (1099511627776) := by simp only [q11EdgeS005G039082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (267229638019 : Int) * 1099511627776 = (267229638019 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P07LogValue.lo) = q11EdgeS005G039082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G039082P07.l.hi = N3.frac (534459276041) (2199023255552) := by simp only [q11EdgeS005G039082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (534459276041 : Int) * 2199023255552 = (534459276041 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082P07LogValue.hi) = q11EdgeS005G039082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G039082P07.a.lo = N3.frac (-1702877112569) (1099511627776) := by simp only [q11EdgeS005G039082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-1702877112569 : Int) * 1099511627776 = (-1702877112569 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G039082P07AtanValue.lo = q11EdgeS005G039082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G039082P07.a.hi = N3.frac (-1702877112567) (1099511627776) := by simp only [q11EdgeS005G039082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-1702877112567 : Int) * 1099511627776 = (-1702877112567 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G039082P07AtanValue.hi = q11EdgeS005G039082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G039082P07_exact : edge (q11EdgeS005G039082X - pinnedEdge 7) q11EdgeS005G039082Y = q11EdgeS005G039082P07 := by
  rw [q11EdgeS005G039082P07U_exact]
  exact q11EdgeS005G039082P07AtU_exact

end Li2Lean.P0.Q11Data
end
