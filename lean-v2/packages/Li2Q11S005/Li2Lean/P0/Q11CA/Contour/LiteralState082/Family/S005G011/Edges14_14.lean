/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G011.Coordinates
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

def q11EdgeS005G011082E0U : Rat := ((685703863691710129849 : Rat) / 753885727751597005000)
def q11EdgeS005G011082E0LogArgument : Rat := ((1193524443338661215056000967109720440762801 : Rat) / 568343690507555038615793327924970025000000)
def q11EdgeS005G011082E0AtanArgument : Rat := ((685703863691710129849 : Rat) / 850490831612500000000)
theorem q11EdgeS005G011082E0U_exact : q11EdgeS005G011082X = q11EdgeS005G011082E0U := by
  have hBridge1 : q11EdgeS005G011082X = N3.frac (685703863691710129849) (753885727751597005000) := by simp only [q11EdgeS005G011082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082E0U = N3.frac (685703863691710129849) (753885727751597005000) := by simp only [q11EdgeS005G011082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (685703863691710129849 : Int) * 753885727751597005000 = (685703863691710129849 : Int) * 753885727751597005000 := by decide +kernel
  have hBridge6 : q11EdgeS005G011082X = q11EdgeS005G011082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS005G011082E0LogArgument_exact : q11EdgeS005G011082E0U ^ 2 + q11EdgeS005G011082Y ^ 2 = q11EdgeS005G011082E0LogArgument := by
  have hBridge1 : q11EdgeS005G011082E0U = N3.frac (685703863691710129849) (753885727751597005000) := by simp only [q11EdgeS005G011082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (568343690507555038615793327924970025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (685703863691710129849 : Int) * (685703863691710129849 : Int) * (568343690507555038615793327924970025000000 : Int) = (470189788681739385705844717109720440762801 : Int) * 753885727751597005000 * 753885727751597005000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082E0U * q11EdgeS005G011082E0U) = N3.frac (470189788681739385705844717109720440762801) (568343690507555038615793327924970025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082E0U ^ 2) = (q11EdgeS005G011082E0U * q11EdgeS005G011082E0U) := pow_two q11EdgeS005G011082E0U
  have hBridge8 : (q11EdgeS005G011082E0U ^ 2) = N3.frac (470189788681739385705844717109720440762801) (568343690507555038615793327924970025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082Y = N3.frac (170098166322500000) (150777145550319401) := by simp only [q11EdgeS005G011082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (150777145550319401 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (150777145550319401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (22733747620302201544631733116998801 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (170098166322500000 : Int) * (170098166322500000 : Int) * (22733747620302201544631733116998801 : Int) = (28933386186276873174006250000000000 : Int) * 150777145550319401 * 150777145550319401 := by decide +kernel
  have hBridge14 : (q11EdgeS005G011082Y * q11EdgeS005G011082Y) = N3.frac (28933386186276873174006250000000000) (22733747620302201544631733116998801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G011082Y ^ 2) = (q11EdgeS005G011082Y * q11EdgeS005G011082Y) := pow_two q11EdgeS005G011082Y
  have hBridge16 : (q11EdgeS005G011082Y ^ 2) = N3.frac (28933386186276873174006250000000000) (22733747620302201544631733116998801) := hBridge15.trans hBridge14
  have hInt17 : (568343690507555038615793327924970025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (22733747620302201544631733116998801 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (568343690507555038615793327924970025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((470189788681739385705844717109720440762801 : Int) * 22733747620302201544631733116998801 + (28933386186276873174006250000000000 : Int) * 568343690507555038615793327924970025000000) * (568343690507555038615793327924970025000000 : Int) = (1193524443338661215056000967109720440762801 : Int) * 568343690507555038615793327924970025000000 * 22733747620302201544631733116998801 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G011082E0U ^ 2) + (q11EdgeS005G011082Y ^ 2)) = N3.frac (1193524443338661215056000967109720440762801) (568343690507555038615793327924970025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G011082E0LogArgument = N3.frac (1193524443338661215056000967109720440762801) (568343690507555038615793327924970025000000) := by simp only [q11EdgeS005G011082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (568343690507555038615793327924970025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (568343690507555038615793327924970025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1193524443338661215056000967109720440762801 : Int) * 568343690507555038615793327924970025000000 = (1193524443338661215056000967109720440762801 : Int) * 568343690507555038615793327924970025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G011082E0U ^ 2) + (q11EdgeS005G011082Y ^ 2)) = q11EdgeS005G011082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G011082E0AtanArgument_exact : q11EdgeS005G011082E0U / q11EdgeS005G011082Y = q11EdgeS005G011082E0AtanArgument := by
  have hBridge1 : q11EdgeS005G011082E0U = N3.frac (685703863691710129849) (753885727751597005000) := by simp only [q11EdgeS005G011082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082Y = N3.frac (170098166322500000) (150777145550319401) := by simp only [q11EdgeS005G011082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (150777145550319401 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (170098166322500000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (685703863691710129849 : Int) * 150777145550319401 * (850490831612500000000 : Int) = (685703863691710129849 : Int) * 753885727751597005000 * (170098166322500000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082E0U / q11EdgeS005G011082Y) = N3.frac (685703863691710129849) (850490831612500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G011082E0AtanArgument = N3.frac (685703863691710129849) (850490831612500000000) := by simp only [q11EdgeS005G011082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (685703863691710129849 : Int) * 850490831612500000000 = (685703863691710129849 : Int) * 850490831612500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G011082E0U / q11EdgeS005G011082Y) = q11EdgeS005G011082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G011082E0LogK : Int := 1
def q11EdgeS005G011082E0LogDown : Rat := ((1154489814353 : Rat) / 1099511627776)
def q11EdgeS005G011082E0LogUp : Rat := ((577244907177 : Rat) / 549755813888)
def q11EdgeS005G011082E0LogY : Rat := ((54978186577 : Rat) / 2254001442129)
theorem q11EdgeS005G011082E0LogK_exact : logRed q11EdgeS005G011082E0LogArgument = q11EdgeS005G011082E0LogK := by
  have hBridge1 : q11EdgeS005G011082E0LogArgument = N3.frac (1193524443338661215056000967109720440762801) (568343690507555038615793327924970025000000) := by simp only [q11EdgeS005G011082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (568343690507555038615793327924970025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-4556854324799667735702298400519078922799 : Int) * 1193524443338661215056000967109720440762801 + (9569415676146398669917390782416918550918 : Int) * 568343690507555038615793327924970025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G011082E0LogArgument.num = (1193524443338661215056000967109720440762801 : Int) ∧ q11EdgeS005G011082E0LogArgument.den = (568343690507555038615793327924970025000000 : Nat) := N3.canonical hInt2 (-4556854324799667735702298400519078922799) (9569415676146398669917390782416918550918) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 1193524443338661215056000967109720440762801 := by decide +kernel
  have hInt6 : (1193524443338661215056000967109720440762801 : Nat) < 2 ^ (139 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 1193524443338661215056000967109720440762801 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 568343690507555038615793327924970025000000 := by decide +kernel
  have hInt9 : (568343690507555038615793327924970025000000 : Nat) < 2 ^ (138 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 568343690507555038615793327924970025000000 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (568343690507555038615793327924970025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1136687381015110077231586655849940050000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1193524443338661215056000967109720440762801 : Int) * 1 * (1136687381015110077231586655849940050000000 : Int) = (1193524443338661215056000967109720440762801 : Int) * 568343690507555038615793327924970025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G011082E0LogArgument / pow2z (1 : Int)) = N3.frac (1193524443338661215056000967109720440762801) (1136687381015110077231586655849940050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1136687381015110077231586655849940050000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (1193524443338661215056000967109720440762801 : Int) * 3 ≤ (4 : Int) * 1136687381015110077231586655849940050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G011082E0LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (1136687381015110077231586655849940050000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 1136687381015110077231586655849940050000000 ≤ (1193524443338661215056000967109720440762801 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G011082E0LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 138 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G011082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G011082E0LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1193524443338661215056000967109720440762801 : Int) - (Nat.log2 568343690507555038615793327924970025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G011082E0LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G011082E0LogDown_exact : rdn (q11EdgeS005G011082E0LogArgument / pow2z q11EdgeS005G011082E0LogK) = q11EdgeS005G011082E0LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G011082E0LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G011082E0LogK]
  have hBridge8 : pow2z q11EdgeS005G011082E0LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082E0LogArgument = N3.frac (1193524443338661215056000967109720440762801) (568343690507555038615793327924970025000000) := by simp only [q11EdgeS005G011082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (568343690507555038615793327924970025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1136687381015110077231586655849940050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1193524443338661215056000967109720440762801 : Int) * 1 * (1136687381015110077231586655849940050000000 : Int) = (1193524443338661215056000967109720440762801 : Int) * 568343690507555038615793327924970025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082E0LogArgument / pow2z q11EdgeS005G011082E0LogK) = N3.frac (1193524443338661215056000967109720440762801) (1136687381015110077231586655849940050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1136687381015110077231586655849940050000000 : Nat) := by decide +kernel
  have hInt17 : (1154489814353 : Int) * 1136687381015110077231586655849940050000000 ≤ (1193524443338661215056000967109720440762801 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1193524443338661215056000967109720440762801 : Int) * 1099511627776 < ((1154489814353 : Int)+1) * 1136687381015110077231586655849940050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G011082E0LogArgument / pow2z q11EdgeS005G011082E0LogK)) = N3.frac (1154489814353) 1099511627776 := root129_rdn_cert (1154489814353 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G011082E0LogDown = N3.frac (1154489814353) (1099511627776) := by simp only [q11EdgeS005G011082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1154489814353 : Int) * 1099511627776 = (1154489814353 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G011082E0LogArgument / pow2z q11EdgeS005G011082E0LogK)) = q11EdgeS005G011082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G011082E0LogUp_exact : rup (q11EdgeS005G011082E0LogArgument / pow2z q11EdgeS005G011082E0LogK) = q11EdgeS005G011082E0LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G011082E0LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G011082E0LogK]
  have hBridge8 : pow2z q11EdgeS005G011082E0LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082E0LogArgument = N3.frac (1193524443338661215056000967109720440762801) (568343690507555038615793327924970025000000) := by simp only [q11EdgeS005G011082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (568343690507555038615793327924970025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1136687381015110077231586655849940050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1193524443338661215056000967109720440762801 : Int) * 1 * (1136687381015110077231586655849940050000000 : Int) = (1193524443338661215056000967109720440762801 : Int) * 568343690507555038615793327924970025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082E0LogArgument / pow2z q11EdgeS005G011082E0LogK) = N3.frac (1193524443338661215056000967109720440762801) (1136687381015110077231586655849940050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1136687381015110077231586655849940050000000 : Nat) := by decide +kernel
  have hInt17 : ((1154489814354 : Int)-1) * 1136687381015110077231586655849940050000000 < (1193524443338661215056000967109720440762801 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1193524443338661215056000967109720440762801 : Int) * 1099511627776 ≤ (1154489814354 : Int) * 1136687381015110077231586655849940050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G011082E0LogArgument / pow2z q11EdgeS005G011082E0LogK)) = N3.frac (1154489814354) 1099511627776 := root129_rup_cert (1154489814354 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G011082E0LogUp = N3.frac (577244907177) (549755813888) := by simp only [q11EdgeS005G011082E0LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1154489814354 : Int) * 549755813888 = (577244907177 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G011082E0LogArgument / pow2z q11EdgeS005G011082E0LogK)) = q11EdgeS005G011082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G011082E0LogY_exact : logCoordinate q11EdgeS005G011082E0LogDown = q11EdgeS005G011082E0LogY := by
  have hBridge1 : q11EdgeS005G011082E0LogDown = N3.frac (1154489814353) (1099511627776) := by simp only [q11EdgeS005G011082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1154489814353 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (54978186577 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G011082E0LogDown - (1 : Rat)) = N3.frac (54978186577) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1154489814353 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2254001442129 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G011082E0LogDown + (1 : Rat)) = N3.frac (2254001442129) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2254001442129 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2254001442129 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (54978186577 : Int) * 1099511627776 * (2254001442129 : Int) = (54978186577 : Int) * 1099511627776 * (2254001442129 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G011082E0LogDown - (1 : Rat)) / (q11EdgeS005G011082E0LogDown + (1 : Rat))) = N3.frac (54978186577) (2254001442129) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G011082E0LogDown = ((q11EdgeS005G011082E0LogDown - (1 : Rat)) / (q11EdgeS005G011082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G011082E0LogDown = N3.frac (54978186577) (2254001442129) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G011082E0LogY = N3.frac (54978186577) (2254001442129) := by simp only [q11EdgeS005G011082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2254001442129 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2254001442129 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (54978186577 : Int) * 2254001442129 = (54978186577 : Int) * 2254001442129 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G011082E0LogDown = q11EdgeS005G011082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G011082E0LogH0 : Rat := ((1303433184746130807098187418359540664174422908781130957631960788730225307396230653686104098290731101088730555940494724112067212 : Rat) / 1303174655977027562235903262128370374840456230025096284856076750811145453233321969772703012216655797939473685787627746380692385)
def q11EdgeS005G011082E0LogH1 : Rat := ((85531887656858667441408548674317570035449612119734101699292038369345378278909055218294509181514282763 : Rat) / 256504061479866018634476495214272581116503536067298672458802418189651088033977788656338179852268201985)
def q11EdgeS005G011082E0LogH2 : Rat := ((10101839522907176281280431015904353957980923251572367027922846396908206749792 : Rat) / 50487732595090241347090973475948375852762152868658638877627426516724312127585)
def q11EdgeS005G011082E0LogH3 : Rat := ((284060244149242554224907259287962564774082238165495 : Rat) / 1987501584097465993003565426720089266727008876765837)
def q11EdgeS005G011082E0LogH4 : Rat := ((6212550102367709767041268 : Rat) / 55885747512315729096579051)
def q11EdgeS005G011082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G011082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G011082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G011082E0LogP1 : Rat := ((3022600999295422976929 : Rat) / 5080522501119611736052641)
def q11EdgeS005G011082E0LogP2 : Rat := ((9136116800941689571473573439439592466271041 : Rat) / 25811708884382675233812538009351808658792323074881)
def q11EdgeS005G011082E0LogP3 : Rat := ((27614835772206053862389151023897695571436472235222310956003813089 : Rat) / 131136967779455172330106424612852924292888708749762698383447861082400810721)
def q11EdgeS005G011082E0LogP4 : Rat := ((83468630200449011829535809361217769011774582489675462491241000321362254319227675223681 : Rat) / 666244315532119528920718169387720989912996197577399149243642644648444384503838412094384882733164161)
def q11EdgeS005G011082E0LogP5 : Rat := ((252292365053697304618520236148648185961239474998211293724008077857356165848706318883146367156022816977455649 : Rat) / 3384869236303967694119229252281481493092094103961289051574225326782195982424212908500527304458846228414217365682149990599201)
def q11EdgeS005G011082E0LogP6 : Rat := ((762579154725911123124167844353086508255841937263593930733909893757809407271372768650269038176927621734115497148921820707647721921 : Rat) / 17196904318389864031215324294043267476502960469494729110415836430344237456053518759628710313798196111475516270424803431796720754056529169478068539841)
theorem q11EdgeS005G011082E0LogH6_exact : hsum (q11EdgeS005G011082E0LogY ^ 2) 6 0 = q11EdgeS005G011082E0LogH6 := by
  have hBridge1 : q11EdgeS005G011082E0LogY = N3.frac (54978186577) (2254001442129) := by simp only [q11EdgeS005G011082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2254001442129 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2254001442129 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5080522501119611736052641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (54978186577 : Int) * (54978186577 : Int) * (5080522501119611736052641 : Int) = (3022600999295422976929 : Int) * 2254001442129 * 2254001442129 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082E0LogY * q11EdgeS005G011082E0LogY) = N3.frac (3022600999295422976929) (5080522501119611736052641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082E0LogY ^ 2) = (q11EdgeS005G011082E0LogY * q11EdgeS005G011082E0LogY) := pow_two q11EdgeS005G011082E0LogY
  have hBridge8 : (q11EdgeS005G011082E0LogY ^ 2) = N3.frac (3022600999295422976929) (5080522501119611736052641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082E0LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G011082E0LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G011082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G011082E0LogH5_exact : hsum (q11EdgeS005G011082E0LogY ^ 2) 5 1 = q11EdgeS005G011082E0LogH5 := by
  have hBridge1 : q11EdgeS005G011082E0LogY = N3.frac (54978186577) (2254001442129) := by simp only [q11EdgeS005G011082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2254001442129 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2254001442129 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5080522501119611736052641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (54978186577 : Int) * (54978186577 : Int) * (5080522501119611736052641 : Int) = (3022600999295422976929 : Int) * 2254001442129 * 2254001442129 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082E0LogY * q11EdgeS005G011082E0LogY) = N3.frac (3022600999295422976929) (5080522501119611736052641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082E0LogY ^ 2) = (q11EdgeS005G011082E0LogY * q11EdgeS005G011082E0LogY) := pow_two q11EdgeS005G011082E0LogY
  have hBridge8 : (q11EdgeS005G011082E0LogY ^ 2) = N3.frac (3022600999295422976929) (5080522501119611736052641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082E0LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G011082E0LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G011082E0LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G011082E0LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5080522501119611736052641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3022600999295422976929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5080522501119611736052641 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G011082E0LogY ^ 2) * q11EdgeS005G011082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G011082E0LogY ^ 2) * q11EdgeS005G011082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G011082E0LogY ^ 2) * q11EdgeS005G011082E0LogH6)) = q11EdgeS005G011082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G011082E0LogY ^ 2) 5 0 q11EdgeS005G011082E0LogH6 q11EdgeS005G011082E0LogH5 q11EdgeS005G011082E0LogH6_exact hBridge32
theorem q11EdgeS005G011082E0LogH4_exact : hsum (q11EdgeS005G011082E0LogY ^ 2) 4 2 = q11EdgeS005G011082E0LogH4 := by
  have hBridge1 : q11EdgeS005G011082E0LogY = N3.frac (54978186577) (2254001442129) := by simp only [q11EdgeS005G011082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2254001442129 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2254001442129 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5080522501119611736052641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (54978186577 : Int) * (54978186577 : Int) * (5080522501119611736052641 : Int) = (3022600999295422976929 : Int) * 2254001442129 * 2254001442129 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082E0LogY * q11EdgeS005G011082E0LogY) = N3.frac (3022600999295422976929) (5080522501119611736052641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082E0LogY ^ 2) = (q11EdgeS005G011082E0LogY * q11EdgeS005G011082E0LogY) := pow_two q11EdgeS005G011082E0LogY
  have hBridge8 : (q11EdgeS005G011082E0LogY ^ 2) = N3.frac (3022600999295422976929) (5080522501119611736052641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082E0LogH4 = N3.frac (6212550102367709767041268) (55885747512315729096579051) := by simp only [q11EdgeS005G011082E0LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G011082E0LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G011082E0LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5080522501119611736052641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (55885747512315729096579051 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3022600999295422976929 : Int) * (1 : Int) * (55885747512315729096579051 : Int) = (3022600999295422976929 : Int) * 5080522501119611736052641 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G011082E0LogY ^ 2) * q11EdgeS005G011082E0LogH5) = N3.frac (3022600999295422976929) (55885747512315729096579051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (55885747512315729096579051 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (55885747512315729096579051 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 55885747512315729096579051 + (3022600999295422976929 : Int) * 9) * (55885747512315729096579051 : Int) = (6212550102367709767041268 : Int) * 9 * 55885747512315729096579051 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G011082E0LogY ^ 2) * q11EdgeS005G011082E0LogH5)) = N3.frac (6212550102367709767041268) (55885747512315729096579051) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (55885747512315729096579051 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (55885747512315729096579051 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (6212550102367709767041268 : Int) * 55885747512315729096579051 = (6212550102367709767041268 : Int) * 55885747512315729096579051 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G011082E0LogY ^ 2) * q11EdgeS005G011082E0LogH5)) = q11EdgeS005G011082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G011082E0LogY ^ 2) 4 1 q11EdgeS005G011082E0LogH5 q11EdgeS005G011082E0LogH4 q11EdgeS005G011082E0LogH5_exact hBridge32
theorem q11EdgeS005G011082E0LogH3_exact : hsum (q11EdgeS005G011082E0LogY ^ 2) 3 3 = q11EdgeS005G011082E0LogH3 := by
  have hBridge1 : q11EdgeS005G011082E0LogY = N3.frac (54978186577) (2254001442129) := by simp only [q11EdgeS005G011082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2254001442129 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2254001442129 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5080522501119611736052641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (54978186577 : Int) * (54978186577 : Int) * (5080522501119611736052641 : Int) = (3022600999295422976929 : Int) * 2254001442129 * 2254001442129 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082E0LogY * q11EdgeS005G011082E0LogY) = N3.frac (3022600999295422976929) (5080522501119611736052641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082E0LogY ^ 2) = (q11EdgeS005G011082E0LogY * q11EdgeS005G011082E0LogY) := pow_two q11EdgeS005G011082E0LogY
  have hBridge8 : (q11EdgeS005G011082E0LogY ^ 2) = N3.frac (3022600999295422976929) (5080522501119611736052641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082E0LogH3 = N3.frac (284060244149242554224907259287962564774082238165495) (1987501584097465993003565426720089266727008876765837) := by simp only [q11EdgeS005G011082E0LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G011082E0LogH4 = N3.frac (6212550102367709767041268) (55885747512315729096579051) := by simp only [q11EdgeS005G011082E0LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5080522501119611736052641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (55885747512315729096579051 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (283928797728209427571937918102869895246715553823691 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3022600999295422976929 : Int) * (6212550102367709767041268 : Int) * (283928797728209427571937918102869895246715553823691 : Int) = (18778060147589521852763026441809932480954905972 : Int) * 5080522501119611736052641 * 55885747512315729096579051 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G011082E0LogY ^ 2) * q11EdgeS005G011082E0LogH4) = N3.frac (18778060147589521852763026441809932480954905972) (283928797728209427571937918102869895246715553823691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (283928797728209427571937918102869895246715553823691 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1987501584097465993003565426720089266727008876765837 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 283928797728209427571937918102869895246715553823691 + (18778060147589521852763026441809932480954905972 : Int) * 7) * (1987501584097465993003565426720089266727008876765837 : Int) = (284060244149242554224907259287962564774082238165495 : Int) * 7 * 283928797728209427571937918102869895246715553823691 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G011082E0LogY ^ 2) * q11EdgeS005G011082E0LogH4)) = N3.frac (284060244149242554224907259287962564774082238165495) (1987501584097465993003565426720089266727008876765837) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1987501584097465993003565426720089266727008876765837 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1987501584097465993003565426720089266727008876765837 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (284060244149242554224907259287962564774082238165495 : Int) * 1987501584097465993003565426720089266727008876765837 = (284060244149242554224907259287962564774082238165495 : Int) * 1987501584097465993003565426720089266727008876765837 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G011082E0LogY ^ 2) * q11EdgeS005G011082E0LogH4)) = q11EdgeS005G011082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G011082E0LogY ^ 2) 3 2 q11EdgeS005G011082E0LogH4 q11EdgeS005G011082E0LogH3 q11EdgeS005G011082E0LogH4_exact hBridge32
theorem q11EdgeS005G011082E0LogH2_exact : hsum (q11EdgeS005G011082E0LogY ^ 2) 2 4 = q11EdgeS005G011082E0LogH2 := by
  have hBridge1 : q11EdgeS005G011082E0LogY = N3.frac (54978186577) (2254001442129) := by simp only [q11EdgeS005G011082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2254001442129 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2254001442129 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5080522501119611736052641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (54978186577 : Int) * (54978186577 : Int) * (5080522501119611736052641 : Int) = (3022600999295422976929 : Int) * 2254001442129 * 2254001442129 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082E0LogY * q11EdgeS005G011082E0LogY) = N3.frac (3022600999295422976929) (5080522501119611736052641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082E0LogY ^ 2) = (q11EdgeS005G011082E0LogY * q11EdgeS005G011082E0LogY) := pow_two q11EdgeS005G011082E0LogY
  have hBridge8 : (q11EdgeS005G011082E0LogY ^ 2) = N3.frac (3022600999295422976929) (5080522501119611736052641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082E0LogH2 = N3.frac (10101839522907176281280431015904353957980923251572367027922846396908206749792) (50487732595090241347090973475948375852762152868658638877627426516724312127585) := by simp only [q11EdgeS005G011082E0LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G011082E0LogH3 = N3.frac (284060244149242554224907259287962564774082238165495) (1987501584097465993003565426720089266727008876765837) := by simp only [q11EdgeS005G011082E0LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5080522501119611736052641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1987501584097465993003565426720089266727008876765837 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (10097546519018048269418194695189675170552430573731727775525485303344862425517 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3022600999295422976929 : Int) * (284060244149242554224907259287962564774082238165495 : Int) * (10097546519018048269418194695189675170552430573731727775525485303344862425517 : Int) = (858600777825602372447264142935757485698535568127850479472218712668864855 : Int) * 5080522501119611736052641 * 1987501584097465993003565426720089266727008876765837 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G011082E0LogY ^ 2) * q11EdgeS005G011082E0LogH3) = N3.frac (858600777825602372447264142935757485698535568127850479472218712668864855) (10097546519018048269418194695189675170552430573731727775525485303344862425517) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (10097546519018048269418194695189675170552430573731727775525485303344862425517 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (50487732595090241347090973475948375852762152868658638877627426516724312127585 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 10097546519018048269418194695189675170552430573731727775525485303344862425517 + (858600777825602372447264142935757485698535568127850479472218712668864855 : Int) * 5) * (50487732595090241347090973475948375852762152868658638877627426516724312127585 : Int) = (10101839522907176281280431015904353957980923251572367027922846396908206749792 : Int) * 5 * 10097546519018048269418194695189675170552430573731727775525485303344862425517 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G011082E0LogY ^ 2) * q11EdgeS005G011082E0LogH3)) = N3.frac (10101839522907176281280431015904353957980923251572367027922846396908206749792) (50487732595090241347090973475948375852762152868658638877627426516724312127585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (50487732595090241347090973475948375852762152868658638877627426516724312127585 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (50487732595090241347090973475948375852762152868658638877627426516724312127585 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (10101839522907176281280431015904353957980923251572367027922846396908206749792 : Int) * 50487732595090241347090973475948375852762152868658638877627426516724312127585 = (10101839522907176281280431015904353957980923251572367027922846396908206749792 : Int) * 50487732595090241347090973475948375852762152868658638877627426516724312127585 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G011082E0LogY ^ 2) * q11EdgeS005G011082E0LogH3)) = q11EdgeS005G011082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G011082E0LogY ^ 2) 2 3 q11EdgeS005G011082E0LogH3 q11EdgeS005G011082E0LogH2 q11EdgeS005G011082E0LogH3_exact hBridge32
theorem q11EdgeS005G011082E0LogH1_exact : hsum (q11EdgeS005G011082E0LogY ^ 2) 1 5 = q11EdgeS005G011082E0LogH1 := by
  have hBridge1 : q11EdgeS005G011082E0LogY = N3.frac (54978186577) (2254001442129) := by simp only [q11EdgeS005G011082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2254001442129 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2254001442129 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5080522501119611736052641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (54978186577 : Int) * (54978186577 : Int) * (5080522501119611736052641 : Int) = (3022600999295422976929 : Int) * 2254001442129 * 2254001442129 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082E0LogY * q11EdgeS005G011082E0LogY) = N3.frac (3022600999295422976929) (5080522501119611736052641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082E0LogY ^ 2) = (q11EdgeS005G011082E0LogY * q11EdgeS005G011082E0LogY) := pow_two q11EdgeS005G011082E0LogY
  have hBridge8 : (q11EdgeS005G011082E0LogY ^ 2) = N3.frac (3022600999295422976929) (5080522501119611736052641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082E0LogH1 = N3.frac (85531887656858667441408548674317570035449612119734101699292038369345378278909055218294509181514282763) (256504061479866018634476495214272581116503536067298672458802418189651088033977788656338179852268201985) := by simp only [q11EdgeS005G011082E0LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G011082E0LogH2 = N3.frac (10101839522907176281280431015904353957980923251572367027922846396908206749792) (50487732595090241347090973475948375852762152868658638877627426516724312127585) := by simp only [q11EdgeS005G011082E0LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5080522501119611736052641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (50487732595090241347090973475948375852762152868658638877627426516724312127585 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (256504061479866018634476495214272581116503536067298672458802418189651088033977788656338179852268201985 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3022600999295422976929 : Int) * (10101839522907176281280431015904353957980923251572367027922846396908206749792 : Int) * (256504061479866018634476495214272581116503536067298672458802418189651088033977788656338179852268201985 : Int) = (30533830236661229916383602893376329948433430634544213024565639461682267583125666181782564091548768 : Int) * 5080522501119611736052641 * 50487732595090241347090973475948375852762152868658638877627426516724312127585 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G011082E0LogY ^ 2) * q11EdgeS005G011082E0LogH2) = N3.frac (30533830236661229916383602893376329948433430634544213024565639461682267583125666181782564091548768) (256504061479866018634476495214272581116503536067298672458802418189651088033977788656338179852268201985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (256504061479866018634476495214272581116503536067298672458802418189651088033977788656338179852268201985 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (256504061479866018634476495214272581116503536067298672458802418189651088033977788656338179852268201985 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 256504061479866018634476495214272581116503536067298672458802418189651088033977788656338179852268201985 + (30533830236661229916383602893376329948433430634544213024565639461682267583125666181782564091548768 : Int) * 3) * (256504061479866018634476495214272581116503536067298672458802418189651088033977788656338179852268201985 : Int) = (85531887656858667441408548674317570035449612119734101699292038369345378278909055218294509181514282763 : Int) * 3 * 256504061479866018634476495214272581116503536067298672458802418189651088033977788656338179852268201985 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G011082E0LogY ^ 2) * q11EdgeS005G011082E0LogH2)) = N3.frac (85531887656858667441408548674317570035449612119734101699292038369345378278909055218294509181514282763) (256504061479866018634476495214272581116503536067298672458802418189651088033977788656338179852268201985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (256504061479866018634476495214272581116503536067298672458802418189651088033977788656338179852268201985 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (256504061479866018634476495214272581116503536067298672458802418189651088033977788656338179852268201985 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (85531887656858667441408548674317570035449612119734101699292038369345378278909055218294509181514282763 : Int) * 256504061479866018634476495214272581116503536067298672458802418189651088033977788656338179852268201985 = (85531887656858667441408548674317570035449612119734101699292038369345378278909055218294509181514282763 : Int) * 256504061479866018634476495214272581116503536067298672458802418189651088033977788656338179852268201985 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G011082E0LogY ^ 2) * q11EdgeS005G011082E0LogH2)) = q11EdgeS005G011082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G011082E0LogY ^ 2) 1 4 q11EdgeS005G011082E0LogH2 q11EdgeS005G011082E0LogH1 q11EdgeS005G011082E0LogH2_exact hBridge32
theorem q11EdgeS005G011082E0LogH0_exact : hsum (q11EdgeS005G011082E0LogY ^ 2) 0 6 = q11EdgeS005G011082E0LogH0 := by
  have hBridge1 : q11EdgeS005G011082E0LogY = N3.frac (54978186577) (2254001442129) := by simp only [q11EdgeS005G011082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2254001442129 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2254001442129 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5080522501119611736052641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (54978186577 : Int) * (54978186577 : Int) * (5080522501119611736052641 : Int) = (3022600999295422976929 : Int) * 2254001442129 * 2254001442129 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082E0LogY * q11EdgeS005G011082E0LogY) = N3.frac (3022600999295422976929) (5080522501119611736052641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082E0LogY ^ 2) = (q11EdgeS005G011082E0LogY * q11EdgeS005G011082E0LogY) := pow_two q11EdgeS005G011082E0LogY
  have hBridge8 : (q11EdgeS005G011082E0LogY ^ 2) = N3.frac (3022600999295422976929) (5080522501119611736052641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082E0LogH0 = N3.frac (1303433184746130807098187418359540664174422908781130957631960788730225307396230653686104098290731101088730555940494724112067212) (1303174655977027562235903262128370374840456230025096284856076750811145453233321969772703012216655797939473685787627746380692385) := by simp only [q11EdgeS005G011082E0LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G011082E0LogH1 = N3.frac (85531887656858667441408548674317570035449612119734101699292038369345378278909055218294509181514282763) (256504061479866018634476495214272581116503536067298672458802418189651088033977788656338179852268201985) := by simp only [q11EdgeS005G011082E0LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5080522501119611736052641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (256504061479866018634476495214272581116503536067298672458802418189651088033977788656338179852268201985 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1303174655977027562235903262128370374840456230025096284856076750811145453233321969772703012216655797939473685787627746380692385 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3022600999295422976929 : Int) * (85531887656858667441408548674317570035449612119734101699292038369345378278909055218294509181514282763 : Int) * (1303174655977027562235903262128370374840456230025096284856076750811145453233321969772703012216655797939473685787627746380692385 : Int) = (258528769103244862284156231170289333966678756034672775884037919079854162908683913401086074075303149256870152866977731374827 : Int) * 5080522501119611736052641 * 256504061479866018634476495214272581116503536067298672458802418189651088033977788656338179852268201985 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G011082E0LogY ^ 2) * q11EdgeS005G011082E0LogH1) = N3.frac (258528769103244862284156231170289333966678756034672775884037919079854162908683913401086074075303149256870152866977731374827) (1303174655977027562235903262128370374840456230025096284856076750811145453233321969772703012216655797939473685787627746380692385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1303174655977027562235903262128370374840456230025096284856076750811145453233321969772703012216655797939473685787627746380692385 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1303174655977027562235903262128370374840456230025096284856076750811145453233321969772703012216655797939473685787627746380692385 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1303174655977027562235903262128370374840456230025096284856076750811145453233321969772703012216655797939473685787627746380692385 + (258528769103244862284156231170289333966678756034672775884037919079854162908683913401086074075303149256870152866977731374827 : Int) * 1) * (1303174655977027562235903262128370374840456230025096284856076750811145453233321969772703012216655797939473685787627746380692385 : Int) = (1303433184746130807098187418359540664174422908781130957631960788730225307396230653686104098290731101088730555940494724112067212 : Int) * 1 * 1303174655977027562235903262128370374840456230025096284856076750811145453233321969772703012216655797939473685787627746380692385 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G011082E0LogY ^ 2) * q11EdgeS005G011082E0LogH1)) = N3.frac (1303433184746130807098187418359540664174422908781130957631960788730225307396230653686104098290731101088730555940494724112067212) (1303174655977027562235903262128370374840456230025096284856076750811145453233321969772703012216655797939473685787627746380692385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1303174655977027562235903262128370374840456230025096284856076750811145453233321969772703012216655797939473685787627746380692385 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1303174655977027562235903262128370374840456230025096284856076750811145453233321969772703012216655797939473685787627746380692385 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1303433184746130807098187418359540664174422908781130957631960788730225307396230653686104098290731101088730555940494724112067212 : Int) * 1303174655977027562235903262128370374840456230025096284856076750811145453233321969772703012216655797939473685787627746380692385 = (1303433184746130807098187418359540664174422908781130957631960788730225307396230653686104098290731101088730555940494724112067212 : Int) * 1303174655977027562235903262128370374840456230025096284856076750811145453233321969772703012216655797939473685787627746380692385 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G011082E0LogY ^ 2) * q11EdgeS005G011082E0LogH1)) = q11EdgeS005G011082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G011082E0LogY ^ 2) 0 5 q11EdgeS005G011082E0LogH1 q11EdgeS005G011082E0LogH0 q11EdgeS005G011082E0LogH1_exact hBridge32
theorem q11EdgeS005G011082E0LogP0_exact : (q11EdgeS005G011082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G011082E0LogP0 := by
  have hBridge1 : q11EdgeS005G011082E0LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G011082E0LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G011082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G011082E0LogP1_exact : (q11EdgeS005G011082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G011082E0LogP1 := by
  have hBridge1 : q11EdgeS005G011082E0LogP1 = N3.frac (3022600999295422976929) (5080522501119611736052641) := by simp only [q11EdgeS005G011082E0LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082E0LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G011082E0LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082E0LogY = N3.frac (54978186577) (2254001442129) := by simp only [q11EdgeS005G011082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2254001442129 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2254001442129 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5080522501119611736052641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (54978186577 : Int) * (54978186577 : Int) * (5080522501119611736052641 : Int) = (3022600999295422976929 : Int) * 2254001442129 * 2254001442129 := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082E0LogY * q11EdgeS005G011082E0LogY) = N3.frac (3022600999295422976929) (5080522501119611736052641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082E0LogY ^ 2) = (q11EdgeS005G011082E0LogY * q11EdgeS005G011082E0LogY) := pow_two q11EdgeS005G011082E0LogY
  have hBridge10 : (q11EdgeS005G011082E0LogY ^ 2) = N3.frac (3022600999295422976929) (5080522501119611736052641) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5080522501119611736052641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5080522501119611736052641 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (3022600999295422976929 : Int) * (5080522501119611736052641 : Int) = (3022600999295422976929 : Int) * 1 * 5080522501119611736052641 := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082E0LogP0 * (q11EdgeS005G011082E0LogY ^ 2)) = N3.frac (3022600999295422976929) (5080522501119611736052641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5080522501119611736052641 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5080522501119611736052641 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3022600999295422976929 : Int) * 5080522501119611736052641 = (3022600999295422976929 : Int) * 5080522501119611736052641 := by decide +kernel
  have hBridge19 : (q11EdgeS005G011082E0LogP0 * (q11EdgeS005G011082E0LogY ^ 2)) = q11EdgeS005G011082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082E0LogY ^ 2) 0 q11EdgeS005G011082E0LogP0 q11EdgeS005G011082E0LogP1 q11EdgeS005G011082E0LogP0_exact hBridge19
theorem q11EdgeS005G011082E0LogP2_exact : (q11EdgeS005G011082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G011082E0LogP2 := by
  have hBridge1 : q11EdgeS005G011082E0LogP2 = N3.frac (9136116800941689571473573439439592466271041) (25811708884382675233812538009351808658792323074881) := by simp only [q11EdgeS005G011082E0LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082E0LogP1 = N3.frac (3022600999295422976929) (5080522501119611736052641) := by simp only [q11EdgeS005G011082E0LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082E0LogY = N3.frac (54978186577) (2254001442129) := by simp only [q11EdgeS005G011082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2254001442129 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2254001442129 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5080522501119611736052641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (54978186577 : Int) * (54978186577 : Int) * (5080522501119611736052641 : Int) = (3022600999295422976929 : Int) * 2254001442129 * 2254001442129 := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082E0LogY * q11EdgeS005G011082E0LogY) = N3.frac (3022600999295422976929) (5080522501119611736052641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082E0LogY ^ 2) = (q11EdgeS005G011082E0LogY * q11EdgeS005G011082E0LogY) := pow_two q11EdgeS005G011082E0LogY
  have hBridge10 : (q11EdgeS005G011082E0LogY ^ 2) = N3.frac (3022600999295422976929) (5080522501119611736052641) := hBridge9.trans hBridge8
  have hInt11 : (5080522501119611736052641 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5080522501119611736052641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (25811708884382675233812538009351808658792323074881 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3022600999295422976929 : Int) * (3022600999295422976929 : Int) * (25811708884382675233812538009351808658792323074881 : Int) = (9136116800941689571473573439439592466271041 : Int) * 5080522501119611736052641 * 5080522501119611736052641 := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082E0LogP1 * (q11EdgeS005G011082E0LogY ^ 2)) = N3.frac (9136116800941689571473573439439592466271041) (25811708884382675233812538009351808658792323074881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (25811708884382675233812538009351808658792323074881 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (25811708884382675233812538009351808658792323074881 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (9136116800941689571473573439439592466271041 : Int) * 25811708884382675233812538009351808658792323074881 = (9136116800941689571473573439439592466271041 : Int) * 25811708884382675233812538009351808658792323074881 := by decide +kernel
  have hBridge19 : (q11EdgeS005G011082E0LogP1 * (q11EdgeS005G011082E0LogY ^ 2)) = q11EdgeS005G011082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082E0LogY ^ 2) 1 q11EdgeS005G011082E0LogP1 q11EdgeS005G011082E0LogP2 q11EdgeS005G011082E0LogP1_exact hBridge19
theorem q11EdgeS005G011082E0LogP3_exact : (q11EdgeS005G011082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G011082E0LogP3 := by
  have hBridge1 : q11EdgeS005G011082E0LogP3 = N3.frac (27614835772206053862389151023897695571436472235222310956003813089) (131136967779455172330106424612852924292888708749762698383447861082400810721) := by simp only [q11EdgeS005G011082E0LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082E0LogP2 = N3.frac (9136116800941689571473573439439592466271041) (25811708884382675233812538009351808658792323074881) := by simp only [q11EdgeS005G011082E0LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082E0LogY = N3.frac (54978186577) (2254001442129) := by simp only [q11EdgeS005G011082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2254001442129 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2254001442129 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5080522501119611736052641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (54978186577 : Int) * (54978186577 : Int) * (5080522501119611736052641 : Int) = (3022600999295422976929 : Int) * 2254001442129 * 2254001442129 := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082E0LogY * q11EdgeS005G011082E0LogY) = N3.frac (3022600999295422976929) (5080522501119611736052641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082E0LogY ^ 2) = (q11EdgeS005G011082E0LogY * q11EdgeS005G011082E0LogY) := pow_two q11EdgeS005G011082E0LogY
  have hBridge10 : (q11EdgeS005G011082E0LogY ^ 2) = N3.frac (3022600999295422976929) (5080522501119611736052641) := hBridge9.trans hBridge8
  have hInt11 : (25811708884382675233812538009351808658792323074881 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5080522501119611736052641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (131136967779455172330106424612852924292888708749762698383447861082400810721 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9136116800941689571473573439439592466271041 : Int) * (3022600999295422976929 : Int) * (131136967779455172330106424612852924292888708749762698383447861082400810721 : Int) = (27614835772206053862389151023897695571436472235222310956003813089 : Int) * 25811708884382675233812538009351808658792323074881 * 5080522501119611736052641 := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082E0LogP2 * (q11EdgeS005G011082E0LogY ^ 2)) = N3.frac (27614835772206053862389151023897695571436472235222310956003813089) (131136967779455172330106424612852924292888708749762698383447861082400810721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (131136967779455172330106424612852924292888708749762698383447861082400810721 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (131136967779455172330106424612852924292888708749762698383447861082400810721 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (27614835772206053862389151023897695571436472235222310956003813089 : Int) * 131136967779455172330106424612852924292888708749762698383447861082400810721 = (27614835772206053862389151023897695571436472235222310956003813089 : Int) * 131136967779455172330106424612852924292888708749762698383447861082400810721 := by decide +kernel
  have hBridge19 : (q11EdgeS005G011082E0LogP2 * (q11EdgeS005G011082E0LogY ^ 2)) = q11EdgeS005G011082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082E0LogY ^ 2) 2 q11EdgeS005G011082E0LogP2 q11EdgeS005G011082E0LogP3 q11EdgeS005G011082E0LogP2_exact hBridge19
theorem q11EdgeS005G011082E0LogP4_exact : (q11EdgeS005G011082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G011082E0LogP4 := by
  have hBridge1 : q11EdgeS005G011082E0LogP4 = N3.frac (83468630200449011829535809361217769011774582489675462491241000321362254319227675223681) (666244315532119528920718169387720989912996197577399149243642644648444384503838412094384882733164161) := by simp only [q11EdgeS005G011082E0LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082E0LogP3 = N3.frac (27614835772206053862389151023897695571436472235222310956003813089) (131136967779455172330106424612852924292888708749762698383447861082400810721) := by simp only [q11EdgeS005G011082E0LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082E0LogY = N3.frac (54978186577) (2254001442129) := by simp only [q11EdgeS005G011082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2254001442129 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2254001442129 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5080522501119611736052641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (54978186577 : Int) * (54978186577 : Int) * (5080522501119611736052641 : Int) = (3022600999295422976929 : Int) * 2254001442129 * 2254001442129 := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082E0LogY * q11EdgeS005G011082E0LogY) = N3.frac (3022600999295422976929) (5080522501119611736052641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082E0LogY ^ 2) = (q11EdgeS005G011082E0LogY * q11EdgeS005G011082E0LogY) := pow_two q11EdgeS005G011082E0LogY
  have hBridge10 : (q11EdgeS005G011082E0LogY ^ 2) = N3.frac (3022600999295422976929) (5080522501119611736052641) := hBridge9.trans hBridge8
  have hInt11 : (131136967779455172330106424612852924292888708749762698383447861082400810721 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5080522501119611736052641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (666244315532119528920718169387720989912996197577399149243642644648444384503838412094384882733164161 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (27614835772206053862389151023897695571436472235222310956003813089 : Int) * (3022600999295422976929 : Int) * (666244315532119528920718169387720989912996197577399149243642644648444384503838412094384882733164161 : Int) = (83468630200449011829535809361217769011774582489675462491241000321362254319227675223681 : Int) * 131136967779455172330106424612852924292888708749762698383447861082400810721 * 5080522501119611736052641 := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082E0LogP3 * (q11EdgeS005G011082E0LogY ^ 2)) = N3.frac (83468630200449011829535809361217769011774582489675462491241000321362254319227675223681) (666244315532119528920718169387720989912996197577399149243642644648444384503838412094384882733164161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (666244315532119528920718169387720989912996197577399149243642644648444384503838412094384882733164161 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (666244315532119528920718169387720989912996197577399149243642644648444384503838412094384882733164161 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (83468630200449011829535809361217769011774582489675462491241000321362254319227675223681 : Int) * 666244315532119528920718169387720989912996197577399149243642644648444384503838412094384882733164161 = (83468630200449011829535809361217769011774582489675462491241000321362254319227675223681 : Int) * 666244315532119528920718169387720989912996197577399149243642644648444384503838412094384882733164161 := by decide +kernel
  have hBridge19 : (q11EdgeS005G011082E0LogP3 * (q11EdgeS005G011082E0LogY ^ 2)) = q11EdgeS005G011082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082E0LogY ^ 2) 3 q11EdgeS005G011082E0LogP3 q11EdgeS005G011082E0LogP4 q11EdgeS005G011082E0LogP3_exact hBridge19
theorem q11EdgeS005G011082E0LogP5_exact : (q11EdgeS005G011082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G011082E0LogP5 := by
  have hBridge1 : q11EdgeS005G011082E0LogP5 = N3.frac (252292365053697304618520236148648185961239474998211293724008077857356165848706318883146367156022816977455649) (3384869236303967694119229252281481493092094103961289051574225326782195982424212908500527304458846228414217365682149990599201) := by simp only [q11EdgeS005G011082E0LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082E0LogP4 = N3.frac (83468630200449011829535809361217769011774582489675462491241000321362254319227675223681) (666244315532119528920718169387720989912996197577399149243642644648444384503838412094384882733164161) := by simp only [q11EdgeS005G011082E0LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082E0LogY = N3.frac (54978186577) (2254001442129) := by simp only [q11EdgeS005G011082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2254001442129 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2254001442129 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5080522501119611736052641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (54978186577 : Int) * (54978186577 : Int) * (5080522501119611736052641 : Int) = (3022600999295422976929 : Int) * 2254001442129 * 2254001442129 := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082E0LogY * q11EdgeS005G011082E0LogY) = N3.frac (3022600999295422976929) (5080522501119611736052641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082E0LogY ^ 2) = (q11EdgeS005G011082E0LogY * q11EdgeS005G011082E0LogY) := pow_two q11EdgeS005G011082E0LogY
  have hBridge10 : (q11EdgeS005G011082E0LogY ^ 2) = N3.frac (3022600999295422976929) (5080522501119611736052641) := hBridge9.trans hBridge8
  have hInt11 : (666244315532119528920718169387720989912996197577399149243642644648444384503838412094384882733164161 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5080522501119611736052641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3384869236303967694119229252281481493092094103961289051574225326782195982424212908500527304458846228414217365682149990599201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (83468630200449011829535809361217769011774582489675462491241000321362254319227675223681 : Int) * (3022600999295422976929 : Int) * (3384869236303967694119229252281481493092094103961289051574225326782195982424212908500527304458846228414217365682149990599201 : Int) = (252292365053697304618520236148648185961239474998211293724008077857356165848706318883146367156022816977455649 : Int) * 666244315532119528920718169387720989912996197577399149243642644648444384503838412094384882733164161 * 5080522501119611736052641 := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082E0LogP4 * (q11EdgeS005G011082E0LogY ^ 2)) = N3.frac (252292365053697304618520236148648185961239474998211293724008077857356165848706318883146367156022816977455649) (3384869236303967694119229252281481493092094103961289051574225326782195982424212908500527304458846228414217365682149990599201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3384869236303967694119229252281481493092094103961289051574225326782195982424212908500527304458846228414217365682149990599201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3384869236303967694119229252281481493092094103961289051574225326782195982424212908500527304458846228414217365682149990599201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (252292365053697304618520236148648185961239474998211293724008077857356165848706318883146367156022816977455649 : Int) * 3384869236303967694119229252281481493092094103961289051574225326782195982424212908500527304458846228414217365682149990599201 = (252292365053697304618520236148648185961239474998211293724008077857356165848706318883146367156022816977455649 : Int) * 3384869236303967694119229252281481493092094103961289051574225326782195982424212908500527304458846228414217365682149990599201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G011082E0LogP4 * (q11EdgeS005G011082E0LogY ^ 2)) = q11EdgeS005G011082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082E0LogY ^ 2) 4 q11EdgeS005G011082E0LogP4 q11EdgeS005G011082E0LogP5 q11EdgeS005G011082E0LogP4_exact hBridge19
theorem q11EdgeS005G011082E0LogP6_exact : (q11EdgeS005G011082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G011082E0LogP6 := by
  have hBridge1 : q11EdgeS005G011082E0LogP6 = N3.frac (762579154725911123124167844353086508255841937263593930733909893757809407271372768650269038176927621734115497148921820707647721921) (17196904318389864031215324294043267476502960469494729110415836430344237456053518759628710313798196111475516270424803431796720754056529169478068539841) := by simp only [q11EdgeS005G011082E0LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082E0LogP5 = N3.frac (252292365053697304618520236148648185961239474998211293724008077857356165848706318883146367156022816977455649) (3384869236303967694119229252281481493092094103961289051574225326782195982424212908500527304458846228414217365682149990599201) := by simp only [q11EdgeS005G011082E0LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082E0LogY = N3.frac (54978186577) (2254001442129) := by simp only [q11EdgeS005G011082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2254001442129 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2254001442129 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5080522501119611736052641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (54978186577 : Int) * (54978186577 : Int) * (5080522501119611736052641 : Int) = (3022600999295422976929 : Int) * 2254001442129 * 2254001442129 := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082E0LogY * q11EdgeS005G011082E0LogY) = N3.frac (3022600999295422976929) (5080522501119611736052641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082E0LogY ^ 2) = (q11EdgeS005G011082E0LogY * q11EdgeS005G011082E0LogY) := pow_two q11EdgeS005G011082E0LogY
  have hBridge10 : (q11EdgeS005G011082E0LogY ^ 2) = N3.frac (3022600999295422976929) (5080522501119611736052641) := hBridge9.trans hBridge8
  have hInt11 : (3384869236303967694119229252281481493092094103961289051574225326782195982424212908500527304458846228414217365682149990599201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5080522501119611736052641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (17196904318389864031215324294043267476502960469494729110415836430344237456053518759628710313798196111475516270424803431796720754056529169478068539841 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (252292365053697304618520236148648185961239474998211293724008077857356165848706318883146367156022816977455649 : Int) * (3022600999295422976929 : Int) * (17196904318389864031215324294043267476502960469494729110415836430344237456053518759628710313798196111475516270424803431796720754056529169478068539841 : Int) = (762579154725911123124167844353086508255841937263593930733909893757809407271372768650269038176927621734115497148921820707647721921 : Int) * 3384869236303967694119229252281481493092094103961289051574225326782195982424212908500527304458846228414217365682149990599201 * 5080522501119611736052641 := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082E0LogP5 * (q11EdgeS005G011082E0LogY ^ 2)) = N3.frac (762579154725911123124167844353086508255841937263593930733909893757809407271372768650269038176927621734115497148921820707647721921) (17196904318389864031215324294043267476502960469494729110415836430344237456053518759628710313798196111475516270424803431796720754056529169478068539841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17196904318389864031215324294043267476502960469494729110415836430344237456053518759628710313798196111475516270424803431796720754056529169478068539841 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (17196904318389864031215324294043267476502960469494729110415836430344237456053518759628710313798196111475516270424803431796720754056529169478068539841 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (762579154725911123124167844353086508255841937263593930733909893757809407271372768650269038176927621734115497148921820707647721921 : Int) * 17196904318389864031215324294043267476502960469494729110415836430344237456053518759628710313798196111475516270424803431796720754056529169478068539841 = (762579154725911123124167844353086508255841937263593930733909893757809407271372768650269038176927621734115497148921820707647721921 : Int) * 17196904318389864031215324294043267476502960469494729110415836430344237456053518759628710313798196111475516270424803431796720754056529169478068539841 := by decide +kernel
  have hBridge19 : (q11EdgeS005G011082E0LogP5 * (q11EdgeS005G011082E0LogY ^ 2)) = q11EdgeS005G011082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082E0LogY ^ 2) 5 q11EdgeS005G011082E0LogP5 q11EdgeS005G011082E0LogP6 q11EdgeS005G011082E0LogP5_exact hBridge19
def q11EdgeS005G011082E0LogPositive : QI := ⟨((203942804685 : Rat) / 274877906944), ((815771218741 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G011082E0LogPositive_exact : logPos q11EdgeS005G011082E0LogArgument q11EdgeS005G011082E0LogK = q11EdgeS005G011082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G011082E0LogArgument q11EdgeS005G011082E0LogK q11EdgeS005G011082E0LogDown q11EdgeS005G011082E0LogUp q11EdgeS005G011082E0LogY q11EdgeS005G011082E0LogH0 q11EdgeS005G011082E0LogP6 q11EdgeS005G011082E0LogPositive
    q11EdgeS005G011082E0LogDown_exact q11EdgeS005G011082E0LogUp_exact q11EdgeS005G011082E0LogY_exact q11EdgeS005G011082E0LogH0_exact q11EdgeS005G011082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G011082E0LogDown = N3.frac (1154489814353) (1099511627776) := by simp only [q11EdgeS005G011082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G011082E0LogUp = N3.frac (577244907177) (549755813888) := by simp only [q11EdgeS005G011082E0LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G011082E0LogY = N3.frac (54978186577) (2254001442129) := by simp only [q11EdgeS005G011082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G011082E0LogH0 = N3.frac (1303433184746130807098187418359540664174422908781130957631960788730225307396230653686104098290731101088730555940494724112067212) (1303174655977027562235903262128370374840456230025096284856076750811145453233321969772703012216655797939473685787627746380692385) := by simp only [q11EdgeS005G011082E0LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G011082E0LogP6 = N3.frac (762579154725911123124167844353086508255841937263593930733909893757809407271372768650269038176927621734115497148921820707647721921) (17196904318389864031215324294043267476502960469494729110415836430344237456053518759628710313798196111475516270424803431796720754056529169478068539841) := by simp only [q11EdgeS005G011082E0LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1154489814353 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G011082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2254001442129 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2254001442129 ≤ (54978186577 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G011082E0LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2254001442129 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1303174655977027562235903262128370374840456230025096284856076750811145453233321969772703012216655797939473685787627746380692385 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2937357553918183574774507252538282334815028640768869575927677179537430422114289045785051535874764473549182914420559951567894896031528487665 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (54978186577 : Int) * (1303433184746130807098187418359540664174422908781130957631960788730225307396230653686104098290731101088730555940494724112067212 : Int) * (2937357553918183574774507252538282334815028640768869575927677179537430422114289045785051535874764473549182914420559951567894896031528487665 : Int) = (71660392821626089891491743845084781902999922350272069445760622341158405869277146944881303908072161265392876336577454651917371838500213324 : Int) * 2254001442129 * 1303174655977027562235903262128370374840456230025096284856076750811145453233321969772703012216655797939473685787627746380692385 := by decide +kernel
  have hBridge21 : (q11EdgeS005G011082E0LogY * q11EdgeS005G011082E0LogH0) = N3.frac (71660392821626089891491743845084781902999922350272069445760622341158405869277146944881303908072161265392876336577454651917371838500213324) (2937357553918183574774507252538282334815028640768869575927677179537430422114289045785051535874764473549182914420559951567894896031528487665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (2937357553918183574774507252538282334815028640768869575927677179537430422114289045785051535874764473549182914420559951567894896031528487665 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2937357553918183574774507252538282334815028640768869575927677179537430422114289045785051535874764473549182914420559951567894896031528487665 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (71660392821626089891491743845084781902999922350272069445760622341158405869277146944881303908072161265392876336577454651917371838500213324 : Int) * (2937357553918183574774507252538282334815028640768869575927677179537430422114289045785051535874764473549182914420559951567894896031528487665 : Int) = (143320785643252179782983487690169563805999844700544138891521244682316811738554293889762607816144322530785752673154909303834743677000426648 : Int) * 1 * 2937357553918183574774507252538282334815028640768869575927677179537430422114289045785051535874764473549182914420559951567894896031528487665 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G011082E0LogY * q11EdgeS005G011082E0LogH0)) = N3.frac (143320785643252179782983487690169563805999844700544138891521244682316811738554293889762607816144322530785752673154909303834743677000426648) (2937357553918183574774507252538282334815028640768869575927677179537430422114289045785051535874764473549182914420559951567894896031528487665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2254001442129 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (17196904318389864031215324294043267476502960469494729110415836430344237456053518759628710313798196111475516270424803431796720754056529169478068539841 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (38761847133805181301615566431297933736360955519978998326841492588875686681849449545208068351893510162744573719612310486721156873216521074791921139039119292361489 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (54978186577 : Int) * (762579154725911123124167844353086508255841937263593930733909893757809407271372768650269038176927621734115497148921820707647721921 : Int) * (38761847133805181301615566431297933736360955519978998326841492588875686681849449545208068351893510162744573719612310486721156873216521074791921139039119292361489 : Int) = (41925219048252093023440118884707885916711128877098995953453712679723093243771312545771547642137462724323082088320535413251598626561750854417 : Int) * 2254001442129 * 17196904318389864031215324294043267476502960469494729110415836430344237456053518759628710313798196111475516270424803431796720754056529169478068539841 := by decide +kernel
  have hBridge31 : (q11EdgeS005G011082E0LogY * q11EdgeS005G011082E0LogP6) = N3.frac (41925219048252093023440118884707885916711128877098995953453712679723093243771312545771547642137462724323082088320535413251598626561750854417) (38761847133805181301615566431297933736360955519978998326841492588875686681849449545208068351893510162744573719612310486721156873216521074791921139039119292361489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2254001442129 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2254001442129 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (5080522501119611736052641 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (54978186577 : Int) * (54978186577 : Int) * (5080522501119611736052641 : Int) = (3022600999295422976929 : Int) * 2254001442129 * 2254001442129 := by decide +kernel
  have hBridge36 : (q11EdgeS005G011082E0LogY * q11EdgeS005G011082E0LogY) = N3.frac (3022600999295422976929) (5080522501119611736052641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G011082E0LogY ^ 2) = (q11EdgeS005G011082E0LogY * q11EdgeS005G011082E0LogY) := pow_two q11EdgeS005G011082E0LogY
  have hBridge38 : (q11EdgeS005G011082E0LogY ^ 2) = N3.frac (3022600999295422976929) (5080522501119611736052641) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (5080522501119611736052641 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (5080522501119611736052641 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 5080522501119611736052641 - (3022600999295422976929 : Int) * 1) * (5080522501119611736052641 : Int) = (5077499900120316313075712 : Int) * 1 * 5080522501119611736052641 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G011082E0LogY ^ 2)) = N3.frac (5077499900120316313075712) (5080522501119611736052641) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (38761847133805181301615566431297933736360955519978998326841492588875686681849449545208068351893510162744573719612310486721156873216521074791921139039119292361489 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (5080522501119611736052641 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (38738786199057749974472028217684896974092384303852533532639092486589530755249556849466642726294092650689469106849546992927333037390424444367088392879630815592448 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (5077499900120316313075712 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (41925219048252093023440118884707885916711128877098995953453712679723093243771312545771547642137462724323082088320535413251598626561750854417 : Int) * 5080522501119611736052641 * (38738786199057749974472028217684896974092384303852533532639092486589530755249556849466642726294092650689469106849546992927333037390424444367088392879630815592448 : Int) = (41925219048252093023440118884707885916711128877098995953453712679723093243771312545771547642137462724323082088320535413251598626561750854417 : Int) * 38761847133805181301615566431297933736360955519978998326841492588875686681849449545208068351893510162744573719612310486721156873216521074791921139039119292361489 * (5077499900120316313075712 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G011082E0LogY * q11EdgeS005G011082E0LogP6) / ((1 : Rat) - (q11EdgeS005G011082E0LogY ^ 2))) = N3.frac (41925219048252093023440118884707885916711128877098995953453712679723093243771312545771547642137462724323082088320535413251598626561750854417) (38738786199057749974472028217684896974092384303852533532639092486589530755249556849466642726294092650689469106849546992927333037390424444367088392879630815592448) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (38738786199057749974472028217684896974092384303852533532639092486589530755249556849466642726294092650689469106849546992927333037390424444367088392879630815592448 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (19369393099528874987236014108842448487046192151926266766319546243294765377624778424733321363147046325344734553424773496463666518695212222183544196439815407796224 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (41925219048252093023440118884707885916711128877098995953453712679723093243771312545771547642137462724323082088320535413251598626561750854417 : Int) * (19369393099528874987236014108842448487046192151926266766319546243294765377624778424733321363147046325344734553424773496463666518695212222183544196439815407796224 : Int) = (41925219048252093023440118884707885916711128877098995953453712679723093243771312545771547642137462724323082088320535413251598626561750854417 : Int) * 1 * 38738786199057749974472028217684896974092384303852533532639092486589530755249556849466642726294092650689469106849546992927333037390424444367088392879630815592448 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G011082E0LogY * q11EdgeS005G011082E0LogP6) / ((1 : Rat) - (q11EdgeS005G011082E0LogY ^ 2)))) = N3.frac (41925219048252093023440118884707885916711128877098995953453712679723093243771312545771547642137462724323082088320535413251598626561750854417) (19369393099528874987236014108842448487046192151926266766319546243294765377624778424733321363147046325344734553424773496463666518695212222183544196439815407796224) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS005G011082E0LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G011082E0LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS005G011082E0LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G011082E0LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((577244907177 : Int) * 1099511627776 - (1154489814353 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G011082E0LogUp - q11EdgeS005G011082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1154489814353 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1154489814353 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1154489814353 : Int) = (1 : Int) * 1099511627776 * (1154489814353 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G011082E0LogUp - q11EdgeS005G011082E0LogDown) / q11EdgeS005G011082E0LogDown) = N3.frac (1) (1154489814353) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (2937357553918183574774507252538282334815028640768869575927677179537430422114289045785051535874764473549182914420559951567894896031528487665 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (19369393099528874987236014108842448487046192151926266766319546243294765377624778424733321363147046325344734553424773496463666518695212222183544196439815407796224 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (2485738781106205623361955143968114222504261326163870901677675101222828223461846564507442908270537611752574267689512598712837203232552235180221505209776310667182080 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((143320785643252179782983487690169563805999844700544138891521244682316811738554293889762607816144322530785752673154909303834743677000426648 : Int) * 19369393099528874987236014108842448487046192151926266766319546243294765377624778424733321363147046325344734553424773496463666518695212222183544196439815407796224 - (41925219048252093023440118884707885916711128877098995953453712679723093243771312545771547642137462724323082088320535413251598626561750854417 : Int) * 2937357553918183574774507252538282334815028640768869575927677179537430422114289045785051535874764473549182914420559951567894896031528487665) * (2485738781106205623361955143968114222504261326163870901677675101222828223461846564507442908270537611752574267689512598712837203232552235180221505209776310667182080 : Int) = (121285212464796367834384800117442783665741712234626264936539930269021376241961827695023168908998698915345581293447638013169325183360863991783715767422469494745381 : Int) * 2937357553918183574774507252538282334815028640768869575927677179537430422114289045785051535874764473549182914420559951567894896031528487665 * 19369393099528874987236014108842448487046192151926266766319546243294765377624778424733321363147046325344734553424773496463666518695212222183544196439815407796224 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G011082E0LogY * q11EdgeS005G011082E0LogH0)) - ((2 : Rat) * ((q11EdgeS005G011082E0LogY * q11EdgeS005G011082E0LogP6) / ((1 : Rat) - (q11EdgeS005G011082E0LogY ^ 2))))) = N3.frac (121285212464796367834384800117442783665741712234626264936539930269021376241961827695023168908998698915345581293447638013169325183360863991783715767422469494745381) (2485738781106205623361955143968114222504261326163870901677675101222828223461846564507442908270537611752574267689512598712837203232552235180221505209776310667182080) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G011082E0LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (2485738781106205623361955143968114222504261326163870901677675101222828223461846564507442908270537611752574267689512598712837203232552235180221505209776310667182080 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (237058523283596575103946222683726713419366963020693864982383260843546697946724564028496065928510438132531573075248012419971199343924735563299322625138884608000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((121285212464796367834384800117442783665741712234626264936539930269021376241961827695023168908998698915345581293447638013169325183360863991783715767422469494745381 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 2485738781106205623361955143968114222504261326163870901677675101222828223461846564507442908270537611752574267689512598712837203232552235180221505209776310667182080) * (237058523283596575103946222683726713419366963020693864982383260843546697946724564028496065928510438132531573075248012419971199343924735563299322625138884608000000000000000000000 : Int) = (175883106250484261234685599208609629038597439570457514877160372288149631492077251064894619297506245713862020877907736335098302857901641245236532002786475291995261389582289456661 : Int) * 2485738781106205623361955143968114222504261326163870901677675101222828223461846564507442908270537611752574267689512598712837203232552235180221505209776310667182080 * 1000000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G011082E0LogY * q11EdgeS005G011082E0LogH0)) - ((2 : Rat) * ((q11EdgeS005G011082E0LogY * q11EdgeS005G011082E0LogP6) / ((1 : Rat) - (q11EdgeS005G011082E0LogY ^ 2))))) + ((q11EdgeS005G011082E0LogK : Rat) * L2.lo)) = N3.frac (175883106250484261234685599208609629038597439570457514877160372288149631492077251064894619297506245713862020877907736335098302857901641245236532002786475291995261389582289456661) (237058523283596575103946222683726713419366963020693864982383260843546697946724564028496065928510438132531573075248012419971199343924735563299322625138884608000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (2937357553918183574774507252538282334815028640768869575927677179537430422114289045785051535874764473549182914420559951567894896031528487665 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (19369393099528874987236014108842448487046192151926266766319546243294765377624778424733321363147046325344734553424773496463666518695212222183544196439815407796224 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (7457216343318616870085865431904342667512783978491612705033025303668484670385539693522328724811612835257722803068537796138511609697656705540664515629328932001546240 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((143320785643252179782983487690169563805999844700544138891521244682316811738554293889762607816144322530785752673154909303834743677000426648 : Int) * 19369393099528874987236014108842448487046192151926266766319546243294765377624778424733321363147046325344734553424773496463666518695212222183544196439815407796224 + (41925219048252093023440118884707885916711128877098995953453712679723093243771312545771547642137462724323082088320535413251598626561750854417 : Int) * 2937357553918183574774507252538282334815028640768869575927677179537430422114289045785051535874764473549182914420559951567894896031528487665) * (7457216343318616870085865431904342667512783978491612705033025303668484670385539693522328724811612835257722803068537796138511609697656705540664515629328932001546240 : Int) = (363855637394389103535436819019482462625274028245103866965487360042430355610044841848456288524700007406280835564788760337236748758089404243554878244719956642137233 : Int) * 2937357553918183574774507252538282334815028640768869575927677179537430422114289045785051535874764473549182914420559951567894896031528487665 * 19369393099528874987236014108842448487046192151926266766319546243294765377624778424733321363147046325344734553424773496463666518695212222183544196439815407796224 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G011082E0LogY * q11EdgeS005G011082E0LogH0)) + ((2 : Rat) * ((q11EdgeS005G011082E0LogY * q11EdgeS005G011082E0LogP6) / ((1 : Rat) - (q11EdgeS005G011082E0LogY ^ 2))))) = N3.frac (363855637394389103535436819019482462625274028245103866965487360042430355610044841848456288524700007406280835564788760337236748758089404243554878244719956642137233) (7457216343318616870085865431904342667512783978491612705033025303668484670385539693522328724811612835257722803068537796138511609697656705540664515629328932001546240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (7457216343318616870085865431904342667512783978491612705033025303668484670385539693522328724811612835257722803068537796138511609697656705540664515629328932001546240 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1154489814353 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (7457216343318616870085865431904342667512783978491612705033025303668484670385539693522328724811612835257722803068537796138511609697656705540664515629328932001546240 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((363855637394389103535436819019482462625274028245103866965487360042430355610044841848456288524700007406280835564788760337236748758089404243554878244719956642137233 : Int) * 1154489814353 + (1 : Int) * 7457216343318616870085865431904342667512783978491612705033025303668484670385539693522328724811612835257722803068537796138511609697656705540664515629328932001546240) * (7457216343318616870085865431904342667512783978491612705033025303668484670385539693522328724811612835257722803068537796138511609697656705540664515629328932001546240 : Int) = (363855637400848421106374242437533472788047396880518942918847041129661721931892539292734737997180183018316257857574115941695383910469027924589494584899676016903313 : Int) * 7457216343318616870085865431904342667512783978491612705033025303668484670385539693522328724811612835257722803068537796138511609697656705540664515629328932001546240 * 1154489814353 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G011082E0LogY * q11EdgeS005G011082E0LogH0)) + ((2 : Rat) * ((q11EdgeS005G011082E0LogY * q11EdgeS005G011082E0LogP6) / ((1 : Rat) - (q11EdgeS005G011082E0LogY ^ 2))))) + ((q11EdgeS005G011082E0LogUp - q11EdgeS005G011082E0LogDown) / q11EdgeS005G011082E0LogDown)) = N3.frac (363855637400848421106374242437533472788047396880518942918847041129661721931892539292734737997180183018316257857574115941695383910469027924589494584899676016903313) (7457216343318616870085865431904342667512783978491612705033025303668484670385539693522328724811612835257722803068537796138511609697656705540664515629328932001546240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G011082E0LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (7457216343318616870085865431904342667512783978491612705033025303668484670385539693522328724811612835257722803068537796138511609697656705540664515629328932001546240 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (711175569850789725311838668051180140258100889062081594947149782530640093840173692085488197785531314397594719225744037259913598031774206689897967875416653824000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((363855637400848421106374242437533472788047396880518942918847041129661721931892539292734737997180183018316257857574115941695383910469027924589494584899676016903313 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 7457216343318616870085865431904342667512783978491612705033025303668484670385539693522328724811612835257722803068537796138511609697656705540664515629328932001546240) * (711175569850789725311838668051180140258100889062081594947149782530640093840173692085488197785531314397594719225744037259913598031774206689897967875416653824000000000000000000000 : Int) = (527649318752068792234738127203134083750171526857329012334035822894444737019932932843210403983652772821002894861624936179810168427397452817566977723402486582907155105677460805057 : Int) * 7457216343318616870085865431904342667512783978491612705033025303668484670385539693522328724811612835257722803068537796138511609697656705540664515629328932001546240 * 500000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G011082E0LogY * q11EdgeS005G011082E0LogH0)) + ((2 : Rat) * ((q11EdgeS005G011082E0LogY * q11EdgeS005G011082E0LogP6) / ((1 : Rat) - (q11EdgeS005G011082E0LogY ^ 2))))) + ((q11EdgeS005G011082E0LogUp - q11EdgeS005G011082E0LogDown) / q11EdgeS005G011082E0LogDown)) + ((q11EdgeS005G011082E0LogK : Rat) * L2.hi)) = N3.frac (527649318752068792234738127203134083750171526857329012334035822894444737019932932843210403983652772821002894861624936179810168427397452817566977723402486582907155105677460805057) (711175569850789725311838668051180140258100889062081594947149782530640093840173692085488197785531314397594719225744037259913598031774206689897967875416653824000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (237058523283596575103946222683726713419366963020693864982383260843546697946724564028496065928510438132531573075248012419971199343924735563299322625138884608000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (815771218740 : Int) * 237058523283596575103946222683726713419366963020693864982383260843546697946724564028496065928510438132531573075248012419971199343924735563299322625138884608000000000000000000000 ≤ (175883106250484261234685599208609629038597439570457514877160372288149631492077251064894619297506245713862020877907736335098302857901641245236532002786475291995261389582289456661 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (175883106250484261234685599208609629038597439570457514877160372288149631492077251064894619297506245713862020877907736335098302857901641245236532002786475291995261389582289456661 : Int) * 1099511627776 < ((815771218740 : Int)+1) * 237058523283596575103946222683726713419366963020693864982383260843546697946724564028496065928510438132531573075248012419971199343924735563299322625138884608000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G011082E0LogY * q11EdgeS005G011082E0LogH0)) - ((2 : Rat) * ((q11EdgeS005G011082E0LogY * q11EdgeS005G011082E0LogP6) / ((1 : Rat) - (q11EdgeS005G011082E0LogY ^ 2))))) + ((q11EdgeS005G011082E0LogK : Rat) * L2.lo))) = N3.frac (815771218740) 1099511627776 := root129_rdn_cert (815771218740 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (711175569850789725311838668051180140258100889062081594947149782530640093840173692085488197785531314397594719225744037259913598031774206689897967875416653824000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((815771218741 : Int)-1) * 711175569850789725311838668051180140258100889062081594947149782530640093840173692085488197785531314397594719225744037259913598031774206689897967875416653824000000000000000000000 < (527649318752068792234738127203134083750171526857329012334035822894444737019932932843210403983652772821002894861624936179810168427397452817566977723402486582907155105677460805057 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (527649318752068792234738127203134083750171526857329012334035822894444737019932932843210403983652772821002894861624936179810168427397452817566977723402486582907155105677460805057 : Int) * 1099511627776 ≤ (815771218741 : Int) * 711175569850789725311838668051180140258100889062081594947149782530640093840173692085488197785531314397594719225744037259913598031774206689897967875416653824000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G011082E0LogY * q11EdgeS005G011082E0LogH0)) + ((2 : Rat) * ((q11EdgeS005G011082E0LogY * q11EdgeS005G011082E0LogP6) / ((1 : Rat) - (q11EdgeS005G011082E0LogY ^ 2))))) + ((q11EdgeS005G011082E0LogUp - q11EdgeS005G011082E0LogDown) / q11EdgeS005G011082E0LogDown)) + ((q11EdgeS005G011082E0LogK : Rat) * L2.hi))) = N3.frac (815771218741) 1099511627776 := root129_rup_cert (815771218741 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G011082E0LogPositive.lo = N3.frac (203942804685) (274877906944) := by simp only [q11EdgeS005G011082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G011082E0LogPositive.hi = N3.frac (815771218741) (1099511627776) := by simp only [q11EdgeS005G011082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (815771218740 : Int) * 274877906944 = (203942804685 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G011082E0LogY * q11EdgeS005G011082E0LogH0)) - ((2 : Rat) * ((q11EdgeS005G011082E0LogY * q11EdgeS005G011082E0LogP6) / ((1 : Rat) - (q11EdgeS005G011082E0LogY ^ 2))))) + ((q11EdgeS005G011082E0LogK : Rat) * L2.lo))) = q11EdgeS005G011082E0LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (815771218741 : Int) * 1099511627776 = (815771218741 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G011082E0LogY * q11EdgeS005G011082E0LogH0)) + ((2 : Rat) * ((q11EdgeS005G011082E0LogY * q11EdgeS005G011082E0LogP6) / ((1 : Rat) - (q11EdgeS005G011082E0LogY ^ 2))))) + ((q11EdgeS005G011082E0LogUp - q11EdgeS005G011082E0LogDown) / q11EdgeS005G011082E0LogDown)) + ((q11EdgeS005G011082E0LogK : Rat) * L2.hi))) = q11EdgeS005G011082E0LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G011082E0LogValue : QI := ⟨((203942804685 : Rat) / 274877906944), ((815771218741 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G011082E0LogValue_exact : logI q11EdgeS005G011082E0LogArgument = q11EdgeS005G011082E0LogValue := by
  refine q11LogI082_exact q11EdgeS005G011082E0LogArgument q11EdgeS005G011082E0LogK q11EdgeS005G011082E0LogPositive q11EdgeS005G011082E0LogValue q11EdgeS005G011082E0LogK_exact q11EdgeS005G011082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G011082E0LogArgument = N3.frac (1193524443338661215056000967109720440762801) (568343690507555038615793327924970025000000) := by simp only [q11EdgeS005G011082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (568343690507555038615793327924970025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 568343690507555038615793327924970025000000 < (1193524443338661215056000967109720440762801 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G011082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G011082E0LogPositive.lo = N3.frac (203942804685) (274877906944) := by simp only [q11EdgeS005G011082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G011082E0LogPositive.hi = N3.frac (815771218741) (1099511627776) := by simp only [q11EdgeS005G011082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G011082E0LogValue.lo = N3.frac (203942804685) (274877906944) := by simp only [q11EdgeS005G011082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G011082E0LogValue.hi = N3.frac (815771218741) (1099511627776) := by simp only [q11EdgeS005G011082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (203942804685 : Int) * 274877906944 = (203942804685 : Int) * 274877906944 := by decide +kernel
  have hBridge16 : q11EdgeS005G011082E0LogPositive.lo = q11EdgeS005G011082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (815771218741 : Int) * 1099511627776 = (815771218741 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G011082E0LogPositive.hi = q11EdgeS005G011082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G011082E0AtanMagnitude : Rat := ((685703863691710129849 : Rat) / 850490831612500000000)
def q11EdgeS005G011082E0AtanReduced : Rat := ((685703863691710129849 : Rat) / 850490831612500000000)
def q11EdgeS005G011082E0AtanRatio : Rat := ((191342959929340519396 : Rat) / 5459074917525130389547)
def q11EdgeS005G011082E0AtanDown : Rat := ((4817295341 : Rat) / 137438953472)
def q11EdgeS005G011082E0AtanUp : Rat := ((38538362729 : Rat) / 1099511627776)
def q11EdgeS005G011082E0AtanIndex : Nat := 3
theorem q11EdgeS005G011082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G011082E0AtanArgument = q11EdgeS005G011082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS005G011082E0AtanArgument = N3.frac (685703863691710129849) (850490831612500000000) := by simp only [q11EdgeS005G011082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (850490831612500000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 850490831612500000000 ≤ (685703863691710129849 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G011082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G011082E0AtanMagnitude = N3.frac (685703863691710129849) (850490831612500000000) := by simp only [q11EdgeS005G011082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (685703863691710129849 : Int) * 850490831612500000000 = (685703863691710129849 : Int) * 850490831612500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G011082E0AtanArgument = q11EdgeS005G011082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G011082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS005G011082E0AtanMagnitude = q11EdgeS005G011082E0AtanReduced := by
  have hBridge1 : q11EdgeS005G011082E0AtanMagnitude = N3.frac (685703863691710129849) (850490831612500000000) := by simp only [q11EdgeS005G011082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (850490831612500000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (685703863691710129849 : Int) * 1 ≤ (1 : Int) * 850490831612500000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G011082E0AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G011082E0AtanReduced = N3.frac (685703863691710129849) (850490831612500000000) := by simp only [q11EdgeS005G011082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (685703863691710129849 : Int) * 850490831612500000000 = (685703863691710129849 : Int) * 850490831612500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G011082E0AtanMagnitude = q11EdgeS005G011082E0AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G011082E0AtanIndex_exact : atIdx q11EdgeS005G011082E0AtanReduced = q11EdgeS005G011082E0AtanIndex := by
  have hBridge1 : q11EdgeS005G011082E0AtanReduced = N3.frac (685703863691710129849) (850490831612500000000) := by simp only [q11EdgeS005G011082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (850490831612500000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 850490831612500000000 ≤ (685703863691710129849 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G011082E0AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (850490831612500000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 850490831612500000000 ≤ (685703863691710129849 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G011082E0AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (850490831612500000000 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 850490831612500000000 ≤ (685703863691710129849 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G011082E0AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G011082E0AtanIndex]
theorem q11EdgeS005G011082E0AtanRatio_exact : (q11EdgeS005G011082E0AtanReduced - (q11EdgeS005G011082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS005G011082E0AtanReduced * ((q11EdgeS005G011082E0AtanIndex : Rat) / 4)) = q11EdgeS005G011082E0AtanRatio := by
  have hBridge1 : q11EdgeS005G011082E0AtanReduced = N3.frac (685703863691710129849) (850490831612500000000) := by simp only [q11EdgeS005G011082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G011082E0AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G011082E0AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G011082E0AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G011082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((685703863691710129849 : Int) * 4 - (3 : Int) * 850490831612500000000) * (850490831612500000000 : Int) = (47835739982335129849 : Int) * 850490831612500000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G011082E0AtanReduced - ((q11EdgeS005G011082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (47835739982335129849) (850490831612500000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3401963326450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (685703863691710129849 : Int) * (3 : Int) * (3401963326450000000000 : Int) = (2057111591075130389547 : Int) * 850490831612500000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G011082E0AtanReduced * ((q11EdgeS005G011082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (2057111591075130389547) (3401963326450000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (3401963326450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3401963326450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 3401963326450000000000 + (2057111591075130389547 : Int) * 1) * (3401963326450000000000 : Int) = (5459074917525130389547 : Int) * 1 * 3401963326450000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G011082E0AtanReduced * ((q11EdgeS005G011082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (5459074917525130389547) (3401963326450000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (3401963326450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5459074917525130389547 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5459074917525130389547 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (47835739982335129849 : Int) * 3401963326450000000000 * (5459074917525130389547 : Int) = (191342959929340519396 : Int) * 850490831612500000000 * (5459074917525130389547 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G011082E0AtanReduced - ((q11EdgeS005G011082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G011082E0AtanReduced * ((q11EdgeS005G011082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (191342959929340519396) (5459074917525130389547) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G011082E0AtanRatio = N3.frac (191342959929340519396) (5459074917525130389547) := by simp only [q11EdgeS005G011082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (5459074917525130389547 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (5459074917525130389547 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (191342959929340519396 : Int) * 5459074917525130389547 = (191342959929340519396 : Int) * 5459074917525130389547 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G011082E0AtanReduced - ((q11EdgeS005G011082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G011082E0AtanReduced * ((q11EdgeS005G011082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G011082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G011082E0AtanDown_exact : rdn q11EdgeS005G011082E0AtanRatio = q11EdgeS005G011082E0AtanDown := by
  have hBridge1 : q11EdgeS005G011082E0AtanRatio = N3.frac (191342959929340519396) (5459074917525130389547) := by simp only [q11EdgeS005G011082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (5459074917525130389547 : Nat) := by decide +kernel
  have hInt3 : (38538362728 : Int) * 5459074917525130389547 ≤ (191342959929340519396 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (191342959929340519396 : Int) * 1099511627776 < ((38538362728 : Int)+1) * 5459074917525130389547 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G011082E0AtanRatio) = N3.frac (38538362728) 1099511627776 := root129_rdn_cert (38538362728 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G011082E0AtanDown = N3.frac (4817295341) (137438953472) := by simp only [q11EdgeS005G011082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (38538362728 : Int) * 137438953472 = (4817295341 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G011082E0AtanRatio) = q11EdgeS005G011082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G011082E0AtanUp_exact : rup q11EdgeS005G011082E0AtanRatio = q11EdgeS005G011082E0AtanUp := by
  have hBridge1 : q11EdgeS005G011082E0AtanRatio = N3.frac (191342959929340519396) (5459074917525130389547) := by simp only [q11EdgeS005G011082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (5459074917525130389547 : Nat) := by decide +kernel
  have hInt3 : ((38538362729 : Int)-1) * 5459074917525130389547 < (191342959929340519396 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (191342959929340519396 : Int) * 1099511627776 ≤ (38538362729 : Int) * 5459074917525130389547 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G011082E0AtanRatio) = N3.frac (38538362729) 1099511627776 := root129_rup_cert (38538362729 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G011082E0AtanUp = N3.frac (38538362729) (1099511627776) := by simp only [q11EdgeS005G011082E0AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (38538362729 : Int) * 1099511627776 = (38538362729 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G011082E0AtanRatio) = q11EdgeS005G011082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G011082E0AtanH0 : Rat := ((8329594906213835662273482861549680175057298786045173223191906664491899049480851605865143048832025644610720353799277 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS005G011082E0AtanH1 : Rat := ((146940237171313157320496676402851143956003735744937736809994948683863203829367472160626450843 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS005G011082E0AtanH2 : Rat := ((4666715925685452078126026672520461475124831425887456316336560563595677 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS005G011082E0AtanH3 : Rat := ((35290660966853905699472305301439304332964620079 : Rat) / (693 * 2 ^ 148))
def q11EdgeS005G011082E0AtanH4 : Rat := ((207575268236642606646095 : Rat) / (99 * 2 ^ 74))
def q11EdgeS005G011082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G011082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G011082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G011082E0AtanP1 : Rat := ((23206334402420306281 : Rat) / (1 * 2 ^ 74))
def q11EdgeS005G011082E0AtanP2 : Rat := ((538533956396956233820470615293848050961 : Rat) / (1 * 2 ^ 148))
def q11EdgeS005G011082E0AtanP3 : Rat := ((12497399079206202621401763965880581789960842456800516386041 : Rat) / (1 * 2 ^ 222))
def q11EdgeS005G011082E0AtanP4 : Rat := ((290018822192558758073972320040832325835482114760406787089392699083578453023521 : Rat) / (1 * 2 ^ 296))
def q11EdgeS005G011082E0AtanP5 : Rat := ((6730273770796594108474173748839371276482925995036631716243825024759581987566047265231491317035401 : Rat) / (1 * 2 ^ 370))
def q11EdgeS005G011082E0AtanP6 : Rat := ((156184983744944041142630100873415699778418883291835429231845450027567878642564931722608049012202583597712143339653681 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS005G011082E0AtanH6_exact : hsum (-q11EdgeS005G011082E0AtanDown ^ 2) 6 0 = q11EdgeS005G011082E0AtanH6 := by
  have hBridge1 : q11EdgeS005G011082E0AtanDown = N3.frac (4817295341) (137438953472) := by simp only [q11EdgeS005G011082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4817295341 : Int) * (4817295341 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (23206334402420306281 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G011082E0AtanDown * q11EdgeS005G011082E0AtanDown) = N3.frac (23206334402420306281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082E0AtanDown ^ 2) = (q11EdgeS005G011082E0AtanDown * q11EdgeS005G011082E0AtanDown) := pow_two q11EdgeS005G011082E0AtanDown
  have hBridge8 : (q11EdgeS005G011082E0AtanDown ^ 2) = N3.frac (23206334402420306281) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082E0AtanDown ^ 2)) = N3.frac (-23206334402420306281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23206334402420306281) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082E0AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G011082E0AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G011082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G011082E0AtanH5_exact : hsum (-q11EdgeS005G011082E0AtanDown ^ 2) 5 1 = q11EdgeS005G011082E0AtanH5 := by
  have hBridge1 : q11EdgeS005G011082E0AtanDown = N3.frac (4817295341) (137438953472) := by simp only [q11EdgeS005G011082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4817295341 : Int) * (4817295341 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (23206334402420306281 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G011082E0AtanDown * q11EdgeS005G011082E0AtanDown) = N3.frac (23206334402420306281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082E0AtanDown ^ 2) = (q11EdgeS005G011082E0AtanDown * q11EdgeS005G011082E0AtanDown) := pow_two q11EdgeS005G011082E0AtanDown
  have hBridge8 : (q11EdgeS005G011082E0AtanDown ^ 2) = N3.frac (23206334402420306281) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082E0AtanDown ^ 2)) = N3.frac (-23206334402420306281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23206334402420306281) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082E0AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G011082E0AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G011082E0AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G011082E0AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-23206334402420306281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G011082E0AtanDown ^ 2)) * q11EdgeS005G011082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G011082E0AtanDown ^ 2)) * q11EdgeS005G011082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G011082E0AtanDown ^ 2)) * q11EdgeS005G011082E0AtanH6)) = q11EdgeS005G011082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G011082E0AtanDown ^ 2) 5 0 q11EdgeS005G011082E0AtanH6 q11EdgeS005G011082E0AtanH5 q11EdgeS005G011082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3faa44dbde3b4edf : q11EdgeS005G011082E0AtanH4 = N3.frac (207575268236642606646095) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS005G011082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082E0AtanH4_exact : hsum (-q11EdgeS005G011082E0AtanDown ^ 2) 4 2 = q11EdgeS005G011082E0AtanH4 := by
  have hBridge1 : q11EdgeS005G011082E0AtanDown = N3.frac (4817295341) (137438953472) := by simp only [q11EdgeS005G011082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4817295341 : Int) * (4817295341 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (23206334402420306281 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G011082E0AtanDown * q11EdgeS005G011082E0AtanDown) = N3.frac (23206334402420306281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082E0AtanDown ^ 2) = (q11EdgeS005G011082E0AtanDown * q11EdgeS005G011082E0AtanDown) := pow_two q11EdgeS005G011082E0AtanDown
  have hBridge8 : (q11EdgeS005G011082E0AtanDown ^ 2) = N3.frac (23206334402420306281) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082E0AtanDown ^ 2)) = N3.frac (-23206334402420306281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23206334402420306281) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082E0AtanH4 = N3.frac (207575268236642606646095) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_3faa44dbde3b4edf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G011082E0AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G011082E0AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-23206334402420306281 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-23206334402420306281 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G011082E0AtanDown ^ 2)) * q11EdgeS005G011082E0AtanH5) = N3.frac (-23206334402420306281) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-23206334402420306281 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207575268236642606646095 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G011082E0AtanDown ^ 2)) * q11EdgeS005G011082E0AtanH5)) = N3.frac (207575268236642606646095) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207575268236642606646095 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207575268236642606646095 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G011082E0AtanDown ^ 2)) * q11EdgeS005G011082E0AtanH5)) = q11EdgeS005G011082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G011082E0AtanDown ^ 2) 4 1 q11EdgeS005G011082E0AtanH5 q11EdgeS005G011082E0AtanH4 q11EdgeS005G011082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_dad4006c14678f75 : q11EdgeS005G011082E0AtanH3 = N3.frac (35290660966853905699472305301439304332964620079) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS005G011082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082E0AtanH3_exact : hsum (-q11EdgeS005G011082E0AtanDown ^ 2) 3 3 = q11EdgeS005G011082E0AtanH3 := by
  have hBridge1 : q11EdgeS005G011082E0AtanDown = N3.frac (4817295341) (137438953472) := by simp only [q11EdgeS005G011082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4817295341 : Int) * (4817295341 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (23206334402420306281 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G011082E0AtanDown * q11EdgeS005G011082E0AtanDown) = N3.frac (23206334402420306281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082E0AtanDown ^ 2) = (q11EdgeS005G011082E0AtanDown * q11EdgeS005G011082E0AtanDown) := pow_two q11EdgeS005G011082E0AtanDown
  have hBridge8 : (q11EdgeS005G011082E0AtanDown ^ 2) = N3.frac (23206334402420306281) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082E0AtanDown ^ 2)) = N3.frac (-23206334402420306281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23206334402420306281) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082E0AtanH3 = N3.frac (35290660966853905699472305301439304332964620079) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_dad4006c14678f75
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G011082E0AtanH4 = N3.frac (207575268236642606646095) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_3faa44dbde3b4edf
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-23206334402420306281 : Int) * (207575268236642606646095 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-4817061088371622388610348919385756072622695 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G011082E0AtanDown ^ 2)) * q11EdgeS005G011082E0AtanH4) = N3.frac (-4817061088371622388610348919385756072622695) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-4817061088371622388610348919385756072622695 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35290660966853905699472305301439304332964620079 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G011082E0AtanDown ^ 2)) * q11EdgeS005G011082E0AtanH4)) = N3.frac (35290660966853905699472305301439304332964620079) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35290660966853905699472305301439304332964620079 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35290660966853905699472305301439304332964620079 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G011082E0AtanDown ^ 2)) * q11EdgeS005G011082E0AtanH4)) = q11EdgeS005G011082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G011082E0AtanDown ^ 2) 3 2 q11EdgeS005G011082E0AtanH4 q11EdgeS005G011082E0AtanH3 q11EdgeS005G011082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_de63496b6d15da0f : q11EdgeS005G011082E0AtanH2 = N3.frac (4666715925685452078126026672520461475124831425887456316336560563595677) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS005G011082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082E0AtanH2_exact : hsum (-q11EdgeS005G011082E0AtanDown ^ 2) 2 4 = q11EdgeS005G011082E0AtanH2 := by
  have hBridge1 : q11EdgeS005G011082E0AtanDown = N3.frac (4817295341) (137438953472) := by simp only [q11EdgeS005G011082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4817295341 : Int) * (4817295341 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (23206334402420306281 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G011082E0AtanDown * q11EdgeS005G011082E0AtanDown) = N3.frac (23206334402420306281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082E0AtanDown ^ 2) = (q11EdgeS005G011082E0AtanDown * q11EdgeS005G011082E0AtanDown) := pow_two q11EdgeS005G011082E0AtanDown
  have hBridge8 : (q11EdgeS005G011082E0AtanDown ^ 2) = N3.frac (23206334402420306281) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082E0AtanDown ^ 2)) = N3.frac (-23206334402420306281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23206334402420306281) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082E0AtanH2 = N3.frac (4666715925685452078126026672520461475124831425887456316336560563595677) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_de63496b6d15da0f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G011082E0AtanH3 = N3.frac (35290660966853905699472305301439304332964620079) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_dad4006c14678f75
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-23206334402420306281 : Int) * (35290660966853905699472305301439304332964620079 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-818966879679253260006738261137907816560769063539573202927982416199 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G011082E0AtanDown ^ 2)) * q11EdgeS005G011082E0AtanH3) = N3.frac (-818966879679253260006738261137907816560769063539573202927982416199) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-818966879679253260006738261137907816560769063539573202927982416199 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4666715925685452078126026672520461475124831425887456316336560563595677 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G011082E0AtanDown ^ 2)) * q11EdgeS005G011082E0AtanH3)) = N3.frac (4666715925685452078126026672520461475124831425887456316336560563595677) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4666715925685452078126026672520461475124831425887456316336560563595677 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4666715925685452078126026672520461475124831425887456316336560563595677 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G011082E0AtanDown ^ 2)) * q11EdgeS005G011082E0AtanH3)) = q11EdgeS005G011082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G011082E0AtanDown ^ 2) 2 3 q11EdgeS005G011082E0AtanH3 q11EdgeS005G011082E0AtanH2 q11EdgeS005G011082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_bf85cfbbbf70e4e9 : q11EdgeS005G011082E0AtanH1 = N3.frac (146940237171313157320496676402851143956003735744937736809994948683863203829367472160626450843) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS005G011082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082E0AtanH1_exact : hsum (-q11EdgeS005G011082E0AtanDown ^ 2) 1 5 = q11EdgeS005G011082E0AtanH1 := by
  have hBridge1 : q11EdgeS005G011082E0AtanDown = N3.frac (4817295341) (137438953472) := by simp only [q11EdgeS005G011082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4817295341 : Int) * (4817295341 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (23206334402420306281 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G011082E0AtanDown * q11EdgeS005G011082E0AtanDown) = N3.frac (23206334402420306281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082E0AtanDown ^ 2) = (q11EdgeS005G011082E0AtanDown * q11EdgeS005G011082E0AtanDown) := pow_two q11EdgeS005G011082E0AtanDown
  have hBridge8 : (q11EdgeS005G011082E0AtanDown ^ 2) = N3.frac (23206334402420306281) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082E0AtanDown ^ 2)) = N3.frac (-23206334402420306281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23206334402420306281) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082E0AtanH1 = N3.frac (146940237171313157320496676402851143956003735744937736809994948683863203829367472160626450843) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_bf85cfbbbf70e4e9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G011082E0AtanH2 = N3.frac (4666715925685452078126026672520461475124831425887456316336560563595677) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_de63496b6d15da0f
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-23206334402420306281 : Int) * (4666715925685452078126026672520461475124831425887456316336560563595677 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-108297370332557032006746729200842044899138922822036282801440003906196247298396316987547237 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G011082E0AtanDown ^ 2)) * q11EdgeS005G011082E0AtanH2) = N3.frac (-108297370332557032006746729200842044899138922822036282801440003906196247298396316987547237) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-108297370332557032006746729200842044899138922822036282801440003906196247298396316987547237 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (146940237171313157320496676402851143956003735744937736809994948683863203829367472160626450843 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G011082E0AtanDown ^ 2)) * q11EdgeS005G011082E0AtanH2)) = N3.frac (146940237171313157320496676402851143956003735744937736809994948683863203829367472160626450843) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (146940237171313157320496676402851143956003735744937736809994948683863203829367472160626450843 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (146940237171313157320496676402851143956003735744937736809994948683863203829367472160626450843 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G011082E0AtanDown ^ 2)) * q11EdgeS005G011082E0AtanH2)) = q11EdgeS005G011082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G011082E0AtanDown ^ 2) 1 4 q11EdgeS005G011082E0AtanH2 q11EdgeS005G011082E0AtanH1 q11EdgeS005G011082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_32a2f4d560e54632 : q11EdgeS005G011082E0AtanH0 = N3.frac (8329594906213835662273482861549680175057298786045173223191906664491899049480851605865143048832025644610720353799277) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS005G011082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082E0AtanH0_exact : hsum (-q11EdgeS005G011082E0AtanDown ^ 2) 0 6 = q11EdgeS005G011082E0AtanH0 := by
  have hBridge1 : q11EdgeS005G011082E0AtanDown = N3.frac (4817295341) (137438953472) := by simp only [q11EdgeS005G011082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4817295341 : Int) * (4817295341 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (23206334402420306281 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G011082E0AtanDown * q11EdgeS005G011082E0AtanDown) = N3.frac (23206334402420306281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082E0AtanDown ^ 2) = (q11EdgeS005G011082E0AtanDown * q11EdgeS005G011082E0AtanDown) := pow_two q11EdgeS005G011082E0AtanDown
  have hBridge8 : (q11EdgeS005G011082E0AtanDown ^ 2) = N3.frac (23206334402420306281) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082E0AtanDown ^ 2)) = N3.frac (-23206334402420306281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23206334402420306281) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082E0AtanH0 = N3.frac (8329594906213835662273482861549680175057298786045173223191906664491899049480851605865143048832025644610720353799277) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_32a2f4d560e54632
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G011082E0AtanH1 = N3.frac (146940237171313157320496676402851143956003735744937736809994948683863203829367472160626450843) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_bf85cfbbbf70e4e9
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-23206334402420306281 : Int) * (146940237171313157320496676402851143956003735744937736809994948683863203829367472160626450843 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-3409944280968443594856612754373891996003006689371009256874869059823725069797488895015189276875276739070050644883 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G011082E0AtanDown ^ 2)) * q11EdgeS005G011082E0AtanH1) = N3.frac (-3409944280968443594856612754373891996003006689371009256874869059823725069797488895015189276875276739070050644883) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-3409944280968443594856612754373891996003006689371009256874869059823725069797488895015189276875276739070050644883 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8329594906213835662273482861549680175057298786045173223191906664491899049480851605865143048832025644610720353799277 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G011082E0AtanDown ^ 2)) * q11EdgeS005G011082E0AtanH1)) = N3.frac (8329594906213835662273482861549680175057298786045173223191906664491899049480851605865143048832025644610720353799277) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8329594906213835662273482861549680175057298786045173223191906664491899049480851605865143048832025644610720353799277 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8329594906213835662273482861549680175057298786045173223191906664491899049480851605865143048832025644610720353799277 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G011082E0AtanDown ^ 2)) * q11EdgeS005G011082E0AtanH1)) = q11EdgeS005G011082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G011082E0AtanDown ^ 2) 0 5 q11EdgeS005G011082E0AtanH1 q11EdgeS005G011082E0AtanH0 q11EdgeS005G011082E0AtanH1_exact hBridge33
theorem q11EdgeS005G011082E0AtanP0_exact : (q11EdgeS005G011082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G011082E0AtanP0 := by
  have hBridge1 : q11EdgeS005G011082E0AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G011082E0AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G011082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_57095c90d477b309 : q11EdgeS005G011082E0AtanP1 = N3.frac (23206334402420306281) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS005G011082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082E0AtanP1_exact : (q11EdgeS005G011082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G011082E0AtanP1 := by
  have hBridge1 : q11EdgeS005G011082E0AtanP1 = N3.frac (23206334402420306281) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_57095c90d477b309
  have hBridge2 : q11EdgeS005G011082E0AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G011082E0AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082E0AtanDown = N3.frac (4817295341) (137438953472) := by simp only [q11EdgeS005G011082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4817295341 : Int) * (4817295341 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (23206334402420306281 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G011082E0AtanDown * q11EdgeS005G011082E0AtanDown) = N3.frac (23206334402420306281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082E0AtanDown ^ 2) = (q11EdgeS005G011082E0AtanDown * q11EdgeS005G011082E0AtanDown) := pow_two q11EdgeS005G011082E0AtanDown
  have hBridge10 : (q11EdgeS005G011082E0AtanDown ^ 2) = N3.frac (23206334402420306281) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (23206334402420306281 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (23206334402420306281 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G011082E0AtanP0 * (q11EdgeS005G011082E0AtanDown ^ 2)) = N3.frac (23206334402420306281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23206334402420306281 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (23206334402420306281 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G011082E0AtanP0 * (q11EdgeS005G011082E0AtanDown ^ 2)) = q11EdgeS005G011082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082E0AtanDown ^ 2) 0 q11EdgeS005G011082E0AtanP0 q11EdgeS005G011082E0AtanP1 q11EdgeS005G011082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6d5366556176c3fa : q11EdgeS005G011082E0AtanP2 = N3.frac (538533956396956233820470615293848050961) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS005G011082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082E0AtanP2_exact : (q11EdgeS005G011082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G011082E0AtanP2 := by
  have hBridge1 : q11EdgeS005G011082E0AtanP2 = N3.frac (538533956396956233820470615293848050961) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_6d5366556176c3fa
  have hBridge2 : q11EdgeS005G011082E0AtanP1 = N3.frac (23206334402420306281) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_57095c90d477b309
  have hBridge3 : q11EdgeS005G011082E0AtanDown = N3.frac (4817295341) (137438953472) := by simp only [q11EdgeS005G011082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4817295341 : Int) * (4817295341 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (23206334402420306281 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G011082E0AtanDown * q11EdgeS005G011082E0AtanDown) = N3.frac (23206334402420306281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082E0AtanDown ^ 2) = (q11EdgeS005G011082E0AtanDown * q11EdgeS005G011082E0AtanDown) := pow_two q11EdgeS005G011082E0AtanDown
  have hBridge10 : (q11EdgeS005G011082E0AtanDown ^ 2) = N3.frac (23206334402420306281) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23206334402420306281 : Int) * (23206334402420306281 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (538533956396956233820470615293848050961 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G011082E0AtanP1 * (q11EdgeS005G011082E0AtanDown ^ 2)) = N3.frac (538533956396956233820470615293848050961) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (538533956396956233820470615293848050961 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (538533956396956233820470615293848050961 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G011082E0AtanP1 * (q11EdgeS005G011082E0AtanDown ^ 2)) = q11EdgeS005G011082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082E0AtanDown ^ 2) 1 q11EdgeS005G011082E0AtanP1 q11EdgeS005G011082E0AtanP2 q11EdgeS005G011082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8bf04a1c2f30c592 : q11EdgeS005G011082E0AtanP3 = N3.frac (12497399079206202621401763965880581789960842456800516386041) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS005G011082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082E0AtanP3_exact : (q11EdgeS005G011082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G011082E0AtanP3 := by
  have hBridge1 : q11EdgeS005G011082E0AtanP3 = N3.frac (12497399079206202621401763965880581789960842456800516386041) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_8bf04a1c2f30c592
  have hBridge2 : q11EdgeS005G011082E0AtanP2 = N3.frac (538533956396956233820470615293848050961) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_6d5366556176c3fa
  have hBridge3 : q11EdgeS005G011082E0AtanDown = N3.frac (4817295341) (137438953472) := by simp only [q11EdgeS005G011082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4817295341 : Int) * (4817295341 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (23206334402420306281 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G011082E0AtanDown * q11EdgeS005G011082E0AtanDown) = N3.frac (23206334402420306281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082E0AtanDown ^ 2) = (q11EdgeS005G011082E0AtanDown * q11EdgeS005G011082E0AtanDown) := pow_two q11EdgeS005G011082E0AtanDown
  have hBridge10 : (q11EdgeS005G011082E0AtanDown ^ 2) = N3.frac (23206334402420306281) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (538533956396956233820470615293848050961 : Int) * (23206334402420306281 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (12497399079206202621401763965880581789960842456800516386041 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G011082E0AtanP2 * (q11EdgeS005G011082E0AtanDown ^ 2)) = N3.frac (12497399079206202621401763965880581789960842456800516386041) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12497399079206202621401763965880581789960842456800516386041 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (12497399079206202621401763965880581789960842456800516386041 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G011082E0AtanP2 * (q11EdgeS005G011082E0AtanDown ^ 2)) = q11EdgeS005G011082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082E0AtanDown ^ 2) 2 q11EdgeS005G011082E0AtanP2 q11EdgeS005G011082E0AtanP3 q11EdgeS005G011082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_89baab921dd6d3fe : q11EdgeS005G011082E0AtanP4 = N3.frac (290018822192558758073972320040832325835482114760406787089392699083578453023521) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS005G011082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082E0AtanP4_exact : (q11EdgeS005G011082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G011082E0AtanP4 := by
  have hBridge1 : q11EdgeS005G011082E0AtanP4 = N3.frac (290018822192558758073972320040832325835482114760406787089392699083578453023521) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_89baab921dd6d3fe
  have hBridge2 : q11EdgeS005G011082E0AtanP3 = N3.frac (12497399079206202621401763965880581789960842456800516386041) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_8bf04a1c2f30c592
  have hBridge3 : q11EdgeS005G011082E0AtanDown = N3.frac (4817295341) (137438953472) := by simp only [q11EdgeS005G011082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4817295341 : Int) * (4817295341 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (23206334402420306281 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G011082E0AtanDown * q11EdgeS005G011082E0AtanDown) = N3.frac (23206334402420306281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082E0AtanDown ^ 2) = (q11EdgeS005G011082E0AtanDown * q11EdgeS005G011082E0AtanDown) := pow_two q11EdgeS005G011082E0AtanDown
  have hBridge10 : (q11EdgeS005G011082E0AtanDown ^ 2) = N3.frac (23206334402420306281) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12497399079206202621401763965880581789960842456800516386041 : Int) * (23206334402420306281 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (290018822192558758073972320040832325835482114760406787089392699083578453023521 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G011082E0AtanP3 * (q11EdgeS005G011082E0AtanDown ^ 2)) = N3.frac (290018822192558758073972320040832325835482114760406787089392699083578453023521) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (290018822192558758073972320040832325835482114760406787089392699083578453023521 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (290018822192558758073972320040832325835482114760406787089392699083578453023521 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G011082E0AtanP3 * (q11EdgeS005G011082E0AtanDown ^ 2)) = q11EdgeS005G011082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082E0AtanDown ^ 2) 3 q11EdgeS005G011082E0AtanP3 q11EdgeS005G011082E0AtanP4 q11EdgeS005G011082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_50cd9653435c2072 : q11EdgeS005G011082E0AtanP5 = N3.frac (6730273770796594108474173748839371276482925995036631716243825024759581987566047265231491317035401) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS005G011082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082E0AtanP5_exact : (q11EdgeS005G011082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G011082E0AtanP5 := by
  have hBridge1 : q11EdgeS005G011082E0AtanP5 = N3.frac (6730273770796594108474173748839371276482925995036631716243825024759581987566047265231491317035401) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_50cd9653435c2072
  have hBridge2 : q11EdgeS005G011082E0AtanP4 = N3.frac (290018822192558758073972320040832325835482114760406787089392699083578453023521) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_89baab921dd6d3fe
  have hBridge3 : q11EdgeS005G011082E0AtanDown = N3.frac (4817295341) (137438953472) := by simp only [q11EdgeS005G011082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4817295341 : Int) * (4817295341 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (23206334402420306281 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G011082E0AtanDown * q11EdgeS005G011082E0AtanDown) = N3.frac (23206334402420306281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082E0AtanDown ^ 2) = (q11EdgeS005G011082E0AtanDown * q11EdgeS005G011082E0AtanDown) := pow_two q11EdgeS005G011082E0AtanDown
  have hBridge10 : (q11EdgeS005G011082E0AtanDown ^ 2) = N3.frac (23206334402420306281) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (290018822192558758073972320040832325835482114760406787089392699083578453023521 : Int) * (23206334402420306281 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (6730273770796594108474173748839371276482925995036631716243825024759581987566047265231491317035401 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G011082E0AtanP4 * (q11EdgeS005G011082E0AtanDown ^ 2)) = N3.frac (6730273770796594108474173748839371276482925995036631716243825024759581987566047265231491317035401) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6730273770796594108474173748839371276482925995036631716243825024759581987566047265231491317035401 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (6730273770796594108474173748839371276482925995036631716243825024759581987566047265231491317035401 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G011082E0AtanP4 * (q11EdgeS005G011082E0AtanDown ^ 2)) = q11EdgeS005G011082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082E0AtanDown ^ 2) 4 q11EdgeS005G011082E0AtanP4 q11EdgeS005G011082E0AtanP5 q11EdgeS005G011082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9a65e1ed7bc2269f : q11EdgeS005G011082E0AtanP6 = N3.frac (156184983744944041142630100873415699778418883291835429231845450027567878642564931722608049012202583597712143339653681) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS005G011082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082E0AtanP6_exact : (q11EdgeS005G011082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G011082E0AtanP6 := by
  have hBridge1 : q11EdgeS005G011082E0AtanP6 = N3.frac (156184983744944041142630100873415699778418883291835429231845450027567878642564931722608049012202583597712143339653681) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_9a65e1ed7bc2269f
  have hBridge2 : q11EdgeS005G011082E0AtanP5 = N3.frac (6730273770796594108474173748839371276482925995036631716243825024759581987566047265231491317035401) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_50cd9653435c2072
  have hBridge3 : q11EdgeS005G011082E0AtanDown = N3.frac (4817295341) (137438953472) := by simp only [q11EdgeS005G011082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4817295341 : Int) * (4817295341 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (23206334402420306281 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G011082E0AtanDown * q11EdgeS005G011082E0AtanDown) = N3.frac (23206334402420306281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082E0AtanDown ^ 2) = (q11EdgeS005G011082E0AtanDown * q11EdgeS005G011082E0AtanDown) := pow_two q11EdgeS005G011082E0AtanDown
  have hBridge10 : (q11EdgeS005G011082E0AtanDown ^ 2) = N3.frac (23206334402420306281) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6730273770796594108474173748839371276482925995036631716243825024759581987566047265231491317035401 : Int) * (23206334402420306281 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (156184983744944041142630100873415699778418883291835429231845450027567878642564931722608049012202583597712143339653681 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G011082E0AtanP5 * (q11EdgeS005G011082E0AtanDown ^ 2)) = N3.frac (156184983744944041142630100873415699778418883291835429231845450027567878642564931722608049012202583597712143339653681) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (156184983744944041142630100873415699778418883291835429231845450027567878642564931722608049012202583597712143339653681 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (156184983744944041142630100873415699778418883291835429231845450027567878642564931722608049012202583597712143339653681 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G011082E0AtanP5 * (q11EdgeS005G011082E0AtanDown ^ 2)) = q11EdgeS005G011082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082E0AtanDown ^ 2) 5 q11EdgeS005G011082E0AtanP5 q11EdgeS005G011082E0AtanP6 q11EdgeS005G011082E0AtanP5_exact hBridge19
def q11EdgeS005G011082E0AtanSeries : QI := ⟨((9853492386278419439050275742198747235558481006593234248077348574122630588676204924622989410823761614162040200156311378293126518059354958566614961979 : Rat) / (45045 * 2 ^ 481)), ((9853492386534204212513517332038702689015901036163432776385756355425207885304516633931551103688889467119573073185075693595344237931111331391225393349 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS005G011082E0AtanShifted : QI := ⟨((18199030645398029027588535760941861944944487823169535011938674490056740214332823963788154564013967059774085515579500260254138612027825021604403080555339250686573643 : Rat) / (4295825958251953125 * 2 ^ 481)), ((18199030645422422564513325181712309026852006984775585968740403595813048249955345665581940749547051980435455912179627891153950025611245192911133478685655706682442677 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS005G011082E0AtanPositive : QI := ⟨((18199030645398029027588535760941861944944487823169535011938674490056740214332823963788154564013967059774085515579500260254138612027825021604403080555339250686573643 : Rat) / (4295825958251953125 * 2 ^ 481)), ((18199030645422422564513325181712309026852006984775585968740403595813048249955345665581940749547051980435455912179627891153950025611245192911133478685655706682442677 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS005G011082E0AtanValue : QI := ⟨((373029772035 : Rat) / 549755813888), ((93257443009 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_d025430f6e60858d : q11EdgeS005G011082E0AtanSeries.lo = N3.frac (9853492386278419439050275742198747235558481006593234248077348574122630588676204924622989410823761614162040200156311378293126518059354958566614961979) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G011082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a1b1883f55b8d1cf : q11EdgeS005G011082E0AtanSeries.hi = N3.frac (9853492386534204212513517332038702689015901036163432776385756355425207885304516633931551103688889467119573073185075693595344237931111331391225393349) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G011082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082E0AtanSeries_exact : atser q11EdgeS005G011082E0AtanRatio = q11EdgeS005G011082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G011082E0AtanRatio q11EdgeS005G011082E0AtanDown q11EdgeS005G011082E0AtanUp q11EdgeS005G011082E0AtanH0 q11EdgeS005G011082E0AtanP6 q11EdgeS005G011082E0AtanSeries
    q11EdgeS005G011082E0AtanDown_exact q11EdgeS005G011082E0AtanUp_exact q11EdgeS005G011082E0AtanH0_exact q11EdgeS005G011082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G011082E0AtanDown = N3.frac (4817295341) (137438953472) := by simp only [q11EdgeS005G011082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G011082E0AtanUp = N3.frac (38538362729) (1099511627776) := by simp only [q11EdgeS005G011082E0AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G011082E0AtanH0 = N3.frac (8329594906213835662273482861549680175057298786045173223191906664491899049480851605865143048832025644610720353799277) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_32a2f4d560e54632
  have hBridge7 : q11EdgeS005G011082E0AtanP6 = N3.frac (156184983744944041142630100873415699778418883291835429231845450027567878642564931722608049012202583597712143339653681) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_9a65e1ed7bc2269f
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (137438953472 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 137438953472 ≤ (4817295341 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G011082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (4817295341 : Int) * (8329594906213835662273482861549680175057298786045173223191906664491899049480851605865143048832025644610720353799277 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (40126118734121242485609698456786622347343589850060368783620325123763675423306434909646521883437052629375744919011128741268457 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G011082E0AtanDown * q11EdgeS005G011082E0AtanH0) = N3.frac (40126118734121242485609698456786622347343589850060368783620325123763675423306434909646521883437052629375744919011128741268457) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (4817295341 : Int) * (156184983744944041142630100873415699778418883291835429231845450027567878642564931722608049012202583597712143339653681 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (752389194528679661702104301423865481298832018828181556577304295249851063346081449877302858875583158113421726369237858034800221 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G011082E0AtanDown * q11EdgeS005G011082E0AtanP6) = N3.frac (752389194528679661702104301423865481298832018828181556577304295249851063346081449877302858875583158113421726369237858034800221) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (752389194528679661702104301423865481298832018828181556577304295249851063346081449877302858875583158113421726369237858034800221 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (752389194528679661702104301423865481298832018828181556577304295249851063346081449877302858875583158113421726369237858034800221 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G011082E0AtanDown * q11EdgeS005G011082E0AtanP6) / (13 : Rat)) = N3.frac (752389194528679661702104301423865481298832018828181556577304295249851063346081449877302858875583158113421726369237858034800221) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((40126118734121242485609698456786622347343589850060368783620325123763675423306434909646521883437052629375744919011128741268457 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (752389194528679661702104301423865481298832018828181556577304295249851063346081449877302858875583158113421726369237858034800221 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (9853492386278419439050275742198747235558481006593234248077348574122630588676204924622989410823761614162040200156311378293126518059354958566614961979 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G011082E0AtanDown * q11EdgeS005G011082E0AtanH0) - ((q11EdgeS005G011082E0AtanDown * q11EdgeS005G011082E0AtanP6) / (13 : Rat))) = N3.frac (9853492386278419439050275742198747235558481006593234248077348574122630588676204924622989410823761614162040200156311378293126518059354958566614961979) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((40126118734121242485609698456786622347343589850060368783620325123763675423306434909646521883437052629375744919011128741268457 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (752389194528679661702104301423865481298832018828181556577304295249851063346081449877302858875583158113421726369237858034800221 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (9853492386278419444264332860282497291154063815460622033478254464601928775756923690704457279812106061811749012164102664019139081798173314747780493509 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G011082E0AtanDown * q11EdgeS005G011082E0AtanH0) + ((q11EdgeS005G011082E0AtanDown * q11EdgeS005G011082E0AtanP6) / (13 : Rat))) = N3.frac (9853492386278419444264332860282497291154063815460622033478254464601928775756923690704457279812106061811749012164102664019139081798173314747780493509) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((38538362729 : Int) * 137438953472 - (4817295341 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := by decide +kernel
  have hBridge43 : (q11EdgeS005G011082E0AtanUp - q11EdgeS005G011082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((9853492386278419444264332860282497291154063815460622033478254464601928775756923690704457279812106061811749012164102664019139081798173314747780493509 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (9853492386534204212513517332038702689015901036163432776385756355425207885304516633931551103688889467119573073185075693595344237931111331391225393349 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G011082E0AtanDown * q11EdgeS005G011082E0AtanH0) + ((q11EdgeS005G011082E0AtanDown * q11EdgeS005G011082E0AtanP6) / (13 : Rat))) + (q11EdgeS005G011082E0AtanUp - q11EdgeS005G011082E0AtanDown)) = N3.frac (9853492386534204212513517332038702689015901036163432776385756355425207885304516633931551103688889467119573073185075693595344237931111331391225393349) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G011082E0AtanSeries.lo = N3.frac (9853492386278419439050275742198747235558481006593234248077348574122630588676204924622989410823761614162040200156311378293126518059354958566614961979) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d025430f6e60858d
  have hBridge52 : q11EdgeS005G011082E0AtanSeries.hi = N3.frac (9853492386534204212513517332038702689015901036163432776385756355425207885304516633931551103688889467119573073185075693595344237931111331391225393349) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a1b1883f55b8d1cf
  have hInt53 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (9853492386278419439050275742198747235558481006593234248077348574122630588676204924622989410823761614162040200156311378293126518059354958566614961979 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (9853492386278419439050275742198747235558481006593234248077348574122630588676204924622989410823761614162040200156311378293126518059354958566614961979 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G011082E0AtanDown * q11EdgeS005G011082E0AtanH0) - ((q11EdgeS005G011082E0AtanDown * q11EdgeS005G011082E0AtanP6) / (13 : Rat))) = q11EdgeS005G011082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (9853492386534204212513517332038702689015901036163432776385756355425207885304516633931551103688889467119573073185075693595344237931111331391225393349 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (9853492386534204212513517332038702689015901036163432776385756355425207885304516633931551103688889467119573073185075693595344237931111331391225393349 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G011082E0AtanDown * q11EdgeS005G011082E0AtanH0) + ((q11EdgeS005G011082E0AtanDown * q11EdgeS005G011082E0AtanP6) / (13 : Rat))) + (q11EdgeS005G011082E0AtanUp - q11EdgeS005G011082E0AtanDown)) = q11EdgeS005G011082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_8ac11f317adb6f34 : q11EdgeS005G011082E0AtanShifted.lo = N3.frac (18199030645398029027588535760941861944944487823169535011938674490056740214332823963788154564013967059774085515579500260254138612027825021604403080555339250686573643) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G011082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0c9b0e098edfa0f3 : q11EdgeS005G011082E0AtanShifted.hi = N3.frac (18199030645422422564513325181712309026852006984775585968740403595813048249955345665581940749547051980435455912179627891153950025611245192911133478685655706682442677) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G011082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082E0AtanShifted_exact : atanS q11EdgeS005G011082E0AtanReduced = q11EdgeS005G011082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G011082E0AtanReduced q11EdgeS005G011082E0AtanRatio q11EdgeS005G011082E0AtanIndex q11EdgeS005G011082E0AtanSeries q11EdgeS005G011082E0AtanShifted
    q11EdgeS005G011082E0AtanIndex_exact q11EdgeS005G011082E0AtanRatio_exact q11EdgeS005G011082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G011082E0AtanSeries.lo = N3.frac (9853492386278419439050275742198747235558481006593234248077348574122630588676204924622989410823761614162040200156311378293126518059354958566614961979) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d025430f6e60858d
  have hBridge9 : q11EdgeS005G011082E0AtanSeries.hi = N3.frac (9853492386534204212513517332038702689015901036163432776385756355425207885304516633931551103688889467119573073185075693595344237931111331391225393349) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a1b1883f55b8d1cf
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (9853492386278419439050275742198747235558481006593234248077348574122630588676204924622989410823761614162040200156311378293126518059354958566614961979 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (18199030645398029027588535760941861944944487823169535011938674490056740214332823963788154564013967059774085515579500260254138612027825021604403080555339250686573643 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G011082E0AtanSeries.lo) = N3.frac (18199030645398029027588535760941861944944487823169535011938674490056740214332823963788154564013967059774085515579500260254138612027825021604403080555339250686573643) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (9853492386534204212513517332038702689015901036163432776385756355425207885304516633931551103688889467119573073185075693595344237931111331391225393349 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (18199030645422422564513325181712309026852006984775585968740403595813048249955345665581940749547051980435455912179627891153950025611245192911133478685655706682442677 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G011082E0AtanSeries.hi) = N3.frac (18199030645422422564513325181712309026852006984775585968740403595813048249955345665581940749547051980435455912179627891153950025611245192911133478685655706682442677) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G011082E0AtanShifted.lo = N3.frac (18199030645398029027588535760941861944944487823169535011938674490056740214332823963788154564013967059774085515579500260254138612027825021604403080555339250686573643) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_8ac11f317adb6f34
  have hBridge21 : q11EdgeS005G011082E0AtanShifted.hi = N3.frac (18199030645422422564513325181712309026852006984775585968740403595813048249955345665581940749547051980435455912179627891153950025611245192911133478685655706682442677) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_0c9b0e098edfa0f3
  have hInt22 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (18199030645398029027588535760941861944944487823169535011938674490056740214332823963788154564013967059774085515579500260254138612027825021604403080555339250686573643 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (18199030645398029027588535760941861944944487823169535011938674490056740214332823963788154564013967059774085515579500260254138612027825021604403080555339250686573643 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G011082E0AtanSeries.lo) = q11EdgeS005G011082E0AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (18199030645422422564513325181712309026852006984775585968740403595813048249955345665581940749547051980435455912179627891153950025611245192911133478685655706682442677 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (18199030645422422564513325181712309026852006984775585968740403595813048249955345665581940749547051980435455912179627891153950025611245192911133478685655706682442677 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G011082E0AtanSeries.hi) = q11EdgeS005G011082E0AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G011082E0AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_5792fd13e86338ef : q11EdgeS005G011082E0AtanPositive.lo = N3.frac (18199030645398029027588535760941861944944487823169535011938674490056740214332823963788154564013967059774085515579500260254138612027825021604403080555339250686573643) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G011082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_35a2c1b2a30ca1c2 : q11EdgeS005G011082E0AtanPositive.hi = N3.frac (18199030645422422564513325181712309026852006984775585968740403595813048249955345665581940749547051980435455912179627891153950025611245192911133478685655706682442677) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G011082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082E0AtanPositive_exact : atanP q11EdgeS005G011082E0AtanMagnitude = q11EdgeS005G011082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G011082E0AtanMagnitude q11EdgeS005G011082E0AtanReduced q11EdgeS005G011082E0AtanShifted q11EdgeS005G011082E0AtanPositive
    q11EdgeS005G011082E0AtanReduced_exact q11EdgeS005G011082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G011082E0AtanMagnitude = N3.frac (685703863691710129849) (850490831612500000000) := by simp only [q11EdgeS005G011082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (850490831612500000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (685703863691710129849 : Int) * 1 ≤ (1 : Int) * 850490831612500000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G011082E0AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G011082E0AtanShifted.lo = N3.frac (18199030645398029027588535760941861944944487823169535011938674490056740214332823963788154564013967059774085515579500260254138612027825021604403080555339250686573643) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_8ac11f317adb6f34
  have hBridge10 : q11EdgeS005G011082E0AtanShifted.hi = N3.frac (18199030645422422564513325181712309026852006984775585968740403595813048249955345665581940749547051980435455912179627891153950025611245192911133478685655706682442677) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_0c9b0e098edfa0f3
  have hBridge11 : q11EdgeS005G011082E0AtanPositive.lo = N3.frac (18199030645398029027588535760941861944944487823169535011938674490056740214332823963788154564013967059774085515579500260254138612027825021604403080555339250686573643) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5792fd13e86338ef
  have hBridge12 : q11EdgeS005G011082E0AtanPositive.hi = N3.frac (18199030645422422564513325181712309026852006984775585968740403595813048249955345665581940749547051980435455912179627891153950025611245192911133478685655706682442677) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_35a2c1b2a30ca1c2
  have hInt13 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (18199030645398029027588535760941861944944487823169535011938674490056740214332823963788154564013967059774085515579500260254138612027825021604403080555339250686573643 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (18199030645398029027588535760941861944944487823169535011938674490056740214332823963788154564013967059774085515579500260254138612027825021604403080555339250686573643 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G011082E0AtanShifted.lo = q11EdgeS005G011082E0AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (18199030645422422564513325181712309026852006984775585968740403595813048249955345665581940749547051980435455912179627891153950025611245192911133478685655706682442677 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (18199030645422422564513325181712309026852006984775585968740403595813048249955345665581940749547051980435455912179627891153950025611245192911133478685655706682442677 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G011082E0AtanShifted.hi = q11EdgeS005G011082E0AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G011082E0AtanValue_exact : atanI q11EdgeS005G011082E0AtanArgument = q11EdgeS005G011082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G011082E0AtanArgument q11EdgeS005G011082E0AtanMagnitude q11EdgeS005G011082E0AtanPositive q11EdgeS005G011082E0AtanValue
    q11EdgeS005G011082E0AtanMagnitude_exact q11EdgeS005G011082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G011082E0AtanArgument = N3.frac (685703863691710129849) (850490831612500000000) := by simp only [q11EdgeS005G011082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (850490831612500000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 850490831612500000000 ≤ (685703863691710129849 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G011082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G011082E0AtanPositive.lo = N3.frac (18199030645398029027588535760941861944944487823169535011938674490056740214332823963788154564013967059774085515579500260254138612027825021604403080555339250686573643) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5792fd13e86338ef
  have hBridge10 : q11EdgeS005G011082E0AtanPositive.hi = N3.frac (18199030645422422564513325181712309026852006984775585968740403595813048249955345665581940749547051980435455912179627891153950025611245192911133478685655706682442677) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_35a2c1b2a30ca1c2
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (746059544070 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) ≤ (18199030645398029027588535760941861944944487823169535011938674490056740214332823963788154564013967059774085515579500260254138612027825021604403080555339250686573643 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 26388223341979072575937821039779099769237573101949656437839791903215661236131974774297279082132173745307678790336956164033769084432647157339033570298711803028307968 rfl
  have hInt13 : (18199030645398029027588535760941861944944487823169535011938674490056740214332823963788154564013967059774085515579500260254138612027825021604403080555339250686573643 : Int) * 1099511627776 < ((746059544070 : Int)+1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 432753573186613089685662087058282784329474653548013829351279654082020567597338572244924518273518515605102755752933615691392289559040772123750429701288196971692031 rfl
  have hBridge14 : (rdn q11EdgeS005G011082E0AtanPositive.lo) = N3.frac (746059544070) 1099511627776 := root129_rdn_cert (746059544070 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((746059544072 : Int)-1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) < (18199030645422422564513325181712309026852006984775585968740403595813048249955345665581940749547051980435455912179627891153950025611245192911133478685655706682442677 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 26388223918202564227652792976347309687050415310723414132163820173305809257574169365339218900949660733059924864253229304838477429256868260521043076316148508080996351 rfl
  have hInt17 : (18199030645422422564513325181712309026852006984775585968740403595813048249955345665581940749547051980435455912179627891153950025611245192911133478685655706682442677 : Int) * 1099511627776 ≤ (746059544072 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 432752996963121437970690150490072866516632444774256135027251383991872546155143981202984699456031527852856681836660474886683944734819668941740923683851491919003648 rfl
  have hBridge18 : (rup q11EdgeS005G011082E0AtanPositive.hi) = N3.frac (746059544072) 1099511627776 := root129_rup_cert (746059544072 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G011082E0AtanValue.lo = N3.frac (373029772035) (549755813888) := by simp only [q11EdgeS005G011082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G011082E0AtanValue.hi = N3.frac (93257443009) (137438953472) := by simp only [q11EdgeS005G011082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (746059544070 : Int) * 549755813888 = (373029772035 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G011082E0AtanPositive.lo) = q11EdgeS005G011082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (746059544072 : Int) * 137438953472 = (93257443009 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G011082E0AtanPositive.hi) = q11EdgeS005G011082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G011082E0 : EV := ⟨⟨((26573352419 : Rat) / 137438953472), ((53146704839 : Rat) / 274877906944)⟩, ⟨((203942804685 : Rat) / 549755813888), ((815771218741 : Rat) / 2199023255552)⟩, ⟨((373029772035 : Rat) / 549755813888), ((93257443009 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS005G011082E0AtU_exact : edge q11EdgeS005G011082E0U q11EdgeS005G011082Y = q11EdgeS005G011082E0 := by
  refine q11Edge082_exact q11EdgeS005G011082E0U q11EdgeS005G011082Y q11EdgeS005G011082E0LogArgument q11EdgeS005G011082E0AtanArgument q11EdgeS005G011082E0LogValue q11EdgeS005G011082E0AtanValue q11EdgeS005G011082E0
    q11EdgeS005G011082E0LogArgument_exact q11EdgeS005G011082E0AtanArgument_exact q11EdgeS005G011082E0LogValue_exact q11EdgeS005G011082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G011082E0U = N3.frac (685703863691710129849) (753885727751597005000) := by simp only [q11EdgeS005G011082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G011082Y = N3.frac (170098166322500000) (150777145550319401) := by simp only [q11EdgeS005G011082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (753885727751597005000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 753885727751597005000 ≤ (685703863691710129849 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G011082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (150777145550319401 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 150777145550319401 ≤ (170098166322500000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G011082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G011082E0LogValue.lo = N3.frac (203942804685) (274877906944) := by simp only [q11EdgeS005G011082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G011082E0LogValue.hi = N3.frac (815771218741) (1099511627776) := by simp only [q11EdgeS005G011082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (203942804685 : Int) * (549755813888 : Int) = (203942804685 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082E0LogValue.lo) = N3.frac (203942804685) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (815771218741 : Int) * (2199023255552 : Int) = (815771218741 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082E0LogValue.hi) = N3.frac (815771218741) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G011082E0AtanValue.lo = N3.frac (373029772035) (549755813888) := by simp only [q11EdgeS005G011082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G011082E0AtanValue.hi = N3.frac (93257443009) (137438953472) := by simp only [q11EdgeS005G011082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((203942804685 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-345813009203 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082E0LogValue.lo) - (1 : Rat)) = N3.frac (-345813009203) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (414453061838626399775558205440000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (685703863691710129849 : Int) * (-345813009203 : Int) * (414453061838626399775558205440000 : Int) = (-237125316525354012688280562000347 : Int) * 753885727751597005000 * 549755813888 := by decide +kernel
  have hBridge47 : (q11EdgeS005G011082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082E0LogValue.lo) - (1 : Rat))) = N3.frac (-237125316525354012688280562000347) (414453061838626399775558205440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (150777145550319401 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (2590331636491414998597238784 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (170098166322500000 : Int) * (373029772035 : Int) * (2590331636491414998597238784 : Int) = (1982865006464177790352734375 : Int) * 150777145550319401 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G011082Y * q11EdgeS005G011082E0AtanValue.lo) = N3.frac (1982865006464177790352734375) (2590331636491414998597238784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (414453061838626399775558205440000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2590331636491414998597238784 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (414453061838626399775558205440000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-237125316525354012688280562000347 : Int) * 2590331636491414998597238784 + (1982865006464177790352734375 : Int) * 414453061838626399775558205440000) * (414453061838626399775558205440000 : Int) = (80133084508914433768156937999653 : Int) * 414453061838626399775558205440000 * 2590331636491414998597238784 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G011082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G011082Y * q11EdgeS005G011082E0AtanValue.lo)) = N3.frac (80133084508914433768156937999653) (414453061838626399775558205440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((815771218741 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1383252036811 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082E0LogValue.hi) - (1 : Rat)) = N3.frac (-1383252036811) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (1657812247354505599102232821760000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (685703863691710129849 : Int) * (-1383252036811 : Int) * (1657812247354505599102232821760000 : Int) = (-948501266100730346889430537871539 : Int) * 753885727751597005000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G011082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082E0LogValue.hi) - (1 : Rat))) = N3.frac (-948501266100730346889430537871539) (1657812247354505599102232821760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (150777145550319401 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (647582909122853749649309696 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (170098166322500000 : Int) * (93257443009 : Int) * (647582909122853749649309696 : Int) = (495716251617373339512578125 : Int) * 150777145550319401 * 137438953472 := by decide +kernel
  have hBridge72 : (q11EdgeS005G011082Y * q11EdgeS005G011082E0AtanValue.hi) = N3.frac (495716251617373339512578125) (647582909122853749649309696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1657812247354505599102232821760000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (647582909122853749649309696 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1657812247354505599102232821760000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-948501266100730346889430537871539 : Int) * 647582909122853749649309696 + (495716251617373339512578125 : Int) * 1657812247354505599102232821760000) * (1657812247354505599102232821760000 : Int) = (320532338039745402262769462128461 : Int) * 1657812247354505599102232821760000 * 647582909122853749649309696 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G011082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G011082Y * q11EdgeS005G011082E0AtanValue.hi)) = N3.frac (320532338039745402262769462128461) (1657812247354505599102232821760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (414453061838626399775558205440000 : Nat) := by decide +kernel
  have hInt79 : (212586819352 : Int) * 414453061838626399775558205440000 ≤ (80133084508914433768156937999653 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (80133084508914433768156937999653 : Int) * 1099511627776 < ((212586819352 : Int)+1) * 414453061838626399775558205440000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G011082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G011082Y * q11EdgeS005G011082E0AtanValue.lo))) = N3.frac (212586819352) 1099511627776 := root129_rdn_cert (212586819352 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1657812247354505599102232821760000 : Nat) := by decide +kernel
  have hInt83 : ((212586819356 : Int)-1) * 1657812247354505599102232821760000 < (320532338039745402262769462128461 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (320532338039745402262769462128461 : Int) * 1099511627776 ≤ (212586819356 : Int) * 1657812247354505599102232821760000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G011082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G011082Y * q11EdgeS005G011082E0AtanValue.hi))) = N3.frac (212586819356) 1099511627776 := root129_rup_cert (212586819356 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G011082E0.g.lo = N3.frac (26573352419) (137438953472) := by simp only [q11EdgeS005G011082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (212586819352 : Int) * 137438953472 = (26573352419 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G011082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G011082Y * q11EdgeS005G011082E0AtanValue.lo))) = q11EdgeS005G011082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G011082E0.g.hi = N3.frac (53146704839) (274877906944) := by simp only [q11EdgeS005G011082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (212586819356 : Int) * 274877906944 = (53146704839 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G011082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G011082Y * q11EdgeS005G011082E0AtanValue.hi))) = q11EdgeS005G011082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G011082E0.l.lo = N3.frac (203942804685) (549755813888) := by simp only [q11EdgeS005G011082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (203942804685 : Int) * 549755813888 = (203942804685 : Int) * 549755813888 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082E0LogValue.lo) = q11EdgeS005G011082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G011082E0.l.hi = N3.frac (815771218741) (2199023255552) := by simp only [q11EdgeS005G011082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (815771218741 : Int) * 2199023255552 = (815771218741 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082E0LogValue.hi) = q11EdgeS005G011082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G011082E0.a.lo = N3.frac (373029772035) (549755813888) := by simp only [q11EdgeS005G011082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (373029772035 : Int) * 549755813888 = (373029772035 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G011082E0AtanValue.lo = q11EdgeS005G011082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G011082E0.a.hi = N3.frac (93257443009) (137438953472) := by simp only [q11EdgeS005G011082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (93257443009 : Int) * 137438953472 = (93257443009 : Int) * 137438953472 := by decide +kernel
  have hBridge115 : q11EdgeS005G011082E0AtanValue.hi = q11EdgeS005G011082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G011082E0_exact : edge (q11EdgeS005G011082X) q11EdgeS005G011082Y = q11EdgeS005G011082E0 := by
  rw [q11EdgeS005G011082E0U_exact]
  exact q11EdgeS005G011082E0AtU_exact

end Li2Lean.P0.Q11Data
end
