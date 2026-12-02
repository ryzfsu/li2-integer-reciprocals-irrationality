/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G004.Coordinates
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

def q11EdgeS005G004082E2U : Rat := ((-348730082429310364591 : Rat) / 533749224457869205000)
def q11EdgeS005G004082E2LogArgument : Rat := ((484191751009751069585252292069257346597281 : Rat) / 284888234609376841934138048887332025000000)
def q11EdgeS005G004082E2AtanArgument : Rat := ((-348730082429310364591 : Rat) / 602145398237500000000)
theorem q11EdgeS005G004082E2U_exact : q11EdgeS005G004082X - 2 = q11EdgeS005G004082E2U := by
  have hBridge1 : q11EdgeS005G004082X = N3.frac (718768366486428045409) (533749224457869205000) := by simp only [q11EdgeS005G004082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((718768366486428045409 : Int) * 1 - (2 : Int) * 533749224457869205000) * (533749224457869205000 : Int) = (-348730082429310364591 : Int) * 533749224457869205000 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G004082X - (2 : Rat)) = N3.frac (-348730082429310364591) (533749224457869205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G004082E2U = N3.frac (-348730082429310364591) (533749224457869205000) := by simp only [q11EdgeS005G004082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-348730082429310364591 : Int) * 533749224457869205000 = (-348730082429310364591 : Int) * 533749224457869205000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G004082X - (2 : Rat)) = q11EdgeS005G004082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G004082E2LogArgument_exact : q11EdgeS005G004082E2U ^ 2 + q11EdgeS005G004082Y ^ 2 = q11EdgeS005G004082E2LogArgument := by
  have hBridge1 : q11EdgeS005G004082E2U = N3.frac (-348730082429310364591) (533749224457869205000) := by simp only [q11EdgeS005G004082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (284888234609376841934138048887332025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-348730082429310364591 : Int) * (-348730082429310364591 : Int) * (284888234609376841934138048887332025000000 : Int) = (121612670391153601478846042069257346597281 : Int) * 533749224457869205000 * 533749224457869205000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082E2U * q11EdgeS005G004082E2U) = N3.frac (121612670391153601478846042069257346597281) (284888234609376841934138048887332025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082E2U ^ 2) = (q11EdgeS005G004082E2U * q11EdgeS005G004082E2U) := pow_two q11EdgeS005G004082E2U
  have hBridge8 : (q11EdgeS005G004082E2U ^ 2) = N3.frac (121612670391153601478846042069257346597281) (284888234609376841934138048887332025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082Y = N3.frac (120429079647500000) (106749844891573841) := by simp only [q11EdgeS005G004082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (11395529384375073677365521955493281 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (120429079647500000 : Int) * (120429079647500000 : Int) * (11395529384375073677365521955493281 : Int) = (14503163224743898724256250000000000 : Int) * 106749844891573841 * 106749844891573841 := by decide +kernel
  have hBridge14 : (q11EdgeS005G004082Y * q11EdgeS005G004082Y) = N3.frac (14503163224743898724256250000000000) (11395529384375073677365521955493281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G004082Y ^ 2) = (q11EdgeS005G004082Y * q11EdgeS005G004082Y) := pow_two q11EdgeS005G004082Y
  have hBridge16 : (q11EdgeS005G004082Y ^ 2) = N3.frac (14503163224743898724256250000000000) (11395529384375073677365521955493281) := hBridge15.trans hBridge14
  have hInt17 : (284888234609376841934138048887332025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (11395529384375073677365521955493281 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (284888234609376841934138048887332025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((121612670391153601478846042069257346597281 : Int) * 11395529384375073677365521955493281 + (14503163224743898724256250000000000 : Int) * 284888234609376841934138048887332025000000) * (284888234609376841934138048887332025000000 : Int) = (484191751009751069585252292069257346597281 : Int) * 284888234609376841934138048887332025000000 * 11395529384375073677365521955493281 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G004082E2U ^ 2) + (q11EdgeS005G004082Y ^ 2)) = N3.frac (484191751009751069585252292069257346597281) (284888234609376841934138048887332025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G004082E2LogArgument = N3.frac (484191751009751069585252292069257346597281) (284888234609376841934138048887332025000000) := by simp only [q11EdgeS005G004082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (284888234609376841934138048887332025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (284888234609376841934138048887332025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (484191751009751069585252292069257346597281 : Int) * 284888234609376841934138048887332025000000 = (484191751009751069585252292069257346597281 : Int) * 284888234609376841934138048887332025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G004082E2U ^ 2) + (q11EdgeS005G004082Y ^ 2)) = q11EdgeS005G004082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G004082E2AtanArgument_exact : q11EdgeS005G004082E2U / q11EdgeS005G004082Y = q11EdgeS005G004082E2AtanArgument := by
  have hBridge1 : q11EdgeS005G004082E2U = N3.frac (-348730082429310364591) (533749224457869205000) := by simp only [q11EdgeS005G004082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082Y = N3.frac (120429079647500000) (106749844891573841) := by simp only [q11EdgeS005G004082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (120429079647500000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-348730082429310364591 : Int) * 106749844891573841 * (602145398237500000000 : Int) = (-348730082429310364591 : Int) * 533749224457869205000 * (120429079647500000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082E2U / q11EdgeS005G004082Y) = N3.frac (-348730082429310364591) (602145398237500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G004082E2AtanArgument = N3.frac (-348730082429310364591) (602145398237500000000) := by simp only [q11EdgeS005G004082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-348730082429310364591 : Int) * 602145398237500000000 = (-348730082429310364591 : Int) * 602145398237500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G004082E2U / q11EdgeS005G004082Y) = q11EdgeS005G004082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G004082E2LogK : Int := 1
def q11EdgeS005G004082E2LogDown : Rat := ((934356697879 : Rat) / 1099511627776)
def q11EdgeS005G004082E2LogUp : Rat := ((116794587235 : Rat) / 137438953472)
def q11EdgeS005G004082E2LogY : Rat := ((-165154929897 : Rat) / 2033868325655)
theorem q11EdgeS005G004082E2LogK_exact : logRed q11EdgeS005G004082E2LogArgument = q11EdgeS005G004082E2LogK := by
  have hBridge1 : q11EdgeS005G004082E2LogArgument = N3.frac (484191751009751069585252292069257346597281) (284888234609376841934138048887332025000000) := by simp only [q11EdgeS005G004082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (284888234609376841934138048887332025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-12583928011200300208956310141151994790879 : Int) * 484191751009751069585252292069257346597281 + (21387454440434027484867262023892009324473 : Int) * 284888234609376841934138048887332025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G004082E2LogArgument.num = (484191751009751069585252292069257346597281 : Int) ∧ q11EdgeS005G004082E2LogArgument.den = (284888234609376841934138048887332025000000 : Nat) := N3.canonical hInt2 (-12583928011200300208956310141151994790879) (21387454440434027484867262023892009324473) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 484191751009751069585252292069257346597281 := by decide +kernel
  have hInt6 : (484191751009751069585252292069257346597281 : Nat) < 2 ^ (138 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 484191751009751069585252292069257346597281 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 137 ≤ 284888234609376841934138048887332025000000 := by decide +kernel
  have hInt9 : (284888234609376841934138048887332025000000 : Nat) < 2 ^ (137 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 284888234609376841934138048887332025000000 = 137 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (284888234609376841934138048887332025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (569776469218753683868276097774664050000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (484191751009751069585252292069257346597281 : Int) * 1 * (569776469218753683868276097774664050000000 : Int) = (484191751009751069585252292069257346597281 : Int) * 284888234609376841934138048887332025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G004082E2LogArgument / pow2z (1 : Int)) = N3.frac (484191751009751069585252292069257346597281) (569776469218753683868276097774664050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (569776469218753683868276097774664050000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (484191751009751069585252292069257346597281 : Int) * 3 ≤ (4 : Int) * 569776469218753683868276097774664050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G004082E2LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (569776469218753683868276097774664050000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 569776469218753683868276097774664050000000 ≤ (484191751009751069585252292069257346597281 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G004082E2LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (138 : Int) - 137 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G004082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G004082E2LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 484191751009751069585252292069257346597281 : Int) - (Nat.log2 284888234609376841934138048887332025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G004082E2LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G004082E2LogDown_exact : rdn (q11EdgeS005G004082E2LogArgument / pow2z q11EdgeS005G004082E2LogK) = q11EdgeS005G004082E2LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G004082E2LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G004082E2LogK]
  have hBridge8 : pow2z q11EdgeS005G004082E2LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082E2LogArgument = N3.frac (484191751009751069585252292069257346597281) (284888234609376841934138048887332025000000) := by simp only [q11EdgeS005G004082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (284888234609376841934138048887332025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (569776469218753683868276097774664050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (484191751009751069585252292069257346597281 : Int) * 1 * (569776469218753683868276097774664050000000 : Int) = (484191751009751069585252292069257346597281 : Int) * 284888234609376841934138048887332025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082E2LogArgument / pow2z q11EdgeS005G004082E2LogK) = N3.frac (484191751009751069585252292069257346597281) (569776469218753683868276097774664050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (569776469218753683868276097774664050000000 : Nat) := by decide +kernel
  have hInt17 : (934356697879 : Int) * 569776469218753683868276097774664050000000 ≤ (484191751009751069585252292069257346597281 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (484191751009751069585252292069257346597281 : Int) * 1099511627776 < ((934356697879 : Int)+1) * 569776469218753683868276097774664050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G004082E2LogArgument / pow2z q11EdgeS005G004082E2LogK)) = N3.frac (934356697879) 1099511627776 := root129_rdn_cert (934356697879 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G004082E2LogDown = N3.frac (934356697879) (1099511627776) := by simp only [q11EdgeS005G004082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (934356697879 : Int) * 1099511627776 = (934356697879 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G004082E2LogArgument / pow2z q11EdgeS005G004082E2LogK)) = q11EdgeS005G004082E2LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G004082E2LogUp_exact : rup (q11EdgeS005G004082E2LogArgument / pow2z q11EdgeS005G004082E2LogK) = q11EdgeS005G004082E2LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G004082E2LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G004082E2LogK]
  have hBridge8 : pow2z q11EdgeS005G004082E2LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082E2LogArgument = N3.frac (484191751009751069585252292069257346597281) (284888234609376841934138048887332025000000) := by simp only [q11EdgeS005G004082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (284888234609376841934138048887332025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (569776469218753683868276097774664050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (484191751009751069585252292069257346597281 : Int) * 1 * (569776469218753683868276097774664050000000 : Int) = (484191751009751069585252292069257346597281 : Int) * 284888234609376841934138048887332025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082E2LogArgument / pow2z q11EdgeS005G004082E2LogK) = N3.frac (484191751009751069585252292069257346597281) (569776469218753683868276097774664050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (569776469218753683868276097774664050000000 : Nat) := by decide +kernel
  have hInt17 : ((934356697880 : Int)-1) * 569776469218753683868276097774664050000000 < (484191751009751069585252292069257346597281 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (484191751009751069585252292069257346597281 : Int) * 1099511627776 ≤ (934356697880 : Int) * 569776469218753683868276097774664050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G004082E2LogArgument / pow2z q11EdgeS005G004082E2LogK)) = N3.frac (934356697880) 1099511627776 := root129_rup_cert (934356697880 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G004082E2LogUp = N3.frac (116794587235) (137438953472) := by simp only [q11EdgeS005G004082E2LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (934356697880 : Int) * 137438953472 = (116794587235 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G004082E2LogArgument / pow2z q11EdgeS005G004082E2LogK)) = q11EdgeS005G004082E2LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G004082E2LogY_exact : logCoordinate q11EdgeS005G004082E2LogDown = q11EdgeS005G004082E2LogY := by
  have hBridge1 : q11EdgeS005G004082E2LogDown = N3.frac (934356697879) (1099511627776) := by simp only [q11EdgeS005G004082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((934356697879 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-165154929897 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G004082E2LogDown - (1 : Rat)) = N3.frac (-165154929897) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((934356697879 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2033868325655 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G004082E2LogDown + (1 : Rat)) = N3.frac (2033868325655) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2033868325655 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2033868325655 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-165154929897 : Int) * 1099511627776 * (2033868325655 : Int) = (-165154929897 : Int) * 1099511627776 * (2033868325655 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G004082E2LogDown - (1 : Rat)) / (q11EdgeS005G004082E2LogDown + (1 : Rat))) = N3.frac (-165154929897) (2033868325655) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G004082E2LogDown = ((q11EdgeS005G004082E2LogDown - (1 : Rat)) / (q11EdgeS005G004082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G004082E2LogDown = N3.frac (-165154929897) (2033868325655) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G004082E2LogY = N3.frac (-165154929897) (2033868325655) := by simp only [q11EdgeS005G004082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2033868325655 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2033868325655 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-165154929897 : Int) * 2033868325655 = (-165154929897 : Int) * 2033868325655 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G004082E2LogDown = q11EdgeS005G004082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G004082E2LogH0 : Rat := ((93470883286117668800202271566139118155408880543361941457638237025511907415257501148870674670562650019254890981053291724664668 : Rat) / 93265077241082587855183998467697001153057809364955377542517942307616515257784013384982664538549529294689546837943248798828125)
def q11EdgeS005G004082E2LogH1 : Rat := ((22635823436529960537089409614710894516399978292876307711376539237443470182352671316779709807475956781 : Rat) / 67638605180213217608840076916843035288923521258941420752980385078723630740213662155635171313152734375)
def q11EdgeS005G004082E2LogH2 : Rat := ((1095238965616525108996186564497552304748519465667220228476179558286876322528 : Rat) / 5450391800874803895552447526313650259359269455639831553357599401403744328125)
def q11EdgeS005G004082E2LogH3 : Rat := ((189198449088208468301302336743726155603007051762967 : Rat) / 1317595360100666838496137955115255206220168196198125)
def q11EdgeS005G004082E2LogH4 : Rat := ((45748309384952951302844756 : Rat) / 409525416244164639986723475)
def q11EdgeS005G004082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G004082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G004082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G004082E2LogP1 : Rat := ((27276150869282984430609 : Rat) / 4136620366102673131179025)
def q11EdgeS005G004082E2LogP2 : Rat := ((743988406243886907206818371286409099936110881 : Rat) / 17111628053255413486962830585912405275586599950625)
def q11EdgeS005G004082E2LogP3 : Rat := ((20293140013705658025467604997511863734512823885274162104937674356529 : Rat) / 70784309102270180461720097744333120251419083839478331861787005213035640625)
def q11EdgeS005G004082E2LogP4 : Rat := ((553518748625318898733622248276690586261137364130598300811025619493802851858916019526596161 : Rat) / 292807814632957651986320679293692793458543382073339483779135866141660739135124078595823252437890625)
def q11EdgeS005G004082E2LogP5 : Rat := ((15097860896480921823006355556889168709983515092599166627329812316406664985688015742245782572457896449352470292049 : Rat) / 1211234769364708933184207772307753261728023498246173734318414835163850847503688485519255383617526354476487621271990244140625)
def q11EdgeS005G004082E2LogP6 : Rat := ((411811531615861674393720409269480373849358948683387398342973392441665399943175218590610522594266958991116010156114906752924074204927841 : Rat) / 5010418415085729121035505952162952390667745275166161721643195008821273417639593729714063533858660214613876194641854174834312180334340426504150390625)
theorem q11EdgeS005G004082E2LogH6_exact : hsum (q11EdgeS005G004082E2LogY ^ 2) 6 0 = q11EdgeS005G004082E2LogH6 := by
  have hBridge1 : q11EdgeS005G004082E2LogY = N3.frac (-165154929897) (2033868325655) := by simp only [q11EdgeS005G004082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2033868325655 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2033868325655 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4136620366102673131179025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-165154929897 : Int) * (-165154929897 : Int) * (4136620366102673131179025 : Int) = (27276150869282984430609 : Int) * 2033868325655 * 2033868325655 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082E2LogY * q11EdgeS005G004082E2LogY) = N3.frac (27276150869282984430609) (4136620366102673131179025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082E2LogY ^ 2) = (q11EdgeS005G004082E2LogY * q11EdgeS005G004082E2LogY) := pow_two q11EdgeS005G004082E2LogY
  have hBridge8 : (q11EdgeS005G004082E2LogY ^ 2) = N3.frac (27276150869282984430609) (4136620366102673131179025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082E2LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G004082E2LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G004082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G004082E2LogH5_exact : hsum (q11EdgeS005G004082E2LogY ^ 2) 5 1 = q11EdgeS005G004082E2LogH5 := by
  have hBridge1 : q11EdgeS005G004082E2LogY = N3.frac (-165154929897) (2033868325655) := by simp only [q11EdgeS005G004082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2033868325655 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2033868325655 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4136620366102673131179025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-165154929897 : Int) * (-165154929897 : Int) * (4136620366102673131179025 : Int) = (27276150869282984430609 : Int) * 2033868325655 * 2033868325655 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082E2LogY * q11EdgeS005G004082E2LogY) = N3.frac (27276150869282984430609) (4136620366102673131179025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082E2LogY ^ 2) = (q11EdgeS005G004082E2LogY * q11EdgeS005G004082E2LogY) := pow_two q11EdgeS005G004082E2LogY
  have hBridge8 : (q11EdgeS005G004082E2LogY ^ 2) = N3.frac (27276150869282984430609) (4136620366102673131179025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082E2LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G004082E2LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G004082E2LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G004082E2LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4136620366102673131179025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (27276150869282984430609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4136620366102673131179025 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G004082E2LogY ^ 2) * q11EdgeS005G004082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G004082E2LogY ^ 2) * q11EdgeS005G004082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G004082E2LogY ^ 2) * q11EdgeS005G004082E2LogH6)) = q11EdgeS005G004082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G004082E2LogY ^ 2) 5 0 q11EdgeS005G004082E2LogH6 q11EdgeS005G004082E2LogH5 q11EdgeS005G004082E2LogH6_exact hBridge32
theorem q11EdgeS005G004082E2LogH4_exact : hsum (q11EdgeS005G004082E2LogY ^ 2) 4 2 = q11EdgeS005G004082E2LogH4 := by
  have hBridge1 : q11EdgeS005G004082E2LogY = N3.frac (-165154929897) (2033868325655) := by simp only [q11EdgeS005G004082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2033868325655 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2033868325655 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4136620366102673131179025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-165154929897 : Int) * (-165154929897 : Int) * (4136620366102673131179025 : Int) = (27276150869282984430609 : Int) * 2033868325655 * 2033868325655 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082E2LogY * q11EdgeS005G004082E2LogY) = N3.frac (27276150869282984430609) (4136620366102673131179025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082E2LogY ^ 2) = (q11EdgeS005G004082E2LogY * q11EdgeS005G004082E2LogY) := pow_two q11EdgeS005G004082E2LogY
  have hBridge8 : (q11EdgeS005G004082E2LogY ^ 2) = N3.frac (27276150869282984430609) (4136620366102673131179025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082E2LogH4 = N3.frac (45748309384952951302844756) (409525416244164639986723475) := by simp only [q11EdgeS005G004082E2LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G004082E2LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G004082E2LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4136620366102673131179025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (45502824027129404442969275 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (27276150869282984430609 : Int) * (1 : Int) * (45502824027129404442969275 : Int) = (27276150869282984430609 : Int) * 4136620366102673131179025 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G004082E2LogY ^ 2) * q11EdgeS005G004082E2LogH5) = N3.frac (27276150869282984430609) (45502824027129404442969275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (45502824027129404442969275 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (409525416244164639986723475 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 45502824027129404442969275 + (27276150869282984430609 : Int) * 9) * (409525416244164639986723475 : Int) = (45748309384952951302844756 : Int) * 9 * 45502824027129404442969275 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G004082E2LogY ^ 2) * q11EdgeS005G004082E2LogH5)) = N3.frac (45748309384952951302844756) (409525416244164639986723475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (409525416244164639986723475 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (409525416244164639986723475 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (45748309384952951302844756 : Int) * 409525416244164639986723475 = (45748309384952951302844756 : Int) * 409525416244164639986723475 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G004082E2LogY ^ 2) * q11EdgeS005G004082E2LogH5)) = q11EdgeS005G004082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G004082E2LogY ^ 2) 4 1 q11EdgeS005G004082E2LogH5 q11EdgeS005G004082E2LogH4 q11EdgeS005G004082E2LogH5_exact hBridge32
theorem q11EdgeS005G004082E2LogH3_exact : hsum (q11EdgeS005G004082E2LogY ^ 2) 3 3 = q11EdgeS005G004082E2LogH3 := by
  have hBridge1 : q11EdgeS005G004082E2LogY = N3.frac (-165154929897) (2033868325655) := by simp only [q11EdgeS005G004082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2033868325655 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2033868325655 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4136620366102673131179025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-165154929897 : Int) * (-165154929897 : Int) * (4136620366102673131179025 : Int) = (27276150869282984430609 : Int) * 2033868325655 * 2033868325655 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082E2LogY * q11EdgeS005G004082E2LogY) = N3.frac (27276150869282984430609) (4136620366102673131179025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082E2LogY ^ 2) = (q11EdgeS005G004082E2LogY * q11EdgeS005G004082E2LogY) := pow_two q11EdgeS005G004082E2LogY
  have hBridge8 : (q11EdgeS005G004082E2LogY ^ 2) = N3.frac (27276150869282984430609) (4136620366102673131179025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082E2LogH3 = N3.frac (189198449088208468301302336743726155603007051762967) (1317595360100666838496137955115255206220168196198125) := by simp only [q11EdgeS005G004082E2LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G004082E2LogH4 = N3.frac (45748309384952951302844756) (409525416244164639986723475) := by simp only [q11EdgeS005G004082E2LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4136620366102673131179025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (409525416244164639986723475 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (188227908585809548356591136445036458031452599456875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (27276150869282984430609 : Int) * (45748309384952951302844756 : Int) * (188227908585809548356591136445036458031452599456875 : Int) = (138648643199845706387314328384242510222064615156 : Int) * 4136620366102673131179025 * 409525416244164639986723475 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G004082E2LogY ^ 2) * q11EdgeS005G004082E2LogH4) = N3.frac (138648643199845706387314328384242510222064615156) (188227908585809548356591136445036458031452599456875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (188227908585809548356591136445036458031452599456875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1317595360100666838496137955115255206220168196198125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 188227908585809548356591136445036458031452599456875 + (138648643199845706387314328384242510222064615156 : Int) * 7) * (1317595360100666838496137955115255206220168196198125 : Int) = (189198449088208468301302336743726155603007051762967 : Int) * 7 * 188227908585809548356591136445036458031452599456875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G004082E2LogY ^ 2) * q11EdgeS005G004082E2LogH4)) = N3.frac (189198449088208468301302336743726155603007051762967) (1317595360100666838496137955115255206220168196198125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1317595360100666838496137955115255206220168196198125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1317595360100666838496137955115255206220168196198125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (189198449088208468301302336743726155603007051762967 : Int) * 1317595360100666838496137955115255206220168196198125 = (189198449088208468301302336743726155603007051762967 : Int) * 1317595360100666838496137955115255206220168196198125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G004082E2LogY ^ 2) * q11EdgeS005G004082E2LogH4)) = q11EdgeS005G004082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G004082E2LogY ^ 2) 3 2 q11EdgeS005G004082E2LogH4 q11EdgeS005G004082E2LogH3 q11EdgeS005G004082E2LogH4_exact hBridge32
theorem q11EdgeS005G004082E2LogH2_exact : hsum (q11EdgeS005G004082E2LogY ^ 2) 2 4 = q11EdgeS005G004082E2LogH2 := by
  have hBridge1 : q11EdgeS005G004082E2LogY = N3.frac (-165154929897) (2033868325655) := by simp only [q11EdgeS005G004082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2033868325655 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2033868325655 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4136620366102673131179025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-165154929897 : Int) * (-165154929897 : Int) * (4136620366102673131179025 : Int) = (27276150869282984430609 : Int) * 2033868325655 * 2033868325655 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082E2LogY * q11EdgeS005G004082E2LogY) = N3.frac (27276150869282984430609) (4136620366102673131179025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082E2LogY ^ 2) = (q11EdgeS005G004082E2LogY * q11EdgeS005G004082E2LogY) := pow_two q11EdgeS005G004082E2LogY
  have hBridge8 : (q11EdgeS005G004082E2LogY ^ 2) = N3.frac (27276150869282984430609) (4136620366102673131179025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082E2LogH2 = N3.frac (1095238965616525108996186564497552304748519465667220228476179558286876322528) (5450391800874803895552447526313650259359269455639831553357599401403744328125) := by simp only [q11EdgeS005G004082E2LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G004082E2LogH3 = N3.frac (189198449088208468301302336743726155603007051762967) (1317595360100666838496137955115255206220168196198125) := by simp only [q11EdgeS005G004082E2LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4136620366102673131179025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1317595360100666838496137955115255206220168196198125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5450391800874803895552447526313650259359269455639831553357599401403744328125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (27276150869282984430609 : Int) * (189198449088208468301302336743726155603007051762967 : Int) * (5450391800874803895552447526313650259359269455639831553357599401403744328125 : Int) = (5160605441564329885697059234822252876665574539253917804659678006127456903 : Int) * 4136620366102673131179025 * 1317595360100666838496137955115255206220168196198125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G004082E2LogY ^ 2) * q11EdgeS005G004082E2LogH3) = N3.frac (5160605441564329885697059234822252876665574539253917804659678006127456903) (5450391800874803895552447526313650259359269455639831553357599401403744328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5450391800874803895552447526313650259359269455639831553357599401403744328125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (5450391800874803895552447526313650259359269455639831553357599401403744328125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 5450391800874803895552447526313650259359269455639831553357599401403744328125 + (5160605441564329885697059234822252876665574539253917804659678006127456903 : Int) * 5) * (5450391800874803895552447526313650259359269455639831553357599401403744328125 : Int) = (1095238965616525108996186564497552304748519465667220228476179558286876322528 : Int) * 5 * 5450391800874803895552447526313650259359269455639831553357599401403744328125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G004082E2LogY ^ 2) * q11EdgeS005G004082E2LogH3)) = N3.frac (1095238965616525108996186564497552304748519465667220228476179558286876322528) (5450391800874803895552447526313650259359269455639831553357599401403744328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5450391800874803895552447526313650259359269455639831553357599401403744328125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5450391800874803895552447526313650259359269455639831553357599401403744328125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1095238965616525108996186564497552304748519465667220228476179558286876322528 : Int) * 5450391800874803895552447526313650259359269455639831553357599401403744328125 = (1095238965616525108996186564497552304748519465667220228476179558286876322528 : Int) * 5450391800874803895552447526313650259359269455639831553357599401403744328125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G004082E2LogY ^ 2) * q11EdgeS005G004082E2LogH3)) = q11EdgeS005G004082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G004082E2LogY ^ 2) 2 3 q11EdgeS005G004082E2LogH3 q11EdgeS005G004082E2LogH2 q11EdgeS005G004082E2LogH3_exact hBridge32
theorem q11EdgeS005G004082E2LogH1_exact : hsum (q11EdgeS005G004082E2LogY ^ 2) 1 5 = q11EdgeS005G004082E2LogH1 := by
  have hBridge1 : q11EdgeS005G004082E2LogY = N3.frac (-165154929897) (2033868325655) := by simp only [q11EdgeS005G004082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2033868325655 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2033868325655 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4136620366102673131179025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-165154929897 : Int) * (-165154929897 : Int) * (4136620366102673131179025 : Int) = (27276150869282984430609 : Int) * 2033868325655 * 2033868325655 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082E2LogY * q11EdgeS005G004082E2LogY) = N3.frac (27276150869282984430609) (4136620366102673131179025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082E2LogY ^ 2) = (q11EdgeS005G004082E2LogY * q11EdgeS005G004082E2LogY) := pow_two q11EdgeS005G004082E2LogY
  have hBridge8 : (q11EdgeS005G004082E2LogY ^ 2) = N3.frac (27276150869282984430609) (4136620366102673131179025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082E2LogH1 = N3.frac (22635823436529960537089409614710894516399978292876307711376539237443470182352671316779709807475956781) (67638605180213217608840076916843035288923521258941420752980385078723630740213662155635171313152734375) := by simp only [q11EdgeS005G004082E2LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G004082E2LogH2 = N3.frac (1095238965616525108996186564497552304748519465667220228476179558286876322528) (5450391800874803895552447526313650259359269455639831553357599401403744328125) := by simp only [q11EdgeS005G004082E2LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4136620366102673131179025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (5450391800874803895552447526313650259359269455639831553357599401403744328125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (22546201726737739202946692305614345096307840419647140250993461692907876913404554051878390437717578125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (27276150869282984430609 : Int) * (1095238965616525108996186564497552304748519465667220228476179558286876322528 : Int) * (22546201726737739202946692305614345096307840419647140250993461692907876913404554051878390437717578125 : Int) = (29873903264073778047572436365516473364045957743055820127692514845197756316039088300439789919459552 : Int) * 4136620366102673131179025 * 5450391800874803895552447526313650259359269455639831553357599401403744328125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G004082E2LogY ^ 2) * q11EdgeS005G004082E2LogH2) = N3.frac (29873903264073778047572436365516473364045957743055820127692514845197756316039088300439789919459552) (22546201726737739202946692305614345096307840419647140250993461692907876913404554051878390437717578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (22546201726737739202946692305614345096307840419647140250993461692907876913404554051878390437717578125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (67638605180213217608840076916843035288923521258941420752980385078723630740213662155635171313152734375 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 22546201726737739202946692305614345096307840419647140250993461692907876913404554051878390437717578125 + (29873903264073778047572436365516473364045957743055820127692514845197756316039088300439789919459552 : Int) * 3) * (67638605180213217608840076916843035288923521258941420752980385078723630740213662155635171313152734375 : Int) = (22635823436529960537089409614710894516399978292876307711376539237443470182352671316779709807475956781 : Int) * 3 * 22546201726737739202946692305614345096307840419647140250993461692907876913404554051878390437717578125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G004082E2LogY ^ 2) * q11EdgeS005G004082E2LogH2)) = N3.frac (22635823436529960537089409614710894516399978292876307711376539237443470182352671316779709807475956781) (67638605180213217608840076916843035288923521258941420752980385078723630740213662155635171313152734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (67638605180213217608840076916843035288923521258941420752980385078723630740213662155635171313152734375 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (67638605180213217608840076916843035288923521258941420752980385078723630740213662155635171313152734375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (22635823436529960537089409614710894516399978292876307711376539237443470182352671316779709807475956781 : Int) * 67638605180213217608840076916843035288923521258941420752980385078723630740213662155635171313152734375 = (22635823436529960537089409614710894516399978292876307711376539237443470182352671316779709807475956781 : Int) * 67638605180213217608840076916843035288923521258941420752980385078723630740213662155635171313152734375 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G004082E2LogY ^ 2) * q11EdgeS005G004082E2LogH2)) = q11EdgeS005G004082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G004082E2LogY ^ 2) 1 4 q11EdgeS005G004082E2LogH2 q11EdgeS005G004082E2LogH1 q11EdgeS005G004082E2LogH2_exact hBridge32
theorem q11EdgeS005G004082E2LogH0_exact : hsum (q11EdgeS005G004082E2LogY ^ 2) 0 6 = q11EdgeS005G004082E2LogH0 := by
  have hBridge1 : q11EdgeS005G004082E2LogY = N3.frac (-165154929897) (2033868325655) := by simp only [q11EdgeS005G004082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2033868325655 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2033868325655 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4136620366102673131179025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-165154929897 : Int) * (-165154929897 : Int) * (4136620366102673131179025 : Int) = (27276150869282984430609 : Int) * 2033868325655 * 2033868325655 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082E2LogY * q11EdgeS005G004082E2LogY) = N3.frac (27276150869282984430609) (4136620366102673131179025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082E2LogY ^ 2) = (q11EdgeS005G004082E2LogY * q11EdgeS005G004082E2LogY) := pow_two q11EdgeS005G004082E2LogY
  have hBridge8 : (q11EdgeS005G004082E2LogY ^ 2) = N3.frac (27276150869282984430609) (4136620366102673131179025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082E2LogH0 = N3.frac (93470883286117668800202271566139118155408880543361941457638237025511907415257501148870674670562650019254890981053291724664668) (93265077241082587855183998467697001153057809364955377542517942307616515257784013384982664538549529294689546837943248798828125) := by simp only [q11EdgeS005G004082E2LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G004082E2LogH1 = N3.frac (22635823436529960537089409614710894516399978292876307711376539237443470182352671316779709807475956781) (67638605180213217608840076916843035288923521258941420752980385078723630740213662155635171313152734375) := by simp only [q11EdgeS005G004082E2LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4136620366102673131179025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (67638605180213217608840076916843035288923521258941420752980385078723630740213662155635171313152734375 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (93265077241082587855183998467697001153057809364955377542517942307616515257784013384982664538549529294689546837943248798828125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (27276150869282984430609 : Int) * (22635823436529960537089409614710894516399978292876307711376539237443470182352671316779709807475956781 : Int) * (93265077241082587855183998467697001153057809364955377542517942307616515257784013384982664538549529294689546837943248798828125 : Int) = (205806045035080945018273098442117002351071178406563915120294717895392157473487763888010132013120724565344143110042925836543 : Int) * 4136620366102673131179025 * 67638605180213217608840076916843035288923521258941420752980385078723630740213662155635171313152734375 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G004082E2LogY ^ 2) * q11EdgeS005G004082E2LogH1) = N3.frac (205806045035080945018273098442117002351071178406563915120294717895392157473487763888010132013120724565344143110042925836543) (93265077241082587855183998467697001153057809364955377542517942307616515257784013384982664538549529294689546837943248798828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (93265077241082587855183998467697001153057809364955377542517942307616515257784013384982664538549529294689546837943248798828125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (93265077241082587855183998467697001153057809364955377542517942307616515257784013384982664538549529294689546837943248798828125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 93265077241082587855183998467697001153057809364955377542517942307616515257784013384982664538549529294689546837943248798828125 + (205806045035080945018273098442117002351071178406563915120294717895392157473487763888010132013120724565344143110042925836543 : Int) * 1) * (93265077241082587855183998467697001153057809364955377542517942307616515257784013384982664538549529294689546837943248798828125 : Int) = (93470883286117668800202271566139118155408880543361941457638237025511907415257501148870674670562650019254890981053291724664668 : Int) * 1 * 93265077241082587855183998467697001153057809364955377542517942307616515257784013384982664538549529294689546837943248798828125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G004082E2LogY ^ 2) * q11EdgeS005G004082E2LogH1)) = N3.frac (93470883286117668800202271566139118155408880543361941457638237025511907415257501148870674670562650019254890981053291724664668) (93265077241082587855183998467697001153057809364955377542517942307616515257784013384982664538549529294689546837943248798828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (93265077241082587855183998467697001153057809364955377542517942307616515257784013384982664538549529294689546837943248798828125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (93265077241082587855183998467697001153057809364955377542517942307616515257784013384982664538549529294689546837943248798828125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (93470883286117668800202271566139118155408880543361941457638237025511907415257501148870674670562650019254890981053291724664668 : Int) * 93265077241082587855183998467697001153057809364955377542517942307616515257784013384982664538549529294689546837943248798828125 = (93470883286117668800202271566139118155408880543361941457638237025511907415257501148870674670562650019254890981053291724664668 : Int) * 93265077241082587855183998467697001153057809364955377542517942307616515257784013384982664538549529294689546837943248798828125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G004082E2LogY ^ 2) * q11EdgeS005G004082E2LogH1)) = q11EdgeS005G004082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G004082E2LogY ^ 2) 0 5 q11EdgeS005G004082E2LogH1 q11EdgeS005G004082E2LogH0 q11EdgeS005G004082E2LogH1_exact hBridge32
theorem q11EdgeS005G004082E2LogP0_exact : (q11EdgeS005G004082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G004082E2LogP0 := by
  have hBridge1 : q11EdgeS005G004082E2LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G004082E2LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G004082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G004082E2LogP1_exact : (q11EdgeS005G004082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G004082E2LogP1 := by
  have hBridge1 : q11EdgeS005G004082E2LogP1 = N3.frac (27276150869282984430609) (4136620366102673131179025) := by simp only [q11EdgeS005G004082E2LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082E2LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G004082E2LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082E2LogY = N3.frac (-165154929897) (2033868325655) := by simp only [q11EdgeS005G004082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2033868325655 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2033868325655 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4136620366102673131179025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-165154929897 : Int) * (-165154929897 : Int) * (4136620366102673131179025 : Int) = (27276150869282984430609 : Int) * 2033868325655 * 2033868325655 := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082E2LogY * q11EdgeS005G004082E2LogY) = N3.frac (27276150869282984430609) (4136620366102673131179025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082E2LogY ^ 2) = (q11EdgeS005G004082E2LogY * q11EdgeS005G004082E2LogY) := pow_two q11EdgeS005G004082E2LogY
  have hBridge10 : (q11EdgeS005G004082E2LogY ^ 2) = N3.frac (27276150869282984430609) (4136620366102673131179025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4136620366102673131179025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4136620366102673131179025 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (27276150869282984430609 : Int) * (4136620366102673131179025 : Int) = (27276150869282984430609 : Int) * 1 * 4136620366102673131179025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082E2LogP0 * (q11EdgeS005G004082E2LogY ^ 2)) = N3.frac (27276150869282984430609) (4136620366102673131179025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4136620366102673131179025 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4136620366102673131179025 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (27276150869282984430609 : Int) * 4136620366102673131179025 = (27276150869282984430609 : Int) * 4136620366102673131179025 := by decide +kernel
  have hBridge19 : (q11EdgeS005G004082E2LogP0 * (q11EdgeS005G004082E2LogY ^ 2)) = q11EdgeS005G004082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082E2LogY ^ 2) 0 q11EdgeS005G004082E2LogP0 q11EdgeS005G004082E2LogP1 q11EdgeS005G004082E2LogP0_exact hBridge19
theorem q11EdgeS005G004082E2LogP2_exact : (q11EdgeS005G004082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G004082E2LogP2 := by
  have hBridge1 : q11EdgeS005G004082E2LogP2 = N3.frac (743988406243886907206818371286409099936110881) (17111628053255413486962830585912405275586599950625) := by simp only [q11EdgeS005G004082E2LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082E2LogP1 = N3.frac (27276150869282984430609) (4136620366102673131179025) := by simp only [q11EdgeS005G004082E2LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082E2LogY = N3.frac (-165154929897) (2033868325655) := by simp only [q11EdgeS005G004082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2033868325655 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2033868325655 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4136620366102673131179025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-165154929897 : Int) * (-165154929897 : Int) * (4136620366102673131179025 : Int) = (27276150869282984430609 : Int) * 2033868325655 * 2033868325655 := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082E2LogY * q11EdgeS005G004082E2LogY) = N3.frac (27276150869282984430609) (4136620366102673131179025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082E2LogY ^ 2) = (q11EdgeS005G004082E2LogY * q11EdgeS005G004082E2LogY) := pow_two q11EdgeS005G004082E2LogY
  have hBridge10 : (q11EdgeS005G004082E2LogY ^ 2) = N3.frac (27276150869282984430609) (4136620366102673131179025) := hBridge9.trans hBridge8
  have hInt11 : (4136620366102673131179025 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4136620366102673131179025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (17111628053255413486962830585912405275586599950625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (27276150869282984430609 : Int) * (27276150869282984430609 : Int) * (17111628053255413486962830585912405275586599950625 : Int) = (743988406243886907206818371286409099936110881 : Int) * 4136620366102673131179025 * 4136620366102673131179025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082E2LogP1 * (q11EdgeS005G004082E2LogY ^ 2)) = N3.frac (743988406243886907206818371286409099936110881) (17111628053255413486962830585912405275586599950625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17111628053255413486962830585912405275586599950625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (17111628053255413486962830585912405275586599950625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (743988406243886907206818371286409099936110881 : Int) * 17111628053255413486962830585912405275586599950625 = (743988406243886907206818371286409099936110881 : Int) * 17111628053255413486962830585912405275586599950625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G004082E2LogP1 * (q11EdgeS005G004082E2LogY ^ 2)) = q11EdgeS005G004082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082E2LogY ^ 2) 1 q11EdgeS005G004082E2LogP1 q11EdgeS005G004082E2LogP2 q11EdgeS005G004082E2LogP1_exact hBridge19
theorem q11EdgeS005G004082E2LogP3_exact : (q11EdgeS005G004082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G004082E2LogP3 := by
  have hBridge1 : q11EdgeS005G004082E2LogP3 = N3.frac (20293140013705658025467604997511863734512823885274162104937674356529) (70784309102270180461720097744333120251419083839478331861787005213035640625) := by simp only [q11EdgeS005G004082E2LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082E2LogP2 = N3.frac (743988406243886907206818371286409099936110881) (17111628053255413486962830585912405275586599950625) := by simp only [q11EdgeS005G004082E2LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082E2LogY = N3.frac (-165154929897) (2033868325655) := by simp only [q11EdgeS005G004082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2033868325655 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2033868325655 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4136620366102673131179025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-165154929897 : Int) * (-165154929897 : Int) * (4136620366102673131179025 : Int) = (27276150869282984430609 : Int) * 2033868325655 * 2033868325655 := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082E2LogY * q11EdgeS005G004082E2LogY) = N3.frac (27276150869282984430609) (4136620366102673131179025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082E2LogY ^ 2) = (q11EdgeS005G004082E2LogY * q11EdgeS005G004082E2LogY) := pow_two q11EdgeS005G004082E2LogY
  have hBridge10 : (q11EdgeS005G004082E2LogY ^ 2) = N3.frac (27276150869282984430609) (4136620366102673131179025) := hBridge9.trans hBridge8
  have hInt11 : (17111628053255413486962830585912405275586599950625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4136620366102673131179025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (70784309102270180461720097744333120251419083839478331861787005213035640625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (743988406243886907206818371286409099936110881 : Int) * (27276150869282984430609 : Int) * (70784309102270180461720097744333120251419083839478331861787005213035640625 : Int) = (20293140013705658025467604997511863734512823885274162104937674356529 : Int) * 17111628053255413486962830585912405275586599950625 * 4136620366102673131179025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082E2LogP2 * (q11EdgeS005G004082E2LogY ^ 2)) = N3.frac (20293140013705658025467604997511863734512823885274162104937674356529) (70784309102270180461720097744333120251419083839478331861787005213035640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (70784309102270180461720097744333120251419083839478331861787005213035640625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (70784309102270180461720097744333120251419083839478331861787005213035640625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (20293140013705658025467604997511863734512823885274162104937674356529 : Int) * 70784309102270180461720097744333120251419083839478331861787005213035640625 = (20293140013705658025467604997511863734512823885274162104937674356529 : Int) * 70784309102270180461720097744333120251419083839478331861787005213035640625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G004082E2LogP2 * (q11EdgeS005G004082E2LogY ^ 2)) = q11EdgeS005G004082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082E2LogY ^ 2) 2 q11EdgeS005G004082E2LogP2 q11EdgeS005G004082E2LogP3 q11EdgeS005G004082E2LogP2_exact hBridge19
theorem q11EdgeS005G004082E2LogP4_exact : (q11EdgeS005G004082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G004082E2LogP4 := by
  have hBridge1 : q11EdgeS005G004082E2LogP4 = N3.frac (553518748625318898733622248276690586261137364130598300811025619493802851858916019526596161) (292807814632957651986320679293692793458543382073339483779135866141660739135124078595823252437890625) := by simp only [q11EdgeS005G004082E2LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082E2LogP3 = N3.frac (20293140013705658025467604997511863734512823885274162104937674356529) (70784309102270180461720097744333120251419083839478331861787005213035640625) := by simp only [q11EdgeS005G004082E2LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082E2LogY = N3.frac (-165154929897) (2033868325655) := by simp only [q11EdgeS005G004082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2033868325655 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2033868325655 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4136620366102673131179025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-165154929897 : Int) * (-165154929897 : Int) * (4136620366102673131179025 : Int) = (27276150869282984430609 : Int) * 2033868325655 * 2033868325655 := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082E2LogY * q11EdgeS005G004082E2LogY) = N3.frac (27276150869282984430609) (4136620366102673131179025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082E2LogY ^ 2) = (q11EdgeS005G004082E2LogY * q11EdgeS005G004082E2LogY) := pow_two q11EdgeS005G004082E2LogY
  have hBridge10 : (q11EdgeS005G004082E2LogY ^ 2) = N3.frac (27276150869282984430609) (4136620366102673131179025) := hBridge9.trans hBridge8
  have hInt11 : (70784309102270180461720097744333120251419083839478331861787005213035640625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4136620366102673131179025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (292807814632957651986320679293692793458543382073339483779135866141660739135124078595823252437890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (20293140013705658025467604997511863734512823885274162104937674356529 : Int) * (27276150869282984430609 : Int) * (292807814632957651986320679293692793458543382073339483779135866141660739135124078595823252437890625 : Int) = (553518748625318898733622248276690586261137364130598300811025619493802851858916019526596161 : Int) * 70784309102270180461720097744333120251419083839478331861787005213035640625 * 4136620366102673131179025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082E2LogP3 * (q11EdgeS005G004082E2LogY ^ 2)) = N3.frac (553518748625318898733622248276690586261137364130598300811025619493802851858916019526596161) (292807814632957651986320679293692793458543382073339483779135866141660739135124078595823252437890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (292807814632957651986320679293692793458543382073339483779135866141660739135124078595823252437890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (292807814632957651986320679293692793458543382073339483779135866141660739135124078595823252437890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (553518748625318898733622248276690586261137364130598300811025619493802851858916019526596161 : Int) * 292807814632957651986320679293692793458543382073339483779135866141660739135124078595823252437890625 = (553518748625318898733622248276690586261137364130598300811025619493802851858916019526596161 : Int) * 292807814632957651986320679293692793458543382073339483779135866141660739135124078595823252437890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G004082E2LogP3 * (q11EdgeS005G004082E2LogY ^ 2)) = q11EdgeS005G004082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082E2LogY ^ 2) 3 q11EdgeS005G004082E2LogP3 q11EdgeS005G004082E2LogP4 q11EdgeS005G004082E2LogP3_exact hBridge19
theorem q11EdgeS005G004082E2LogP5_exact : (q11EdgeS005G004082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G004082E2LogP5 := by
  have hBridge1 : q11EdgeS005G004082E2LogP5 = N3.frac (15097860896480921823006355556889168709983515092599166627329812316406664985688015742245782572457896449352470292049) (1211234769364708933184207772307753261728023498246173734318414835163850847503688485519255383617526354476487621271990244140625) := by simp only [q11EdgeS005G004082E2LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082E2LogP4 = N3.frac (553518748625318898733622248276690586261137364130598300811025619493802851858916019526596161) (292807814632957651986320679293692793458543382073339483779135866141660739135124078595823252437890625) := by simp only [q11EdgeS005G004082E2LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082E2LogY = N3.frac (-165154929897) (2033868325655) := by simp only [q11EdgeS005G004082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2033868325655 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2033868325655 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4136620366102673131179025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-165154929897 : Int) * (-165154929897 : Int) * (4136620366102673131179025 : Int) = (27276150869282984430609 : Int) * 2033868325655 * 2033868325655 := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082E2LogY * q11EdgeS005G004082E2LogY) = N3.frac (27276150869282984430609) (4136620366102673131179025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082E2LogY ^ 2) = (q11EdgeS005G004082E2LogY * q11EdgeS005G004082E2LogY) := pow_two q11EdgeS005G004082E2LogY
  have hBridge10 : (q11EdgeS005G004082E2LogY ^ 2) = N3.frac (27276150869282984430609) (4136620366102673131179025) := hBridge9.trans hBridge8
  have hInt11 : (292807814632957651986320679293692793458543382073339483779135866141660739135124078595823252437890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4136620366102673131179025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1211234769364708933184207772307753261728023498246173734318414835163850847503688485519255383617526354476487621271990244140625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (553518748625318898733622248276690586261137364130598300811025619493802851858916019526596161 : Int) * (27276150869282984430609 : Int) * (1211234769364708933184207772307753261728023498246173734318414835163850847503688485519255383617526354476487621271990244140625 : Int) = (15097860896480921823006355556889168709983515092599166627329812316406664985688015742245782572457896449352470292049 : Int) * 292807814632957651986320679293692793458543382073339483779135866141660739135124078595823252437890625 * 4136620366102673131179025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082E2LogP4 * (q11EdgeS005G004082E2LogY ^ 2)) = N3.frac (15097860896480921823006355556889168709983515092599166627329812316406664985688015742245782572457896449352470292049) (1211234769364708933184207772307753261728023498246173734318414835163850847503688485519255383617526354476487621271990244140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1211234769364708933184207772307753261728023498246173734318414835163850847503688485519255383617526354476487621271990244140625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1211234769364708933184207772307753261728023498246173734318414835163850847503688485519255383617526354476487621271990244140625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (15097860896480921823006355556889168709983515092599166627329812316406664985688015742245782572457896449352470292049 : Int) * 1211234769364708933184207772307753261728023498246173734318414835163850847503688485519255383617526354476487621271990244140625 = (15097860896480921823006355556889168709983515092599166627329812316406664985688015742245782572457896449352470292049 : Int) * 1211234769364708933184207772307753261728023498246173734318414835163850847503688485519255383617526354476487621271990244140625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G004082E2LogP4 * (q11EdgeS005G004082E2LogY ^ 2)) = q11EdgeS005G004082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082E2LogY ^ 2) 4 q11EdgeS005G004082E2LogP4 q11EdgeS005G004082E2LogP5 q11EdgeS005G004082E2LogP4_exact hBridge19
theorem q11EdgeS005G004082E2LogP6_exact : (q11EdgeS005G004082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G004082E2LogP6 := by
  have hBridge1 : q11EdgeS005G004082E2LogP6 = N3.frac (411811531615861674393720409269480373849358948683387398342973392441665399943175218590610522594266958991116010156114906752924074204927841) (5010418415085729121035505952162952390667745275166161721643195008821273417639593729714063533858660214613876194641854174834312180334340426504150390625) := by simp only [q11EdgeS005G004082E2LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082E2LogP5 = N3.frac (15097860896480921823006355556889168709983515092599166627329812316406664985688015742245782572457896449352470292049) (1211234769364708933184207772307753261728023498246173734318414835163850847503688485519255383617526354476487621271990244140625) := by simp only [q11EdgeS005G004082E2LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082E2LogY = N3.frac (-165154929897) (2033868325655) := by simp only [q11EdgeS005G004082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2033868325655 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2033868325655 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4136620366102673131179025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-165154929897 : Int) * (-165154929897 : Int) * (4136620366102673131179025 : Int) = (27276150869282984430609 : Int) * 2033868325655 * 2033868325655 := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082E2LogY * q11EdgeS005G004082E2LogY) = N3.frac (27276150869282984430609) (4136620366102673131179025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082E2LogY ^ 2) = (q11EdgeS005G004082E2LogY * q11EdgeS005G004082E2LogY) := pow_two q11EdgeS005G004082E2LogY
  have hBridge10 : (q11EdgeS005G004082E2LogY ^ 2) = N3.frac (27276150869282984430609) (4136620366102673131179025) := hBridge9.trans hBridge8
  have hInt11 : (1211234769364708933184207772307753261728023498246173734318414835163850847503688485519255383617526354476487621271990244140625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4136620366102673131179025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5010418415085729121035505952162952390667745275166161721643195008821273417639593729714063533858660214613876194641854174834312180334340426504150390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (15097860896480921823006355556889168709983515092599166627329812316406664985688015742245782572457896449352470292049 : Int) * (27276150869282984430609 : Int) * (5010418415085729121035505952162952390667745275166161721643195008821273417639593729714063533858660214613876194641854174834312180334340426504150390625 : Int) = (411811531615861674393720409269480373849358948683387398342973392441665399943175218590610522594266958991116010156114906752924074204927841 : Int) * 1211234769364708933184207772307753261728023498246173734318414835163850847503688485519255383617526354476487621271990244140625 * 4136620366102673131179025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082E2LogP5 * (q11EdgeS005G004082E2LogY ^ 2)) = N3.frac (411811531615861674393720409269480373849358948683387398342973392441665399943175218590610522594266958991116010156114906752924074204927841) (5010418415085729121035505952162952390667745275166161721643195008821273417639593729714063533858660214613876194641854174834312180334340426504150390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5010418415085729121035505952162952390667745275166161721643195008821273417639593729714063533858660214613876194641854174834312180334340426504150390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5010418415085729121035505952162952390667745275166161721643195008821273417639593729714063533858660214613876194641854174834312180334340426504150390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (411811531615861674393720409269480373849358948683387398342973392441665399943175218590610522594266958991116010156114906752924074204927841 : Int) * 5010418415085729121035505952162952390667745275166161721643195008821273417639593729714063533858660214613876194641854174834312180334340426504150390625 = (411811531615861674393720409269480373849358948683387398342973392441665399943175218590610522594266958991116010156114906752924074204927841 : Int) * 5010418415085729121035505952162952390667745275166161721643195008821273417639593729714063533858660214613876194641854174834312180334340426504150390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G004082E2LogP5 * (q11EdgeS005G004082E2LogY ^ 2)) = q11EdgeS005G004082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082E2LogY ^ 2) 5 q11EdgeS005G004082E2LogP5 q11EdgeS005G004082E2LogP6 q11EdgeS005G004082E2LogP5_exact hBridge19
def q11EdgeS005G004082E2LogPositive : QI := ⟨((291581722745 : Rat) / 549755813888), ((145790861373 : Rat) / 274877906944)⟩
theorem q11EdgeS005G004082E2LogPositive_exact : logPos q11EdgeS005G004082E2LogArgument q11EdgeS005G004082E2LogK = q11EdgeS005G004082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G004082E2LogArgument q11EdgeS005G004082E2LogK q11EdgeS005G004082E2LogDown q11EdgeS005G004082E2LogUp q11EdgeS005G004082E2LogY q11EdgeS005G004082E2LogH0 q11EdgeS005G004082E2LogP6 q11EdgeS005G004082E2LogPositive
    q11EdgeS005G004082E2LogDown_exact q11EdgeS005G004082E2LogUp_exact q11EdgeS005G004082E2LogY_exact q11EdgeS005G004082E2LogH0_exact q11EdgeS005G004082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G004082E2LogDown = N3.frac (934356697879) (1099511627776) := by simp only [q11EdgeS005G004082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G004082E2LogUp = N3.frac (116794587235) (137438953472) := by simp only [q11EdgeS005G004082E2LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G004082E2LogY = N3.frac (-165154929897) (2033868325655) := by simp only [q11EdgeS005G004082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G004082E2LogH0 = N3.frac (93470883286117668800202271566139118155408880543361941457638237025511907415257501148870674670562650019254890981053291724664668) (93265077241082587855183998467697001153057809364955377542517942307616515257784013384982664538549529294689546837943248798828125) := by simp only [q11EdgeS005G004082E2LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G004082E2LogP6 = N3.frac (411811531615861674393720409269480373849358948683387398342973392441665399943175218590610522594266958991116010156114906752924074204927841) (5010418415085729121035505952162952390667745275166161721643195008821273417639593729714063533858660214613876194641854174834312180334340426504150390625) := by simp only [q11EdgeS005G004082E2LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (934356697879 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G004082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2033868325655 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-165154929897 : Int) * 1 < (0 : Int) * 2033868325655 := by decide +kernel
  have hBridge16 : q11EdgeS005G004082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G004082E2LogY) = N3.frac (165154929897) (2033868325655) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-165154929897) (2033868325655))
  have hInt18 : (2033868325655 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (93265077241082587855183998467697001153057809364955377542517942307616515257784013384982664538549529294689546837943248798828125 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (189688886490404889740597516575442985339034291116523972556189355893987888841174932008940800846220274348878601710318335058383648519873046875 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-165154929897 : Int) * (93470883286117668800202271566139118155408880543361941457638237025511907415257501148870674670562650019254890981053291724664668 : Int) * (189688886490404889740597516575442985339034291116523972556189355893987888841174932008940800846220274348878601710318335058383648519873046875 : Int) = (-15437177176529432583990470259925862457905953617510188710134061031135088869705607070445133235935868033476587220150233950008083469372779196 : Int) * 2033868325655 * 93265077241082587855183998467697001153057809364955377542517942307616515257784013384982664538549529294689546837943248798828125 := by decide +kernel
  have hBridge22 : (q11EdgeS005G004082E2LogY * q11EdgeS005G004082E2LogH0) = N3.frac (-15437177176529432583990470259925862457905953617510188710134061031135088869705607070445133235935868033476587220150233950008083469372779196) (189688886490404889740597516575442985339034291116523972556189355893987888841174932008940800846220274348878601710318335058383648519873046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (189688886490404889740597516575442985339034291116523972556189355893987888841174932008940800846220274348878601710318335058383648519873046875 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (189688886490404889740597516575442985339034291116523972556189355893987888841174932008940800846220274348878601710318335058383648519873046875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-15437177176529432583990470259925862457905953617510188710134061031135088869705607070445133235935868033476587220150233950008083469372779196 : Int) * (189688886490404889740597516575442985339034291116523972556189355893987888841174932008940800846220274348878601710318335058383648519873046875 : Int) = (-30874354353058865167980940519851724915811907235020377420268122062270177739411214140890266471871736066953174440300467900016166938745558392 : Int) * 1 * 189688886490404889740597516575442985339034291116523972556189355893987888841174932008940800846220274348878601710318335058383648519873046875 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G004082E2LogY * q11EdgeS005G004082E2LogH0)) = N3.frac (-30874354353058865167980940519851724915811907235020377420268122062270177739411214140890266471871736066953174440300467900016166938745558392) (189688886490404889740597516575442985339034291116523972556189355893987888841174932008940800846220274348878601710318335058383648519873046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2033868325655 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (5010418415085729121035505952162952390667745275166161721643195008821273417639593729714063533858660214613876194641854174834312180334340426504150390625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (10190531312721390680685359330731450504528886530216238592711397207915976321079600041287979021515405652118287338325690832954934151260177381352774939888782958984375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (165154929897 : Int) * (411811531615861674393720409269480373849358948683387398342973392441665399943175218590610522594266958991116010156114906752924074204927841 : Int) * (10190531312721390680685359330731450504528886530216238592711397207915976321079600041287979021515405652118287338325690832954934151260177381352774939888782958984375 : Int) = (68012704634793833967743934169919180124708229208194466221826984591239518789545571009919932001486694186281138503127497450655867375078483592298562377 : Int) * 2033868325655 * 5010418415085729121035505952162952390667745275166161721643195008821273417639593729714063533858660214613876194641854174834312180334340426504150390625 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G004082E2LogY) * q11EdgeS005G004082E2LogP6) = N3.frac (68012704634793833967743934169919180124708229208194466221826984591239518789545571009919932001486694186281138503127497450655867375078483592298562377) (10190531312721390680685359330731450504528886530216238592711397207915976321079600041287979021515405652118287338325690832954934151260177381352774939888782958984375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2033868325655 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2033868325655 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4136620366102673131179025 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-165154929897 : Int) * (-165154929897 : Int) * (4136620366102673131179025 : Int) = (27276150869282984430609 : Int) * 2033868325655 * 2033868325655 := by decide +kernel
  have hBridge37 : (q11EdgeS005G004082E2LogY * q11EdgeS005G004082E2LogY) = N3.frac (27276150869282984430609) (4136620366102673131179025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G004082E2LogY ^ 2) = (q11EdgeS005G004082E2LogY * q11EdgeS005G004082E2LogY) := pow_two q11EdgeS005G004082E2LogY
  have hBridge39 : (q11EdgeS005G004082E2LogY ^ 2) = N3.frac (27276150869282984430609) (4136620366102673131179025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4136620366102673131179025 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (4136620366102673131179025 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 4136620366102673131179025 - (27276150869282984430609 : Int) * 1) * (4136620366102673131179025 : Int) = (4109344215233390146748416 : Int) * 1 * 4136620366102673131179025 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G004082E2LogY ^ 2)) = N3.frac (4109344215233390146748416) (4136620366102673131179025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (10190531312721390680685359330731450504528886530216238592711397207915976321079600041287979021515405652118287338325690832954934151260177381352774939888782958984375 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4136620366102673131179025 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (10123336732381928619711382829479715134365837236553162175984236533444009307920806071864774496661635503123855655326693254768024763624887052121119339315200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (4109344215233390146748416 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (68012704634793833967743934169919180124708229208194466221826984591239518789545571009919932001486694186281138503127497450655867375078483592298562377 : Int) * 4136620366102673131179025 * (10123336732381928619711382829479715134365837236553162175984236533444009307920806071864774496661635503123855655326693254768024763624887052121119339315200000000000 : Int) = (68012704634793833967743934169919180124708229208194466221826984591239518789545571009919932001486694186281138503127497450655867375078483592298562377 : Int) * 10190531312721390680685359330731450504528886530216238592711397207915976321079600041287979021515405652118287338325690832954934151260177381352774939888782958984375 * (4109344215233390146748416 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G004082E2LogY) * q11EdgeS005G004082E2LogP6) / ((1 : Rat) - (q11EdgeS005G004082E2LogY ^ 2))) = N3.frac (68012704634793833967743934169919180124708229208194466221826984591239518789545571009919932001486694186281138503127497450655867375078483592298562377) (10123336732381928619711382829479715134365837236553162175984236533444009307920806071864774496661635503123855655326693254768024763624887052121119339315200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (10123336732381928619711382829479715134365837236553162175984236533444009307920806071864774496661635503123855655326693254768024763624887052121119339315200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (5061668366190964309855691414739857567182918618276581087992118266722004653960403035932387248330817751561927827663346627384012381812443526060559669657600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (68012704634793833967743934169919180124708229208194466221826984591239518789545571009919932001486694186281138503127497450655867375078483592298562377 : Int) * (5061668366190964309855691414739857567182918618276581087992118266722004653960403035932387248330817751561927827663346627384012381812443526060559669657600000000000 : Int) = (68012704634793833967743934169919180124708229208194466221826984591239518789545571009919932001486694186281138503127497450655867375078483592298562377 : Int) * 1 * 10123336732381928619711382829479715134365837236553162175984236533444009307920806071864774496661635503123855655326693254768024763624887052121119339315200000000000 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G004082E2LogY) * q11EdgeS005G004082E2LogP6) / ((1 : Rat) - (q11EdgeS005G004082E2LogY ^ 2)))) = N3.frac (68012704634793833967743934169919180124708229208194466221826984591239518789545571009919932001486694186281138503127497450655867375078483592298562377) (5061668366190964309855691414739857567182918618276581087992118266722004653960403035932387248330817751561927827663346627384012381812443526060559669657600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G004082E2LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G004082E2LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G004082E2LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G004082E2LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((116794587235 : Int) * 1099511627776 - (934356697879 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G004082E2LogUp - q11EdgeS005G004082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (934356697879 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (934356697879 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (934356697879 : Int) = (1 : Int) * 1099511627776 * (934356697879 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G004082E2LogUp - q11EdgeS005G004082E2LogDown) / q11EdgeS005G004082E2LogDown) = N3.frac (1) (934356697879) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (189688886490404889740597516575442985339034291116523972556189355893987888841174932008940800846220274348878601710318335058383648519873046875 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (5061668366190964309855691414739857567182918618276581087992118266722004653960403035932387248330817751561927827663346627384012381812443526060559669657600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (7086335712667350033797967980635800594056086065587213523188965573410806515544564250305342147663144852186698958728685278337617334537420936484783537520640000000000 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-30874354353058865167980940519851724915811907235020377420268122062270177739411214140890266471871736066953174440300467900016166938745558392 : Int) * 5061668366190964309855691414739857567182918618276581087992118266722004653960403035932387248330817751561927827663346627384012381812443526060559669657600000000000 - (68012704634793833967743934169919180124708229208194466221826984591239518789545571009919932001486694186281138503127497450655867375078483592298562377 : Int) * 189688886490404889740597516575442985339034291116523972556189355893987888841174932008940800846220274348878601710318335058383648519873046875) * (7086335712667350033797967980635800594056086065587213523188965573410806515544564250305342147663144852186698958728685278337617334537420936484783537520640000000000 : Int) = (-1153394085998352356202220402559919098846639310314957870173687633250895247006588599429912109630263032750788073261739111819310337634370202970348753564198318546483 : Int) * 189688886490404889740597516575442985339034291116523972556189355893987888841174932008940800846220274348878601710318335058383648519873046875 * 5061668366190964309855691414739857567182918618276581087992118266722004653960403035932387248330817751561927827663346627384012381812443526060559669657600000000000 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G004082E2LogY * q11EdgeS005G004082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS005G004082E2LogY) * q11EdgeS005G004082E2LogP6) / ((1 : Rat) - (q11EdgeS005G004082E2LogY ^ 2))))) = N3.frac (-1153394085998352356202220402559919098846639310314957870173687633250895247006588599429912109630263032750788073261739111819310337634370202970348753564198318546483) (7086335712667350033797967980635800594056086065587213523188965573410806515544564250305342147663144852186698958728685278337617334537420936484783537520640000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G004082E2LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (7086335712667350033797967980635800594056086065587213523188965573410806515544564250305342147663144852186698958728685278337617334537420936484783537520640000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (346012485970085450869041405304482450881644827421250660311961209639199536891824426284440534553864494735678660094174085856328971412960006664296071168000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-1153394085998352356202220402559919098846639310314957870173687633250895247006588599429912109630263032750788073261739111819310337634370202970348753564198318546483 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 7086335712667350033797967980635800594056086065587213523188965573410806515544564250305342147663144852186698958728685278337617334537420936484783537520640000000000) * (346012485970085450869041405304482450881644827421250660311961209639199536891824426284440534553864494735678660094174085856328971412960006664296071168000000000000000000000 : Int) = (183519508483314064504882925489088343679132496870623132350089008452967788248653669794734892009143108255626469298581901927006327971275860810797706798037280833885722354681 : Int) * 7086335712667350033797967980635800594056086065587213523188965573410806515544564250305342147663144852186698958728685278337617334537420936484783537520640000000000 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G004082E2LogY * q11EdgeS005G004082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS005G004082E2LogY) * q11EdgeS005G004082E2LogP6) / ((1 : Rat) - (q11EdgeS005G004082E2LogY ^ 2))))) + ((q11EdgeS005G004082E2LogK : Rat) * L2.lo)) = N3.frac (183519508483314064504882925489088343679132496870623132350089008452967788248653669794734892009143108255626469298581901927006327971275860810797706798037280833885722354681) (346012485970085450869041405304482450881644827421250660311961209639199536891824426284440534553864494735678660094174085856328971412960006664296071168000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (189688886490404889740597516575442985339034291116523972556189355893987888841174932008940800846220274348878601710318335058383648519873046875 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (5061668366190964309855691414739857567182918618276581087992118266722004653960403035932387248330817751561927827663346627384012381812443526060559669657600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (35431678563336750168989839903179002970280430327936067615944827867054032577722821251526710738315724260933494793643426391688086672687104682423917687603200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-30874354353058865167980940519851724915811907235020377420268122062270177739411214140890266471871736066953174440300467900016166938745558392 : Int) * 5061668366190964309855691414739857567182918618276581087992118266722004653960403035932387248330817751561927827663346627384012381812443526060559669657600000000000 + (68012704634793833967743934169919180124708229208194466221826984591239518789545571009919932001486694186281138503127497450655867375078483592298562377 : Int) * 189688886490404889740597516575442985339034291116523972556189355893987888841174932008940800846220274348878601710318335058383648519873046875) * (35431678563336750168989839903179002970280430327936067615944827867054032577722821251526710738315724260933494793643426391688086672687104682423917687603200000000000 : Int) = (-5766970429990809603146214899124047079154817683053043435659523443727370657248665643886506910157176284705919552590087623157507903207541832708492669050699412859137 : Int) * 189688886490404889740597516575442985339034291116523972556189355893987888841174932008940800846220274348878601710318335058383648519873046875 * 5061668366190964309855691414739857567182918618276581087992118266722004653960403035932387248330817751561927827663346627384012381812443526060559669657600000000000 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G004082E2LogY * q11EdgeS005G004082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS005G004082E2LogY) * q11EdgeS005G004082E2LogP6) / ((1 : Rat) - (q11EdgeS005G004082E2LogY ^ 2))))) = N3.frac (-5766970429990809603146214899124047079154817683053043435659523443727370657248665643886506910157176284705919552590087623157507903207541832708492669050699412859137) (35431678563336750168989839903179002970280430327936067615944827867054032577722821251526710738315724260933494793643426391688086672687104682423917687603200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (35431678563336750168989839903179002970280430327936067615944827867054032577722821251526710738315724260933494793643426391688086672687104682423917687603200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (934356697879 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (3221061687576068197180894536652636633661857302539642510540438897004912052520256477411519158028702205539408617603947853789826061153373152947628880691200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-5766970429990809603146214899124047079154817683053043435659523443727370657248665643886506910157176284705919552590087623157507903207541832708492669050699412859137 : Int) * 934356697879 + (1 : Int) * 35431678563336750168989839903179002970280430327936067615944827867054032577722821251526710738315724260933494793643426391688086672687104682423917687603200000000000) * (3221061687576068197180894536652636633661857302539642510540438897004912052520256477411519158028702205539408617603947853789826061153373152947628880691200000000000 : Int) = (-524270039086626242660299173042285367892739980146666717346611031585857138918098800628495834876676908101793534663456084586439116982583446388712763849990855714467 : Int) * 35431678563336750168989839903179002970280430327936067615944827867054032577722821251526710738315724260933494793643426391688086672687104682423917687603200000000000 * 934356697879 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G004082E2LogY * q11EdgeS005G004082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS005G004082E2LogY) * q11EdgeS005G004082E2LogP6) / ((1 : Rat) - (q11EdgeS005G004082E2LogY ^ 2))))) + ((q11EdgeS005G004082E2LogUp - q11EdgeS005G004082E2LogDown) / q11EdgeS005G004082E2LogDown)) = N3.frac (-524270039086626242660299173042285367892739980146666717346611031585857138918098800628495834876676908101793534663456084586439116982583446388712763849990855714467) (3221061687576068197180894536652636633661857302539642510540438897004912052520256477411519158028702205539408617603947853789826061153373152947628880691200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G004082E2LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (3221061687576068197180894536652636633661857302539642510540438897004912052520256477411519158028702205539408617603947853789826061153373152947628880691200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (31455680542735040988094673209498404625604075220113696391996473603563594262893129662221866777624044975970787281288553259666270128450909696754188288000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-524270039086626242660299173042285367892739980146666717346611031585857138918098800628495834876676908101793534663456084586439116982583446388712763849990855714467 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 3221061687576068197180894536652636633661857302539642510540438897004912052520256477411519158028702205539408617603947853789826061153373152947628880691200000000000) * (31455680542735040988094673209498404625604075220113696391996473603563594262893129662221866777624044975970787281288553259666270128450909696754188288000000000000000000000 : Int) = (16683591680335789521558286894513884579479060981371132116188842076280082822453779123831687978357462962768011942403924991328216335596346482593462915716261400874999899509 : Int) * 3221061687576068197180894536652636633661857302539642510540438897004912052520256477411519158028702205539408617603947853789826061153373152947628880691200000000000 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G004082E2LogY * q11EdgeS005G004082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS005G004082E2LogY) * q11EdgeS005G004082E2LogP6) / ((1 : Rat) - (q11EdgeS005G004082E2LogY ^ 2))))) + ((q11EdgeS005G004082E2LogUp - q11EdgeS005G004082E2LogDown) / q11EdgeS005G004082E2LogDown)) + ((q11EdgeS005G004082E2LogK : Rat) * L2.hi)) = N3.frac (16683591680335789521558286894513884579479060981371132116188842076280082822453779123831687978357462962768011942403924991328216335596346482593462915716261400874999899509) (31455680542735040988094673209498404625604075220113696391996473603563594262893129662221866777624044975970787281288553259666270128450909696754188288000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (346012485970085450869041405304482450881644827421250660311961209639199536891824426284440534553864494735678660094174085856328971412960006664296071168000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (583163445490 : Int) * 346012485970085450869041405304482450881644827421250660311961209639199536891824426284440534553864494735678660094174085856328971412960006664296071168000000000000000000000 ≤ (183519508483314064504882925489088343679132496870623132350089008452967788248653669794734892009143108255626469298581901927006327971275860810797706798037280833885722354681 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (183519508483314064504882925489088343679132496870623132350089008452967788248653669794734892009143108255626469298581901927006327971275860810797706798037280833885722354681 : Int) * 1099511627776 < ((583163445490 : Int)+1) * 346012485970085450869041405304482450881644827421250660311961209639199536891824426284440534553864494735678660094174085856328971412960006664296071168000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G004082E2LogY * q11EdgeS005G004082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS005G004082E2LogY) * q11EdgeS005G004082E2LogP6) / ((1 : Rat) - (q11EdgeS005G004082E2LogY ^ 2))))) + ((q11EdgeS005G004082E2LogK : Rat) * L2.lo))) = N3.frac (583163445490) 1099511627776 := root129_rdn_cert (583163445490 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (31455680542735040988094673209498404625604075220113696391996473603563594262893129662221866777624044975970787281288553259666270128450909696754188288000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((583163445492 : Int)-1) * 31455680542735040988094673209498404625604075220113696391996473603563594262893129662221866777624044975970787281288553259666270128450909696754188288000000000000000000000 < (16683591680335789521558286894513884579479060981371132116188842076280082822453779123831687978357462962768011942403924991328216335596346482593462915716261400874999899509 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (16683591680335789521558286894513884579479060981371132116188842076280082822453779123831687978357462962768011942403924991328216335596346482593462915716261400874999899509 : Int) * 1099511627776 ≤ (583163445492 : Int) * 31455680542735040988094673209498404625604075220113696391996473603563594262893129662221866777624044975970787281288553259666270128450909696754188288000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G004082E2LogY * q11EdgeS005G004082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS005G004082E2LogY) * q11EdgeS005G004082E2LogP6) / ((1 : Rat) - (q11EdgeS005G004082E2LogY ^ 2))))) + ((q11EdgeS005G004082E2LogUp - q11EdgeS005G004082E2LogDown) / q11EdgeS005G004082E2LogDown)) + ((q11EdgeS005G004082E2LogK : Rat) * L2.hi))) = N3.frac (583163445492) 1099511627776 := root129_rup_cert (583163445492 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G004082E2LogPositive.lo = N3.frac (291581722745) (549755813888) := by simp only [q11EdgeS005G004082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G004082E2LogPositive.hi = N3.frac (145790861373) (274877906944) := by simp only [q11EdgeS005G004082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (583163445490 : Int) * 549755813888 = (291581722745 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G004082E2LogY * q11EdgeS005G004082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS005G004082E2LogY) * q11EdgeS005G004082E2LogP6) / ((1 : Rat) - (q11EdgeS005G004082E2LogY ^ 2))))) + ((q11EdgeS005G004082E2LogK : Rat) * L2.lo))) = q11EdgeS005G004082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (583163445492 : Int) * 274877906944 = (145790861373 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G004082E2LogY * q11EdgeS005G004082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS005G004082E2LogY) * q11EdgeS005G004082E2LogP6) / ((1 : Rat) - (q11EdgeS005G004082E2LogY ^ 2))))) + ((q11EdgeS005G004082E2LogUp - q11EdgeS005G004082E2LogDown) / q11EdgeS005G004082E2LogDown)) + ((q11EdgeS005G004082E2LogK : Rat) * L2.hi))) = q11EdgeS005G004082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G004082E2LogValue : QI := ⟨((291581722745 : Rat) / 549755813888), ((145790861373 : Rat) / 274877906944)⟩
theorem q11EdgeS005G004082E2LogValue_exact : logI q11EdgeS005G004082E2LogArgument = q11EdgeS005G004082E2LogValue := by
  refine q11LogI082_exact q11EdgeS005G004082E2LogArgument q11EdgeS005G004082E2LogK q11EdgeS005G004082E2LogPositive q11EdgeS005G004082E2LogValue q11EdgeS005G004082E2LogK_exact q11EdgeS005G004082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G004082E2LogArgument = N3.frac (484191751009751069585252292069257346597281) (284888234609376841934138048887332025000000) := by simp only [q11EdgeS005G004082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (284888234609376841934138048887332025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 284888234609376841934138048887332025000000 < (484191751009751069585252292069257346597281 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G004082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G004082E2LogPositive.lo = N3.frac (291581722745) (549755813888) := by simp only [q11EdgeS005G004082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G004082E2LogPositive.hi = N3.frac (145790861373) (274877906944) := by simp only [q11EdgeS005G004082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G004082E2LogValue.lo = N3.frac (291581722745) (549755813888) := by simp only [q11EdgeS005G004082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G004082E2LogValue.hi = N3.frac (145790861373) (274877906944) := by simp only [q11EdgeS005G004082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (291581722745 : Int) * 549755813888 = (291581722745 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G004082E2LogPositive.lo = q11EdgeS005G004082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (145790861373 : Int) * 274877906944 = (145790861373 : Int) * 274877906944 := by decide +kernel
  have hBridge20 : q11EdgeS005G004082E2LogPositive.hi = q11EdgeS005G004082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G004082E2AtanMagnitude : Rat := ((348730082429310364591 : Rat) / 602145398237500000000)
def q11EdgeS005G004082E2AtanReduced : Rat := ((348730082429310364591 : Rat) / 602145398237500000000)
def q11EdgeS005G004082E2AtanRatio : Rat := ((95314766621120729182 : Rat) / 1553020878904310364591)
def q11EdgeS005G004082E2AtanDown : Rat := ((33740594097 : Rat) / 549755813888)
def q11EdgeS005G004082E2AtanUp : Rat := ((67481188195 : Rat) / 1099511627776)
def q11EdgeS005G004082E2AtanIndex : Nat := 2
theorem q11EdgeS005G004082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G004082E2AtanArgument = q11EdgeS005G004082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS005G004082E2AtanArgument = N3.frac (-348730082429310364591) (602145398237500000000) := by simp only [q11EdgeS005G004082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (602145398237500000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-348730082429310364591 : Int) * 1 < (0 : Int) * 602145398237500000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G004082E2AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G004082E2AtanArgument) = N3.frac (348730082429310364591) (602145398237500000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-348730082429310364591) (602145398237500000000))
  have hBridge8 : q11EdgeS005G004082E2AtanMagnitude = N3.frac (348730082429310364591) (602145398237500000000) := by simp only [q11EdgeS005G004082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (348730082429310364591 : Int) * 602145398237500000000 = (348730082429310364591 : Int) * 602145398237500000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G004082E2AtanArgument) = q11EdgeS005G004082E2AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G004082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS005G004082E2AtanMagnitude = q11EdgeS005G004082E2AtanReduced := by
  have hBridge1 : q11EdgeS005G004082E2AtanMagnitude = N3.frac (348730082429310364591) (602145398237500000000) := by simp only [q11EdgeS005G004082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (602145398237500000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (348730082429310364591 : Int) * 1 ≤ (1 : Int) * 602145398237500000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G004082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G004082E2AtanReduced = N3.frac (348730082429310364591) (602145398237500000000) := by simp only [q11EdgeS005G004082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (348730082429310364591 : Int) * 602145398237500000000 = (348730082429310364591 : Int) * 602145398237500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G004082E2AtanMagnitude = q11EdgeS005G004082E2AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G004082E2AtanIndex_exact : atIdx q11EdgeS005G004082E2AtanReduced = q11EdgeS005G004082E2AtanIndex := by
  have hBridge1 : q11EdgeS005G004082E2AtanReduced = N3.frac (348730082429310364591) (602145398237500000000) := by simp only [q11EdgeS005G004082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (602145398237500000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 602145398237500000000 ≤ (348730082429310364591 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G004082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (602145398237500000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 602145398237500000000 ≤ (348730082429310364591 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G004082E2AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (602145398237500000000 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (348730082429310364591 : Int) * 8 < (5 : Int) * 602145398237500000000 := by decide +kernel
  have hBridge37 : q11EdgeS005G004082E2AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G004082E2AtanIndex]
theorem q11EdgeS005G004082E2AtanRatio_exact : (q11EdgeS005G004082E2AtanReduced - (q11EdgeS005G004082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS005G004082E2AtanReduced * ((q11EdgeS005G004082E2AtanIndex : Rat) / 4)) = q11EdgeS005G004082E2AtanRatio := by
  have hBridge1 : q11EdgeS005G004082E2AtanReduced = N3.frac (348730082429310364591) (602145398237500000000) := by simp only [q11EdgeS005G004082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G004082E2AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G004082E2AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G004082E2AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G004082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((348730082429310364591 : Int) * 2 - (1 : Int) * 602145398237500000000) * (602145398237500000000 : Int) = (47657383310560364591 : Int) * 602145398237500000000 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G004082E2AtanReduced - ((q11EdgeS005G004082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (47657383310560364591) (602145398237500000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1204290796475000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (348730082429310364591 : Int) * (1 : Int) * (1204290796475000000000 : Int) = (348730082429310364591 : Int) * 602145398237500000000 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G004082E2AtanReduced * ((q11EdgeS005G004082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (348730082429310364591) (1204290796475000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1204290796475000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1204290796475000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1204290796475000000000 + (348730082429310364591 : Int) * 1) * (1204290796475000000000 : Int) = (1553020878904310364591 : Int) * 1 * 1204290796475000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G004082E2AtanReduced * ((q11EdgeS005G004082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1553020878904310364591) (1204290796475000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1204290796475000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1553020878904310364591 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1553020878904310364591 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (47657383310560364591 : Int) * 1204290796475000000000 * (1553020878904310364591 : Int) = (95314766621120729182 : Int) * 602145398237500000000 * (1553020878904310364591 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G004082E2AtanReduced - ((q11EdgeS005G004082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G004082E2AtanReduced * ((q11EdgeS005G004082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (95314766621120729182) (1553020878904310364591) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G004082E2AtanRatio = N3.frac (95314766621120729182) (1553020878904310364591) := by simp only [q11EdgeS005G004082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1553020878904310364591 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1553020878904310364591 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (95314766621120729182 : Int) * 1553020878904310364591 = (95314766621120729182 : Int) * 1553020878904310364591 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G004082E2AtanReduced - ((q11EdgeS005G004082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G004082E2AtanReduced * ((q11EdgeS005G004082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G004082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G004082E2AtanDown_exact : rdn q11EdgeS005G004082E2AtanRatio = q11EdgeS005G004082E2AtanDown := by
  have hBridge1 : q11EdgeS005G004082E2AtanRatio = N3.frac (95314766621120729182) (1553020878904310364591) := by simp only [q11EdgeS005G004082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1553020878904310364591 : Nat) := by decide +kernel
  have hInt3 : (67481188194 : Int) * 1553020878904310364591 ≤ (95314766621120729182 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (95314766621120729182 : Int) * 1099511627776 < ((67481188194 : Int)+1) * 1553020878904310364591 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G004082E2AtanRatio) = N3.frac (67481188194) 1099511627776 := root129_rdn_cert (67481188194 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G004082E2AtanDown = N3.frac (33740594097) (549755813888) := by simp only [q11EdgeS005G004082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (67481188194 : Int) * 549755813888 = (33740594097 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G004082E2AtanRatio) = q11EdgeS005G004082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G004082E2AtanUp_exact : rup q11EdgeS005G004082E2AtanRatio = q11EdgeS005G004082E2AtanUp := by
  have hBridge1 : q11EdgeS005G004082E2AtanRatio = N3.frac (95314766621120729182) (1553020878904310364591) := by simp only [q11EdgeS005G004082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1553020878904310364591 : Nat) := by decide +kernel
  have hInt3 : ((67481188195 : Int)-1) * 1553020878904310364591 < (95314766621120729182 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (95314766621120729182 : Int) * 1099511627776 ≤ (67481188195 : Int) * 1553020878904310364591 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G004082E2AtanRatio) = N3.frac (67481188195) 1099511627776 := root129_rup_cert (67481188195 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G004082E2AtanUp = N3.frac (67481188195) (1099511627776) := by simp only [q11EdgeS005G004082E2AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (67481188195 : Int) * 1099511627776 = (67481188195 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G004082E2AtanRatio) = q11EdgeS005G004082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G004082E2AtanH0 : Rat := ((138521311522246454304689060585492296875652686114281293523690393816725264646034793407532416730035097888206365165354131099 : Rat) / (55 * 2 ^ 390))
def q11EdgeS005G004082E2AtanH1 : Rat := ((457869104692860940721946985140230199785258100814693141079703403113352346500110265243681764376207 : Rat) / (165 * 2 ^ 312))
def q11EdgeS005G004082E2AtanH2 : Rat := ((302862174102384352146459702249699191710067873514933990305603621207223899 : Rat) / (55 * 2 ^ 234))
def q11EdgeS005G004082E2AtanH3 : Rat := ((1001847749277857824582641026559393803790293557575 : Rat) / (77 * 2 ^ 156))
def q11EdgeS005G004082E2AtanH4 : Rat := ((3314300154730063629233303 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G004082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G004082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G004082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G004082E2AtanP1 : Rat := ((1138427690018511245409 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G004082E2AtanP2 : Rat := ((1296017605400883528700324616626592223577281 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G004082E2AtanP3 : Rat := ((1475422328739850259485319534381544581455386235676900044467952929 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G004082E2AtanP4 : Rat := ((1679661633509040246660994548309102456431990575127243748978044739945713299504579352961 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G004082E2AtanP5 : Rat := ((1912173313448415910825273898560124478360957574103416865270570794452142896091393101437770276611975501806049 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G004082E2AtanP6 : Rat := ((2176871048144122768989846864942683740868808553235084478775482787248070877908846390207220259347436493189781282679037695759679041 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G004082E2AtanH6_exact : hsum (-q11EdgeS005G004082E2AtanDown ^ 2) 6 0 = q11EdgeS005G004082E2AtanH6 := by
  have hBridge1 : q11EdgeS005G004082E2AtanDown = N3.frac (33740594097) (549755813888) := by simp only [q11EdgeS005G004082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33740594097 : Int) * (33740594097 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1138427690018511245409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G004082E2AtanDown * q11EdgeS005G004082E2AtanDown) = N3.frac (1138427690018511245409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082E2AtanDown ^ 2) = (q11EdgeS005G004082E2AtanDown * q11EdgeS005G004082E2AtanDown) := pow_two q11EdgeS005G004082E2AtanDown
  have hBridge8 : (q11EdgeS005G004082E2AtanDown ^ 2) = N3.frac (1138427690018511245409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082E2AtanDown ^ 2)) = N3.frac (-1138427690018511245409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1138427690018511245409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082E2AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G004082E2AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G004082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G004082E2AtanH5_exact : hsum (-q11EdgeS005G004082E2AtanDown ^ 2) 5 1 = q11EdgeS005G004082E2AtanH5 := by
  have hBridge1 : q11EdgeS005G004082E2AtanDown = N3.frac (33740594097) (549755813888) := by simp only [q11EdgeS005G004082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33740594097 : Int) * (33740594097 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1138427690018511245409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G004082E2AtanDown * q11EdgeS005G004082E2AtanDown) = N3.frac (1138427690018511245409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082E2AtanDown ^ 2) = (q11EdgeS005G004082E2AtanDown * q11EdgeS005G004082E2AtanDown) := pow_two q11EdgeS005G004082E2AtanDown
  have hBridge8 : (q11EdgeS005G004082E2AtanDown ^ 2) = N3.frac (1138427690018511245409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082E2AtanDown ^ 2)) = N3.frac (-1138427690018511245409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1138427690018511245409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082E2AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G004082E2AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G004082E2AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G004082E2AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-1138427690018511245409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G004082E2AtanDown ^ 2)) * q11EdgeS005G004082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G004082E2AtanDown ^ 2)) * q11EdgeS005G004082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G004082E2AtanDown ^ 2)) * q11EdgeS005G004082E2AtanH6)) = q11EdgeS005G004082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G004082E2AtanDown ^ 2) 5 0 q11EdgeS005G004082E2AtanH6 q11EdgeS005G004082E2AtanH5 q11EdgeS005G004082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_db7b44cc980eabfe : q11EdgeS005G004082E2AtanH4 = N3.frac (3314300154730063629233303) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G004082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082E2AtanH4_exact : hsum (-q11EdgeS005G004082E2AtanDown ^ 2) 4 2 = q11EdgeS005G004082E2AtanH4 := by
  have hBridge1 : q11EdgeS005G004082E2AtanDown = N3.frac (33740594097) (549755813888) := by simp only [q11EdgeS005G004082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33740594097 : Int) * (33740594097 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1138427690018511245409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G004082E2AtanDown * q11EdgeS005G004082E2AtanDown) = N3.frac (1138427690018511245409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082E2AtanDown ^ 2) = (q11EdgeS005G004082E2AtanDown * q11EdgeS005G004082E2AtanDown) := pow_two q11EdgeS005G004082E2AtanDown
  have hBridge8 : (q11EdgeS005G004082E2AtanDown ^ 2) = N3.frac (1138427690018511245409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082E2AtanDown ^ 2)) = N3.frac (-1138427690018511245409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1138427690018511245409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082E2AtanH4 = N3.frac (3314300154730063629233303) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_db7b44cc980eabfe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G004082E2AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G004082E2AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1138427690018511245409 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1138427690018511245409 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G004082E2AtanDown ^ 2)) * q11EdgeS005G004082E2AtanH5) = N3.frac (-1138427690018511245409) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1138427690018511245409 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3314300154730063629233303 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G004082E2AtanDown ^ 2)) * q11EdgeS005G004082E2AtanH5)) = N3.frac (3314300154730063629233303) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3314300154730063629233303 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3314300154730063629233303 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G004082E2AtanDown ^ 2)) * q11EdgeS005G004082E2AtanH5)) = q11EdgeS005G004082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G004082E2AtanDown ^ 2) 4 1 q11EdgeS005G004082E2AtanH5 q11EdgeS005G004082E2AtanH4 q11EdgeS005G004082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b4d8ebcb210b5653 : q11EdgeS005G004082E2AtanH3 = N3.frac (1001847749277857824582641026559393803790293557575) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G004082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082E2AtanH3_exact : hsum (-q11EdgeS005G004082E2AtanDown ^ 2) 3 3 = q11EdgeS005G004082E2AtanH3 := by
  have hBridge1 : q11EdgeS005G004082E2AtanDown = N3.frac (33740594097) (549755813888) := by simp only [q11EdgeS005G004082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33740594097 : Int) * (33740594097 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1138427690018511245409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G004082E2AtanDown * q11EdgeS005G004082E2AtanDown) = N3.frac (1138427690018511245409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082E2AtanDown ^ 2) = (q11EdgeS005G004082E2AtanDown * q11EdgeS005G004082E2AtanDown) := pow_two q11EdgeS005G004082E2AtanDown
  have hBridge8 : (q11EdgeS005G004082E2AtanDown ^ 2) = N3.frac (1138427690018511245409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082E2AtanDown ^ 2)) = N3.frac (-1138427690018511245409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1138427690018511245409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082E2AtanH3 = N3.frac (1001847749277857824582641026559393803790293557575) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b4d8ebcb210b5653
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G004082E2AtanH4 = N3.frac (3314300154730063629233303) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_db7b44cc980eabfe
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1138427690018511245409 : Int) * (3314300154730063629233303 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-419232341019704526056042276150110317594295103 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G004082E2AtanDown ^ 2)) * q11EdgeS005G004082E2AtanH4) = N3.frac (-419232341019704526056042276150110317594295103) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-419232341019704526056042276150110317594295103 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1001847749277857824582641026559393803790293557575 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G004082E2AtanDown ^ 2)) * q11EdgeS005G004082E2AtanH4)) = N3.frac (1001847749277857824582641026559393803790293557575) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1001847749277857824582641026559393803790293557575 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1001847749277857824582641026559393803790293557575 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G004082E2AtanDown ^ 2)) * q11EdgeS005G004082E2AtanH4)) = q11EdgeS005G004082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G004082E2AtanDown ^ 2) 3 2 q11EdgeS005G004082E2AtanH4 q11EdgeS005G004082E2AtanH3 q11EdgeS005G004082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_69ed5970525058ed : q11EdgeS005G004082E2AtanH2 = N3.frac (302862174102384352146459702249699191710067873514933990305603621207223899) (((55 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G004082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082E2AtanH2_exact : hsum (-q11EdgeS005G004082E2AtanDown ^ 2) 2 4 = q11EdgeS005G004082E2AtanH2 := by
  have hBridge1 : q11EdgeS005G004082E2AtanDown = N3.frac (33740594097) (549755813888) := by simp only [q11EdgeS005G004082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33740594097 : Int) * (33740594097 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1138427690018511245409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G004082E2AtanDown * q11EdgeS005G004082E2AtanDown) = N3.frac (1138427690018511245409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082E2AtanDown ^ 2) = (q11EdgeS005G004082E2AtanDown * q11EdgeS005G004082E2AtanDown) := pow_two q11EdgeS005G004082E2AtanDown
  have hBridge8 : (q11EdgeS005G004082E2AtanDown ^ 2) = N3.frac (1138427690018511245409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082E2AtanDown ^ 2)) = N3.frac (-1138427690018511245409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1138427690018511245409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082E2AtanH2 = N3.frac (302862174102384352146459702249699191710067873514933990305603621207223899) (((55 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_69ed5970525058ed
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G004082E2AtanH3 = N3.frac (1001847749277857824582641026559393803790293557575) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b4d8ebcb210b5653
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1138427690018511245409 : Int) * (1001847749277857824582641026559393803790293557575 : Int) * (((11 * 2 ^ 234 : Nat) : Int) : Int) = (-162933031280090900133911138097985639556184252112603624309488927989025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G004082E2AtanDown ^ 2)) * q11EdgeS005G004082E2AtanH3) = N3.frac (-162933031280090900133911138097985639556184252112603624309488927989025) (((11 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 234 : Nat) : Int) + (-162933031280090900133911138097985639556184252112603624309488927989025 : Int) * 5) * (((55 * 2 ^ 234 : Nat) : Int) : Int) = (302862174102384352146459702249699191710067873514933990305603621207223899 : Int) * 5 * ((11 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G004082E2AtanDown ^ 2)) * q11EdgeS005G004082E2AtanH3)) = N3.frac (302862174102384352146459702249699191710067873514933990305603621207223899) (((55 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (302862174102384352146459702249699191710067873514933990305603621207223899 : Int) * ((55 * 2 ^ 234 : Nat) : Int) = (302862174102384352146459702249699191710067873514933990305603621207223899 : Int) * ((55 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G004082E2AtanDown ^ 2)) * q11EdgeS005G004082E2AtanH3)) = q11EdgeS005G004082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G004082E2AtanDown ^ 2) 2 3 q11EdgeS005G004082E2AtanH3 q11EdgeS005G004082E2AtanH2 q11EdgeS005G004082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5eaf7136877fd0e8 : q11EdgeS005G004082E2AtanH1 = N3.frac (457869104692860940721946985140230199785258100814693141079703403113352346500110265243681764376207) (((165 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G004082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082E2AtanH1_exact : hsum (-q11EdgeS005G004082E2AtanDown ^ 2) 1 5 = q11EdgeS005G004082E2AtanH1 := by
  have hBridge1 : q11EdgeS005G004082E2AtanDown = N3.frac (33740594097) (549755813888) := by simp only [q11EdgeS005G004082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33740594097 : Int) * (33740594097 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1138427690018511245409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G004082E2AtanDown * q11EdgeS005G004082E2AtanDown) = N3.frac (1138427690018511245409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082E2AtanDown ^ 2) = (q11EdgeS005G004082E2AtanDown * q11EdgeS005G004082E2AtanDown) := pow_two q11EdgeS005G004082E2AtanDown
  have hBridge8 : (q11EdgeS005G004082E2AtanDown ^ 2) = N3.frac (1138427690018511245409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082E2AtanDown ^ 2)) = N3.frac (-1138427690018511245409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1138427690018511245409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082E2AtanH1 = N3.frac (457869104692860940721946985140230199785258100814693141079703403113352346500110265243681764376207) (((165 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_5eaf7136877fd0e8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G004082E2AtanH2 = N3.frac (302862174102384352146459702249699191710067873514933990305603621207223899) (((55 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_69ed5970525058ed
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-1138427690018511245409 : Int) * (302862174102384352146459702249699191710067873514933990305603621207223899 : Int) * (((55 * 2 ^ 312 : Nat) : Int) : Int) = (-344786685257361597536153181544837445472232970122992487868772439067557570191409308437998829691 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((55 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G004082E2AtanDown ^ 2)) * q11EdgeS005G004082E2AtanH2) = N3.frac (-344786685257361597536153181544837445472232970122992487868772439067557570191409308437998829691) (((55 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((55 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 312 : Nat) : Int) + (-344786685257361597536153181544837445472232970122992487868772439067557570191409308437998829691 : Int) * 3) * (((165 * 2 ^ 312 : Nat) : Int) : Int) = (457869104692860940721946985140230199785258100814693141079703403113352346500110265243681764376207 : Int) * 3 * ((55 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G004082E2AtanDown ^ 2)) * q11EdgeS005G004082E2AtanH2)) = N3.frac (457869104692860940721946985140230199785258100814693141079703403113352346500110265243681764376207) (((165 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (457869104692860940721946985140230199785258100814693141079703403113352346500110265243681764376207 : Int) * ((165 * 2 ^ 312 : Nat) : Int) = (457869104692860940721946985140230199785258100814693141079703403113352346500110265243681764376207 : Int) * ((165 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G004082E2AtanDown ^ 2)) * q11EdgeS005G004082E2AtanH2)) = q11EdgeS005G004082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G004082E2AtanDown ^ 2) 1 4 q11EdgeS005G004082E2AtanH2 q11EdgeS005G004082E2AtanH1 q11EdgeS005G004082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e839e419281d36ad : q11EdgeS005G004082E2AtanH0 = N3.frac (138521311522246454304689060585492296875652686114281293523690393816725264646034793407532416730035097888206365165354131099) (((55 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G004082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082E2AtanH0_exact : hsum (-q11EdgeS005G004082E2AtanDown ^ 2) 0 6 = q11EdgeS005G004082E2AtanH0 := by
  have hBridge1 : q11EdgeS005G004082E2AtanDown = N3.frac (33740594097) (549755813888) := by simp only [q11EdgeS005G004082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33740594097 : Int) * (33740594097 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1138427690018511245409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G004082E2AtanDown * q11EdgeS005G004082E2AtanDown) = N3.frac (1138427690018511245409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082E2AtanDown ^ 2) = (q11EdgeS005G004082E2AtanDown * q11EdgeS005G004082E2AtanDown) := pow_two q11EdgeS005G004082E2AtanDown
  have hBridge8 : (q11EdgeS005G004082E2AtanDown ^ 2) = N3.frac (1138427690018511245409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082E2AtanDown ^ 2)) = N3.frac (-1138427690018511245409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1138427690018511245409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082E2AtanH0 = N3.frac (138521311522246454304689060585492296875652686114281293523690393816725264646034793407532416730035097888206365165354131099) (((55 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e839e419281d36ad
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G004082E2AtanH1 = N3.frac (457869104692860940721946985140230199785258100814693141079703403113352346500110265243681764376207) (((165 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_5eaf7136877fd0e8
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-1138427690018511245409 : Int) * (457869104692860940721946985140230199785258100814693141079703403113352346500110265243681764376207 : Int) * (((55 * 2 ^ 390 : Nat) : Int) : Int) = (-173750289062112522533160567013223718227996117757078747487598966219675989635387944645800487159805167432965360525861221 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((165 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G004082E2AtanDown ^ 2)) * q11EdgeS005G004082E2AtanH1) = N3.frac (-173750289062112522533160567013223718227996117757078747487598966219675989635387944645800487159805167432965360525861221) (((55 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 390 : Nat) : Int) + (-173750289062112522533160567013223718227996117757078747487598966219675989635387944645800487159805167432965360525861221 : Int) * 1) * (((55 * 2 ^ 390 : Nat) : Int) : Int) = (138521311522246454304689060585492296875652686114281293523690393816725264646034793407532416730035097888206365165354131099 : Int) * 1 * ((55 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G004082E2AtanDown ^ 2)) * q11EdgeS005G004082E2AtanH1)) = N3.frac (138521311522246454304689060585492296875652686114281293523690393816725264646034793407532416730035097888206365165354131099) (((55 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (138521311522246454304689060585492296875652686114281293523690393816725264646034793407532416730035097888206365165354131099 : Int) * ((55 * 2 ^ 390 : Nat) : Int) = (138521311522246454304689060585492296875652686114281293523690393816725264646034793407532416730035097888206365165354131099 : Int) * ((55 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G004082E2AtanDown ^ 2)) * q11EdgeS005G004082E2AtanH1)) = q11EdgeS005G004082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G004082E2AtanDown ^ 2) 0 5 q11EdgeS005G004082E2AtanH1 q11EdgeS005G004082E2AtanH0 q11EdgeS005G004082E2AtanH1_exact hBridge33
theorem q11EdgeS005G004082E2AtanP0_exact : (q11EdgeS005G004082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G004082E2AtanP0 := by
  have hBridge1 : q11EdgeS005G004082E2AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G004082E2AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G004082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_453e35abbea2ba26 : q11EdgeS005G004082E2AtanP1 = N3.frac (1138427690018511245409) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G004082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082E2AtanP1_exact : (q11EdgeS005G004082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G004082E2AtanP1 := by
  have hBridge1 : q11EdgeS005G004082E2AtanP1 = N3.frac (1138427690018511245409) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_453e35abbea2ba26
  have hBridge2 : q11EdgeS005G004082E2AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G004082E2AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082E2AtanDown = N3.frac (33740594097) (549755813888) := by simp only [q11EdgeS005G004082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33740594097 : Int) * (33740594097 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1138427690018511245409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G004082E2AtanDown * q11EdgeS005G004082E2AtanDown) = N3.frac (1138427690018511245409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082E2AtanDown ^ 2) = (q11EdgeS005G004082E2AtanDown * q11EdgeS005G004082E2AtanDown) := pow_two q11EdgeS005G004082E2AtanDown
  have hBridge10 : (q11EdgeS005G004082E2AtanDown ^ 2) = N3.frac (1138427690018511245409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1138427690018511245409 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1138427690018511245409 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G004082E2AtanP0 * (q11EdgeS005G004082E2AtanDown ^ 2)) = N3.frac (1138427690018511245409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1138427690018511245409 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1138427690018511245409 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G004082E2AtanP0 * (q11EdgeS005G004082E2AtanDown ^ 2)) = q11EdgeS005G004082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082E2AtanDown ^ 2) 0 q11EdgeS005G004082E2AtanP0 q11EdgeS005G004082E2AtanP1 q11EdgeS005G004082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c09a17aaec6d149f : q11EdgeS005G004082E2AtanP2 = N3.frac (1296017605400883528700324616626592223577281) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G004082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082E2AtanP2_exact : (q11EdgeS005G004082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G004082E2AtanP2 := by
  have hBridge1 : q11EdgeS005G004082E2AtanP2 = N3.frac (1296017605400883528700324616626592223577281) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c09a17aaec6d149f
  have hBridge2 : q11EdgeS005G004082E2AtanP1 = N3.frac (1138427690018511245409) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_453e35abbea2ba26
  have hBridge3 : q11EdgeS005G004082E2AtanDown = N3.frac (33740594097) (549755813888) := by simp only [q11EdgeS005G004082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33740594097 : Int) * (33740594097 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1138427690018511245409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G004082E2AtanDown * q11EdgeS005G004082E2AtanDown) = N3.frac (1138427690018511245409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082E2AtanDown ^ 2) = (q11EdgeS005G004082E2AtanDown * q11EdgeS005G004082E2AtanDown) := pow_two q11EdgeS005G004082E2AtanDown
  have hBridge10 : (q11EdgeS005G004082E2AtanDown ^ 2) = N3.frac (1138427690018511245409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1138427690018511245409 : Int) * (1138427690018511245409 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (1296017605400883528700324616626592223577281 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G004082E2AtanP1 * (q11EdgeS005G004082E2AtanDown ^ 2)) = N3.frac (1296017605400883528700324616626592223577281) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1296017605400883528700324616626592223577281 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (1296017605400883528700324616626592223577281 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G004082E2AtanP1 * (q11EdgeS005G004082E2AtanDown ^ 2)) = q11EdgeS005G004082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082E2AtanDown ^ 2) 1 q11EdgeS005G004082E2AtanP1 q11EdgeS005G004082E2AtanP2 q11EdgeS005G004082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5a72217228349a1e : q11EdgeS005G004082E2AtanP3 = N3.frac (1475422328739850259485319534381544581455386235676900044467952929) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G004082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082E2AtanP3_exact : (q11EdgeS005G004082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G004082E2AtanP3 := by
  have hBridge1 : q11EdgeS005G004082E2AtanP3 = N3.frac (1475422328739850259485319534381544581455386235676900044467952929) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5a72217228349a1e
  have hBridge2 : q11EdgeS005G004082E2AtanP2 = N3.frac (1296017605400883528700324616626592223577281) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c09a17aaec6d149f
  have hBridge3 : q11EdgeS005G004082E2AtanDown = N3.frac (33740594097) (549755813888) := by simp only [q11EdgeS005G004082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33740594097 : Int) * (33740594097 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1138427690018511245409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G004082E2AtanDown * q11EdgeS005G004082E2AtanDown) = N3.frac (1138427690018511245409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082E2AtanDown ^ 2) = (q11EdgeS005G004082E2AtanDown * q11EdgeS005G004082E2AtanDown) := pow_two q11EdgeS005G004082E2AtanDown
  have hBridge10 : (q11EdgeS005G004082E2AtanDown ^ 2) = N3.frac (1138427690018511245409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1296017605400883528700324616626592223577281 : Int) * (1138427690018511245409 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (1475422328739850259485319534381544581455386235676900044467952929 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G004082E2AtanP2 * (q11EdgeS005G004082E2AtanDown ^ 2)) = N3.frac (1475422328739850259485319534381544581455386235676900044467952929) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1475422328739850259485319534381544581455386235676900044467952929 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (1475422328739850259485319534381544581455386235676900044467952929 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G004082E2AtanP2 * (q11EdgeS005G004082E2AtanDown ^ 2)) = q11EdgeS005G004082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082E2AtanDown ^ 2) 2 q11EdgeS005G004082E2AtanP2 q11EdgeS005G004082E2AtanP3 q11EdgeS005G004082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d1fde559141a1a53 : q11EdgeS005G004082E2AtanP4 = N3.frac (1679661633509040246660994548309102456431990575127243748978044739945713299504579352961) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G004082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082E2AtanP4_exact : (q11EdgeS005G004082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G004082E2AtanP4 := by
  have hBridge1 : q11EdgeS005G004082E2AtanP4 = N3.frac (1679661633509040246660994548309102456431990575127243748978044739945713299504579352961) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d1fde559141a1a53
  have hBridge2 : q11EdgeS005G004082E2AtanP3 = N3.frac (1475422328739850259485319534381544581455386235676900044467952929) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5a72217228349a1e
  have hBridge3 : q11EdgeS005G004082E2AtanDown = N3.frac (33740594097) (549755813888) := by simp only [q11EdgeS005G004082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33740594097 : Int) * (33740594097 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1138427690018511245409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G004082E2AtanDown * q11EdgeS005G004082E2AtanDown) = N3.frac (1138427690018511245409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082E2AtanDown ^ 2) = (q11EdgeS005G004082E2AtanDown * q11EdgeS005G004082E2AtanDown) := pow_two q11EdgeS005G004082E2AtanDown
  have hBridge10 : (q11EdgeS005G004082E2AtanDown ^ 2) = N3.frac (1138427690018511245409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1475422328739850259485319534381544581455386235676900044467952929 : Int) * (1138427690018511245409 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (1679661633509040246660994548309102456431990575127243748978044739945713299504579352961 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G004082E2AtanP3 * (q11EdgeS005G004082E2AtanDown ^ 2)) = N3.frac (1679661633509040246660994548309102456431990575127243748978044739945713299504579352961) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1679661633509040246660994548309102456431990575127243748978044739945713299504579352961 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (1679661633509040246660994548309102456431990575127243748978044739945713299504579352961 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G004082E2AtanP3 * (q11EdgeS005G004082E2AtanDown ^ 2)) = q11EdgeS005G004082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082E2AtanDown ^ 2) 3 q11EdgeS005G004082E2AtanP3 q11EdgeS005G004082E2AtanP4 q11EdgeS005G004082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6c43a68986c020ed : q11EdgeS005G004082E2AtanP5 = N3.frac (1912173313448415910825273898560124478360957574103416865270570794452142896091393101437770276611975501806049) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G004082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082E2AtanP5_exact : (q11EdgeS005G004082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G004082E2AtanP5 := by
  have hBridge1 : q11EdgeS005G004082E2AtanP5 = N3.frac (1912173313448415910825273898560124478360957574103416865270570794452142896091393101437770276611975501806049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6c43a68986c020ed
  have hBridge2 : q11EdgeS005G004082E2AtanP4 = N3.frac (1679661633509040246660994548309102456431990575127243748978044739945713299504579352961) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d1fde559141a1a53
  have hBridge3 : q11EdgeS005G004082E2AtanDown = N3.frac (33740594097) (549755813888) := by simp only [q11EdgeS005G004082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33740594097 : Int) * (33740594097 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1138427690018511245409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G004082E2AtanDown * q11EdgeS005G004082E2AtanDown) = N3.frac (1138427690018511245409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082E2AtanDown ^ 2) = (q11EdgeS005G004082E2AtanDown * q11EdgeS005G004082E2AtanDown) := pow_two q11EdgeS005G004082E2AtanDown
  have hBridge10 : (q11EdgeS005G004082E2AtanDown ^ 2) = N3.frac (1138427690018511245409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1679661633509040246660994548309102456431990575127243748978044739945713299504579352961 : Int) * (1138427690018511245409 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (1912173313448415910825273898560124478360957574103416865270570794452142896091393101437770276611975501806049 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G004082E2AtanP4 * (q11EdgeS005G004082E2AtanDown ^ 2)) = N3.frac (1912173313448415910825273898560124478360957574103416865270570794452142896091393101437770276611975501806049) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1912173313448415910825273898560124478360957574103416865270570794452142896091393101437770276611975501806049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (1912173313448415910825273898560124478360957574103416865270570794452142896091393101437770276611975501806049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G004082E2AtanP4 * (q11EdgeS005G004082E2AtanDown ^ 2)) = q11EdgeS005G004082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082E2AtanDown ^ 2) 4 q11EdgeS005G004082E2AtanP4 q11EdgeS005G004082E2AtanP5 q11EdgeS005G004082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_08bec15e37c9e329 : q11EdgeS005G004082E2AtanP6 = N3.frac (2176871048144122768989846864942683740868808553235084478775482787248070877908846390207220259347436493189781282679037695759679041) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G004082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082E2AtanP6_exact : (q11EdgeS005G004082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G004082E2AtanP6 := by
  have hBridge1 : q11EdgeS005G004082E2AtanP6 = N3.frac (2176871048144122768989846864942683740868808553235084478775482787248070877908846390207220259347436493189781282679037695759679041) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_08bec15e37c9e329
  have hBridge2 : q11EdgeS005G004082E2AtanP5 = N3.frac (1912173313448415910825273898560124478360957574103416865270570794452142896091393101437770276611975501806049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6c43a68986c020ed
  have hBridge3 : q11EdgeS005G004082E2AtanDown = N3.frac (33740594097) (549755813888) := by simp only [q11EdgeS005G004082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33740594097 : Int) * (33740594097 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1138427690018511245409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G004082E2AtanDown * q11EdgeS005G004082E2AtanDown) = N3.frac (1138427690018511245409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082E2AtanDown ^ 2) = (q11EdgeS005G004082E2AtanDown * q11EdgeS005G004082E2AtanDown) := pow_two q11EdgeS005G004082E2AtanDown
  have hBridge10 : (q11EdgeS005G004082E2AtanDown ^ 2) = N3.frac (1138427690018511245409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1912173313448415910825273898560124478360957574103416865270570794452142896091393101437770276611975501806049 : Int) * (1138427690018511245409 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (2176871048144122768989846864942683740868808553235084478775482787248070877908846390207220259347436493189781282679037695759679041 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G004082E2AtanP5 * (q11EdgeS005G004082E2AtanDown ^ 2)) = N3.frac (2176871048144122768989846864942683740868808553235084478775482787248070877908846390207220259347436493189781282679037695759679041) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2176871048144122768989846864942683740868808553235084478775482787248070877908846390207220259347436493189781282679037695759679041 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (2176871048144122768989846864942683740868808553235084478775482787248070877908846390207220259347436493189781282679037695759679041 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G004082E2AtanP5 * (q11EdgeS005G004082E2AtanDown ^ 2)) = q11EdgeS005G004082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082E2AtanDown ^ 2) 5 q11EdgeS005G004082E2AtanP5 q11EdgeS005G004082E2AtanP6 q11EdgeS005G004082E2AtanP5_exact hBridge19
def q11EdgeS005G004082E2AtanSeries : QI := ⟨((18363367858865166595077897243416065977667275996088997861585081742401562351847354592989140442558441453256953776529238882203508371384526709517998914076858681 : Rat) / (715 * 2 ^ 507)), ((18363367859137641741534064335997243060722512336921486990169132557149776599855583358126299578383527447182929237057384002933616398897503407655286997138089671 : Rat) / (715 * 2 ^ 507))⟩
def q11EdgeS005G004082E2AtanShifted : QI := ⟨((14997791960464529267800025141990996263947610748377762567757068173932935871399450327053746875855839328160373514416489369538874503951012158370147543757891321546062228568553 : Rat) / (68187713623046875 * 2 ^ 507)), ((2999558392098102904546404637029635257180216643196025059232316457181951469048065945673988612019465782219692430914033116163797490985750126754520606132794512271634637845611 : Rat) / (13637542724609375 * 2 ^ 507))⟩
def q11EdgeS005G004082E2AtanPositive : QI := ⟨((14997791960464529267800025141990996263947610748377762567757068173932935871399450327053746875855839328160373514416489369538874503951012158370147543757891321546062228568553 : Rat) / (68187713623046875 * 2 ^ 507)), ((2999558392098102904546404637029635257180216643196025059232316457181951469048065945673988612019465782219692430914033116163797490985750126754520606132794512271634637845611 : Rat) / (13637542724609375 * 2 ^ 507))⟩
def q11EdgeS005G004082E2AtanValue : QI := ⟨((-577182588399 : Rat) / 1099511627776), ((-577182588397 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_69476d996d2b9e59 : q11EdgeS005G004082E2AtanSeries.lo = N3.frac (18363367858865166595077897243416065977667275996088997861585081742401562351847354592989140442558441453256953776529238882203508371384526709517998914076858681) (((715 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G004082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ef394d1d5b3905f2 : q11EdgeS005G004082E2AtanSeries.hi = N3.frac (18363367859137641741534064335997243060722512336921486990169132557149776599855583358126299578383527447182929237057384002933616398897503407655286997138089671) (((715 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G004082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082E2AtanSeries_exact : atser q11EdgeS005G004082E2AtanRatio = q11EdgeS005G004082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G004082E2AtanRatio q11EdgeS005G004082E2AtanDown q11EdgeS005G004082E2AtanUp q11EdgeS005G004082E2AtanH0 q11EdgeS005G004082E2AtanP6 q11EdgeS005G004082E2AtanSeries
    q11EdgeS005G004082E2AtanDown_exact q11EdgeS005G004082E2AtanUp_exact q11EdgeS005G004082E2AtanH0_exact q11EdgeS005G004082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G004082E2AtanDown = N3.frac (33740594097) (549755813888) := by simp only [q11EdgeS005G004082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G004082E2AtanUp = N3.frac (67481188195) (1099511627776) := by simp only [q11EdgeS005G004082E2AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G004082E2AtanH0 = N3.frac (138521311522246454304689060585492296875652686114281293523690393816725264646034793407532416730035097888206365165354131099) (((55 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e839e419281d36ad
  have hBridge7 : q11EdgeS005G004082E2AtanP6 = N3.frac (2176871048144122768989846864942683740868808553235084478775482787248070877908846390207220259347436493189781282679037695759679041) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_08bec15e37c9e329
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 549755813888 ≤ (33740594097 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G004082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (33740594097 : Int) * (138521311522246454304689060585492296875652686114281293523690393816725264646034793407532416730035097888206365165354131099 : Int) * (((55 * 2 ^ 429 : Nat) : Int) : Int) = (4673791345856206800291971957011336755801618564129713279662952431268205764186764344902802775257566266409632850415974024673483522603 : Int) * 549755813888 * ((55 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G004082E2AtanDown * q11EdgeS005G004082E2AtanH0) = N3.frac (4673791345856206800291971957011336755801618564129713279662952431268205764186764344902802775257566266409632850415974024673483522603) (((55 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (33740594097 : Int) * (2176871048144122768989846864942683740868808553235084478775482787248070877908846390207220259347436493189781282679037695759679041 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (73448922436941791504622121784219071270495999522706801617868376319747367137808830217505494489316924814201515047081427623189508581379220977 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G004082E2AtanDown * q11EdgeS005G004082E2AtanP6) = N3.frac (73448922436941791504622121784219071270495999522706801617868376319747367137808830217505494489316924814201515047081427623189508581379220977) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (73448922436941791504622121784219071270495999522706801617868376319747367137808830217505494489316924814201515047081427623189508581379220977 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (73448922436941791504622121784219071270495999522706801617868376319747367137808830217505494489316924814201515047081427623189508581379220977 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G004082E2AtanDown * q11EdgeS005G004082E2AtanP6) / (13 : Rat)) = N3.frac (73448922436941791504622121784219071270495999522706801617868376319747367137808830217505494489316924814201515047081427623189508581379220977) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((55 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : ((4673791345856206800291971957011336755801618564129713279662952431268205764186764344902802775257566266409632850415974024673483522603 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (73448922436941791504622121784219071270495999522706801617868376319747367137808830217505494489316924814201515047081427623189508581379220977 : Int) * ((55 * 2 ^ 429 : Nat) : Int)) * (((715 * 2 ^ 507 : Nat) : Int) : Int) = (18363367858865166595077897243416065977667275996088997861585081742401562351847354592989140442558441453256953776529238882203508371384526709517998914076858681 : Int) * ((55 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G004082E2AtanDown * q11EdgeS005G004082E2AtanH0) - ((q11EdgeS005G004082E2AtanDown * q11EdgeS005G004082E2AtanP6) / (13 : Rat))) = N3.frac (18363367858865166595077897243416065977667275996088997861585081742401562351847354592989140442558441453256953776529238882203508371384526709517998914076858681) (((715 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((55 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt37 : ((4673791345856206800291971957011336755801618564129713279662952431268205764186764344902802775257566266409632850415974024673483522603 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (73448922436941791504622121784219071270495999522706801617868376319747367137808830217505494489316924814201515047081427623189508581379220977 : Int) * ((55 * 2 ^ 429 : Nat) : Int)) * (((715 * 2 ^ 507 : Nat) : Int) : Int) = (18363367858865174674459365307013131486100672260186837616145029240149740317368749765199525601529765378861347601390968444370163550341565260363942865791166151 : Int) * ((55 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G004082E2AtanDown * q11EdgeS005G004082E2AtanH0) + ((q11EdgeS005G004082E2AtanDown * q11EdgeS005G004082E2AtanP6) / (13 : Rat))) = N3.frac (18363367858865174674459365307013131486100672260186837616145029240149740317368749765199525601529765378861347601390968444370163550341565260363942865791166151) (((715 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((67481188195 : Int) * 549755813888 - (33740594097 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge43 : (q11EdgeS005G004082E2AtanUp - q11EdgeS005G004082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt47 : ((18363367858865174674459365307013131486100672260186837616145029240149740317368749765199525601529765378861347601390968444370163550341565260363942865791166151 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 507 : Nat) : Int)) * (((715 * 2 ^ 507 : Nat) : Int) : Int) = (18363367859137641741534064335997243060722512336921486990169132557149776599855583358126299578383527447182929237057384002933616398897503407655286997138089671 : Int) * ((715 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G004082E2AtanDown * q11EdgeS005G004082E2AtanH0) + ((q11EdgeS005G004082E2AtanDown * q11EdgeS005G004082E2AtanP6) / (13 : Rat))) + (q11EdgeS005G004082E2AtanUp - q11EdgeS005G004082E2AtanDown)) = N3.frac (18363367859137641741534064335997243060722512336921486990169132557149776599855583358126299578383527447182929237057384002933616398897503407655286997138089671) (((715 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G004082E2AtanSeries.lo = N3.frac (18363367858865166595077897243416065977667275996088997861585081742401562351847354592989140442558441453256953776529238882203508371384526709517998914076858681) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_69476d996d2b9e59
  have hBridge52 : q11EdgeS005G004082E2AtanSeries.hi = N3.frac (18363367859137641741534064335997243060722512336921486990169132557149776599855583358126299578383527447182929237057384002933616398897503407655286997138089671) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ef394d1d5b3905f2
  have hInt53 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt54 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (18363367858865166595077897243416065977667275996088997861585081742401562351847354592989140442558441453256953776529238882203508371384526709517998914076858681 : Int) * ((715 * 2 ^ 507 : Nat) : Int) = (18363367858865166595077897243416065977667275996088997861585081742401562351847354592989140442558441453256953776529238882203508371384526709517998914076858681 : Int) * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G004082E2AtanDown * q11EdgeS005G004082E2AtanH0) - ((q11EdgeS005G004082E2AtanDown * q11EdgeS005G004082E2AtanP6) / (13 : Rat))) = q11EdgeS005G004082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt58 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (18363367859137641741534064335997243060722512336921486990169132557149776599855583358126299578383527447182929237057384002933616398897503407655286997138089671 : Int) * ((715 * 2 ^ 507 : Nat) : Int) = (18363367859137641741534064335997243060722512336921486990169132557149776599855583358126299578383527447182929237057384002933616398897503407655286997138089671 : Int) * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G004082E2AtanDown * q11EdgeS005G004082E2AtanH0) + ((q11EdgeS005G004082E2AtanDown * q11EdgeS005G004082E2AtanP6) / (13 : Rat))) + (q11EdgeS005G004082E2AtanUp - q11EdgeS005G004082E2AtanDown)) = q11EdgeS005G004082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_d4df291ab6db6557 : q11EdgeS005G004082E2AtanShifted.lo = N3.frac (14997791960464529267800025141990996263947610748377762567757068173932935871399450327053746875855839328160373514416489369538874503951012158370147543757891321546062228568553) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G004082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cf65934dc596f49d : q11EdgeS005G004082E2AtanShifted.hi = N3.frac (2999558392098102904546404637029635257180216643196025059232316457181951469048065945673988612019465782219692430914033116163797490985750126754520606132794512271634637845611) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G004082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082E2AtanShifted_exact : atanS q11EdgeS005G004082E2AtanReduced = q11EdgeS005G004082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G004082E2AtanReduced q11EdgeS005G004082E2AtanRatio q11EdgeS005G004082E2AtanIndex q11EdgeS005G004082E2AtanSeries q11EdgeS005G004082E2AtanShifted
    q11EdgeS005G004082E2AtanIndex_exact q11EdgeS005G004082E2AtanRatio_exact q11EdgeS005G004082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G004082E2AtanSeries.lo = N3.frac (18363367858865166595077897243416065977667275996088997861585081742401562351847354592989140442558441453256953776529238882203508371384526709517998914076858681) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_69476d996d2b9e59
  have hBridge9 : q11EdgeS005G004082E2AtanSeries.hi = N3.frac (18363367859137641741534064335997243060722512336921486990169132557149776599855583358126299578383527447182929237057384002933616398897503407655286997138089671) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ef394d1d5b3905f2
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt12 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt13 : ((463647609000806116214 : Int) * ((715 * 2 ^ 507 : Nat) : Int) + (18363367858865166595077897243416065977667275996088997861585081742401562351847354592989140442558441453256953776529238882203508371384526709517998914076858681 : Int) * 1000000000000000000000) * (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) = (14997791960464529267800025141990996263947610748377762567757068173932935871399450327053746875855839328160373514416489369538874503951012158370147543757891321546062228568553 : Int) * 1000000000000000000000 * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G004082E2AtanSeries.lo) = N3.frac (14997791960464529267800025141990996263947610748377762567757068173932935871399450327053746875855839328160373514416489369538874503951012158370147543757891321546062228568553) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt17 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt18 : ((463647609000806116215 : Int) * ((715 * 2 ^ 507 : Nat) : Int) + (18363367859137641741534064335997243060722512336921486990169132557149776599855583358126299578383527447182929237057384002933616398897503407655286997138089671 : Int) * 1000000000000000000000) * (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) = (2999558392098102904546404637029635257180216643196025059232316457181951469048065945673988612019465782219692430914033116163797490985750126754520606132794512271634637845611 : Int) * 1000000000000000000000 * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G004082E2AtanSeries.hi) = N3.frac (2999558392098102904546404637029635257180216643196025059232316457181951469048065945673988612019465782219692430914033116163797490985750126754520606132794512271634637845611) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G004082E2AtanShifted.lo = N3.frac (14997791960464529267800025141990996263947610748377762567757068173932935871399450327053746875855839328160373514416489369538874503951012158370147543757891321546062228568553) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d4df291ab6db6557
  have hBridge21 : q11EdgeS005G004082E2AtanShifted.hi = N3.frac (2999558392098102904546404637029635257180216643196025059232316457181951469048065945673988612019465782219692430914033116163797490985750126754520606132794512271634637845611) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cf65934dc596f49d
  have hInt22 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt23 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt24 : (14997791960464529267800025141990996263947610748377762567757068173932935871399450327053746875855839328160373514416489369538874503951012158370147543757891321546062228568553 : Int) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) = (14997791960464529267800025141990996263947610748377762567757068173932935871399450327053746875855839328160373514416489369538874503951012158370147543757891321546062228568553 : Int) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G004082E2AtanSeries.lo) = q11EdgeS005G004082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt27 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt28 : (2999558392098102904546404637029635257180216643196025059232316457181951469048065945673988612019465782219692430914033116163797490985750126754520606132794512271634637845611 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) = (2999558392098102904546404637029635257180216643196025059232316457181951469048065945673988612019465782219692430914033116163797490985750126754520606132794512271634637845611 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G004082E2AtanSeries.hi) = q11EdgeS005G004082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G004082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_b59832a6baede252 : q11EdgeS005G004082E2AtanPositive.lo = N3.frac (14997791960464529267800025141990996263947610748377762567757068173932935871399450327053746875855839328160373514416489369538874503951012158370147543757891321546062228568553) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G004082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_363eb2a8a4e94063 : q11EdgeS005G004082E2AtanPositive.hi = N3.frac (2999558392098102904546404637029635257180216643196025059232316457181951469048065945673988612019465782219692430914033116163797490985750126754520606132794512271634637845611) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G004082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082E2AtanPositive_exact : atanP q11EdgeS005G004082E2AtanMagnitude = q11EdgeS005G004082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G004082E2AtanMagnitude q11EdgeS005G004082E2AtanReduced q11EdgeS005G004082E2AtanShifted q11EdgeS005G004082E2AtanPositive
    q11EdgeS005G004082E2AtanReduced_exact q11EdgeS005G004082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G004082E2AtanMagnitude = N3.frac (348730082429310364591) (602145398237500000000) := by simp only [q11EdgeS005G004082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (602145398237500000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (348730082429310364591 : Int) * 1 ≤ (1 : Int) * 602145398237500000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G004082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G004082E2AtanShifted.lo = N3.frac (14997791960464529267800025141990996263947610748377762567757068173932935871399450327053746875855839328160373514416489369538874503951012158370147543757891321546062228568553) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d4df291ab6db6557
  have hBridge10 : q11EdgeS005G004082E2AtanShifted.hi = N3.frac (2999558392098102904546404637029635257180216643196025059232316457181951469048065945673988612019465782219692430914033116163797490985750126754520606132794512271634637845611) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cf65934dc596f49d
  have hBridge11 : q11EdgeS005G004082E2AtanPositive.lo = N3.frac (14997791960464529267800025141990996263947610748377762567757068173932935871399450327053746875855839328160373514416489369538874503951012158370147543757891321546062228568553) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b59832a6baede252
  have hBridge12 : q11EdgeS005G004082E2AtanPositive.hi = N3.frac (2999558392098102904546404637029635257180216643196025059232316457181951469048065945673988612019465782219692430914033116163797490985750126754520606132794512271634637845611) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_363eb2a8a4e94063
  have hInt13 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt14 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt15 : (14997791960464529267800025141990996263947610748377762567757068173932935871399450327053746875855839328160373514416489369538874503951012158370147543757891321546062228568553 : Int) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) = (14997791960464529267800025141990996263947610748377762567757068173932935871399450327053746875855839328160373514416489369538874503951012158370147543757891321546062228568553 : Int) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G004082E2AtanShifted.lo = q11EdgeS005G004082E2AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt18 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt19 : (2999558392098102904546404637029635257180216643196025059232316457181951469048065945673988612019465782219692430914033116163797490985750126754520606132794512271634637845611 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) = (2999558392098102904546404637029635257180216643196025059232316457181951469048065945673988612019465782219692430914033116163797490985750126754520606132794512271634637845611 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G004082E2AtanShifted.hi = q11EdgeS005G004082E2AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G004082E2AtanValue_exact : atanI q11EdgeS005G004082E2AtanArgument = q11EdgeS005G004082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G004082E2AtanArgument q11EdgeS005G004082E2AtanMagnitude q11EdgeS005G004082E2AtanPositive q11EdgeS005G004082E2AtanValue
    q11EdgeS005G004082E2AtanMagnitude_exact q11EdgeS005G004082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G004082E2AtanArgument = N3.frac (-348730082429310364591) (602145398237500000000) := by simp only [q11EdgeS005G004082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (602145398237500000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-348730082429310364591 : Int) * 1 < (0 : Int) * 602145398237500000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G004082E2AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G004082E2AtanPositive.lo = N3.frac (14997791960464529267800025141990996263947610748377762567757068173932935871399450327053746875855839328160373514416489369538874503951012158370147543757891321546062228568553) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b59832a6baede252
  have hBridge10 : q11EdgeS005G004082E2AtanPositive.hi = N3.frac (2999558392098102904546404637029635257180216643196025059232316457181951469048065945673988612019465782219692430914033116163797490985750126754520606132794512271634637845611) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_363eb2a8a4e94063
  have hBridge11 : (-q11EdgeS005G004082E2AtanPositive.hi) = N3.frac (-2999558392098102904546404637029635257180216643196025059232316457181951469048065945673988612019465782219692430914033116163797490985750126754520606132794512271634637845611) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (2999558392098102904546404637029635257180216643196025059232316457181951469048065945673988612019465782219692430914033116163797490985750126754520606132794512271634637845611) (((13637542724609375 * 2 ^ 507 : Nat) : Int)))
  have hInt12 : 0 < ((13637542724609375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt13 : (-577182588399 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) ≤ (-2999558392098102904546404637029635257180216643196025059232316457181951469048065945673988612019465782219692430914033116163797490985750126754520606132794512271634637845611 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 539326070053198139227197706863918367716535080914267036462740880925910404681239162009994074492216470162390837155558587762113314043022578070324353704591870027995612708864 rfl
  have hInt14 : (-2999558392098102904546404637029635257180216643196025059232316457181951469048065945673988612019465782219692430914033116163797490985750126754520606132794512271634637845611 : Int) * 1099511627776 < ((-577182588399 : Int)+1) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5174722476445194041093677862549493238325698959419696158069860017972370026054459829058214216555199233848556377569064094785714660640346699354309184445808129972004387291135 rfl
  have hBridge15 : (rdn (-q11EdgeS005G004082E2AtanPositive.hi)) = N3.frac (-577182588399) 1099511627776 := root129_rdn_cert (-577182588399 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G004082E2AtanPositive.lo) = N3.frac (-14997791960464529267800025141990996263947610748377762567757068173932935871399450327053746875855839328160373514416489369538874503951012158370147543757891321546062228568553) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (14997791960464529267800025141990996263947610748377762567757068173932935871399450327053746875855839328160373514416489369538874503951012158370147543757891321546062228568553) (((68187713623046875 * 2 ^ 507 : Nat) : Int)))
  have hInt17 : 0 < ((68187713623046875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt18 : ((-577182588397 : Int)-1) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) < (-14997791960464529267800025141990996263947610748377762567757068173932935871399450327053746875855839328160373514416489369538874503951012158370147543757891321546062228568553 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2697477566229530414329314847182461997444772614541421855648815795474863222206924262629140128429201196300063967200162952743548525776635618716492096881298103600120565071871 rfl
  have hInt19 : (-14997791960464529267800025141990996263947610748377762567757068173932935871399450327053746875855839328160373514416489369538874503951012158370147543757891321546062228568553 : Int) * 1099511627776 ≤ (-577182588397 : Int) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 25872765166262430487275062999884596032766397587128394117014188699016538931471570692711901326807877323754672106422950459995591347640210768406675593870701896399879434928128 rfl
  have hBridge20 : (rup (-q11EdgeS005G004082E2AtanPositive.lo)) = N3.frac (-577182588397) 1099511627776 := root129_rup_cert (-577182588397 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G004082E2AtanValue.lo = N3.frac (-577182588399) (1099511627776) := by simp only [q11EdgeS005G004082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G004082E2AtanValue.hi = N3.frac (-577182588397) (1099511627776) := by simp only [q11EdgeS005G004082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-577182588399 : Int) * 1099511627776 = (-577182588399 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G004082E2AtanPositive.hi)) = q11EdgeS005G004082E2AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-577182588397 : Int) * 1099511627776 = (-577182588397 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G004082E2AtanPositive.lo)) = q11EdgeS005G004082E2AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G004082E2 : EV := ⟨⟨((-123275827213 : Rat) / 1099511627776), ((-123275827209 : Rat) / 1099511627776)⟩, ⟨((291581722745 : Rat) / 1099511627776), ((145790861373 : Rat) / 549755813888)⟩, ⟨((-577182588399 : Rat) / 1099511627776), ((-577182588397 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G004082E2AtU_exact : edge q11EdgeS005G004082E2U q11EdgeS005G004082Y = q11EdgeS005G004082E2 := by
  refine q11Edge082_exact q11EdgeS005G004082E2U q11EdgeS005G004082Y q11EdgeS005G004082E2LogArgument q11EdgeS005G004082E2AtanArgument q11EdgeS005G004082E2LogValue q11EdgeS005G004082E2AtanValue q11EdgeS005G004082E2
    q11EdgeS005G004082E2LogArgument_exact q11EdgeS005G004082E2AtanArgument_exact q11EdgeS005G004082E2LogValue_exact q11EdgeS005G004082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G004082E2U = N3.frac (-348730082429310364591) (533749224457869205000) := by simp only [q11EdgeS005G004082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G004082Y = N3.frac (120429079647500000) (106749844891573841) := by simp only [q11EdgeS005G004082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (533749224457869205000 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-348730082429310364591 : Int) * 1 < (0 : Int) * 533749224457869205000 := by decide +kernel
  have hBridge19 : q11EdgeS005G004082E2U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (106749844891573841 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 106749844891573841 ≤ (120429079647500000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G004082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G004082E2LogValue.lo = N3.frac (291581722745) (549755813888) := by simp only [q11EdgeS005G004082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G004082E2LogValue.hi = N3.frac (145790861373) (274877906944) := by simp only [q11EdgeS005G004082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (291581722745 : Int) * (1099511627776 : Int) = (291581722745 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082E2LogValue.lo) = N3.frac (291581722745) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (145790861373 : Int) * (549755813888 : Int) = (145790861373 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082E2LogValue.hi) = N3.frac (145790861373) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G004082E2AtanValue.lo = N3.frac (-577182588399) (1099511627776) := by simp only [q11EdgeS005G004082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G004082E2AtanValue.hi = N3.frac (-577182588397) (1099511627776) := by simp only [q11EdgeS005G004082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((145790861373 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-403964952515 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082E2LogValue.hi) - (1 : Rat)) = N3.frac (-403964952515) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (58686347860784936072205303808000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-348730082429310364591 : Int) * (-403964952515 : Int) * (58686347860784936072205303808000 : Int) = (28174946237821679455240130479273 : Int) * 533749224457869205000 * 549755813888 := by decide +kernel
  have hBridge47 : (q11EdgeS005G004082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082E2LogValue.hi) - (1 : Rat))) = N3.frac (28174946237821679455240130479273) (58686347860784936072205303808000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (3667896741299058504512831488 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (120429079647500000 : Int) * (-577182588399 : Int) * (3667896741299058504512831488 : Int) = (-2172173997170418140917265625 : Int) * 106749844891573841 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G004082Y * q11EdgeS005G004082E2AtanValue.lo) = N3.frac (-2172173997170418140917265625) (3667896741299058504512831488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (58686347860784936072205303808000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (3667896741299058504512831488 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (58686347860784936072205303808000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((28174946237821679455240130479273 : Int) * 3667896741299058504512831488 + (-2172173997170418140917265625 : Int) * 58686347860784936072205303808000) * (58686347860784936072205303808000 : Int) = (-6579837716905010799436119520727 : Int) * 58686347860784936072205303808000 * 3667896741299058504512831488 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G004082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G004082Y * q11EdgeS005G004082E2AtanValue.lo)) = N3.frac (-6579837716905010799436119520727) (58686347860784936072205303808000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((291581722745 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-807929905031 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082E2LogValue.lo) - (1 : Rat)) = N3.frac (-807929905031) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (586863478607849360722053038080000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-348730082429310364591 : Int) * (-807929905031 : Int) * (586863478607849360722053038080000 : Int) = (281749462378565524634830615157321 : Int) * 533749224457869205000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G004082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082E2LogValue.lo) - (1 : Rat))) = N3.frac (281749462378565524634830615157321) (586863478607849360722053038080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (3667896741299058504512831488 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (120429079647500000 : Int) * (-577182588397 : Int) * (3667896741299058504512831488 : Int) = (-2172173997162891323439296875 : Int) * 106749844891573841 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G004082Y * q11EdgeS005G004082E2AtanValue.hi) = N3.frac (-2172173997162891323439296875) (3667896741299058504512831488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (586863478607849360722053038080000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (3667896741299058504512831488 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (586863478607849360722053038080000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((281749462378565524634830615157321 : Int) * 3667896741299058504512831488 + (-2172173997162891323439296875 : Int) * 586863478607849360722053038080000) * (586863478607849360722053038080000 : Int) = (-65798377167497087115456884842679 : Int) * 586863478607849360722053038080000 * 3667896741299058504512831488 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G004082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G004082Y * q11EdgeS005G004082E2AtanValue.hi)) = N3.frac (-65798377167497087115456884842679) (586863478607849360722053038080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (58686347860784936072205303808000 : Nat) := by decide +kernel
  have hInt79 : (-123275827213 : Int) * 58686347860784936072205303808000 ≤ (-6579837716905010799436119520727 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-6579837716905010799436119520727 : Int) * 1099511627776 < ((-123275827213 : Int)+1) * 58686347860784936072205303808000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G004082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G004082Y * q11EdgeS005G004082E2AtanValue.lo))) = N3.frac (-123275827213) 1099511627776 := root129_rdn_cert (-123275827213 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (586863478607849360722053038080000 : Nat) := by decide +kernel
  have hInt83 : ((-123275827209 : Int)-1) * 586863478607849360722053038080000 < (-65798377167497087115456884842679 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-65798377167497087115456884842679 : Int) * 1099511627776 ≤ (-123275827209 : Int) * 586863478607849360722053038080000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G004082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G004082Y * q11EdgeS005G004082E2AtanValue.hi))) = N3.frac (-123275827209) 1099511627776 := root129_rup_cert (-123275827209 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G004082E2.g.lo = N3.frac (-123275827213) (1099511627776) := by simp only [q11EdgeS005G004082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-123275827213 : Int) * 1099511627776 = (-123275827213 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G004082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G004082Y * q11EdgeS005G004082E2AtanValue.lo))) = q11EdgeS005G004082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G004082E2.g.hi = N3.frac (-123275827209) (1099511627776) := by simp only [q11EdgeS005G004082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-123275827209 : Int) * 1099511627776 = (-123275827209 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G004082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G004082Y * q11EdgeS005G004082E2AtanValue.hi))) = q11EdgeS005G004082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G004082E2.l.lo = N3.frac (291581722745) (1099511627776) := by simp only [q11EdgeS005G004082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (291581722745 : Int) * 1099511627776 = (291581722745 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082E2LogValue.lo) = q11EdgeS005G004082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G004082E2.l.hi = N3.frac (145790861373) (549755813888) := by simp only [q11EdgeS005G004082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (145790861373 : Int) * 549755813888 = (145790861373 : Int) * 549755813888 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082E2LogValue.hi) = q11EdgeS005G004082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G004082E2.a.lo = N3.frac (-577182588399) (1099511627776) := by simp only [q11EdgeS005G004082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-577182588399 : Int) * 1099511627776 = (-577182588399 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G004082E2AtanValue.lo = q11EdgeS005G004082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G004082E2.a.hi = N3.frac (-577182588397) (1099511627776) := by simp only [q11EdgeS005G004082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-577182588397 : Int) * 1099511627776 = (-577182588397 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G004082E2AtanValue.hi = q11EdgeS005G004082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G004082E2_exact : edge (q11EdgeS005G004082X - 2) q11EdgeS005G004082Y = q11EdgeS005G004082E2 := by
  rw [q11EdgeS005G004082E2U_exact]
  exact q11EdgeS005G004082E2AtU_exact

end Li2Lean.P0.Q11Data
end
