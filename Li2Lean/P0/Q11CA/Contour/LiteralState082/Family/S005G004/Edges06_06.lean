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

def q11EdgeS005G004082P06U : Rat := ((185019142028558840409 : Rat) / 533749224457869205000)
def q11EdgeS005G004082P06LogArgument : Rat := ((396811163535581496405198075521506731287281 : Rat) / 284888234609376841934138048887332025000000)
def q11EdgeS005G004082P06AtanArgument : Rat := ((185019142028558840409 : Rat) / 602145398237500000000)
theorem q11EdgeS005G004082P06U_exact : q11EdgeS005G004082X - pinnedEdge 6 = q11EdgeS005G004082P06U := by
  have hBridge1 : q11EdgeS005G004082X = N3.frac (718768366486428045409) (533749224457869205000) := by simp only [q11EdgeS005G004082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((718768366486428045409 : Int) * 32 - (32 : Int) * 533749224457869205000) * (533749224457869205000 : Int) = (185019142028558840409 : Int) * 533749224457869205000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G004082X - pinnedEdge 6) = N3.frac (185019142028558840409) (533749224457869205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G004082P06U = N3.frac (185019142028558840409) (533749224457869205000) := by simp only [q11EdgeS005G004082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (185019142028558840409 : Int) * 533749224457869205000 = (185019142028558840409 : Int) * 533749224457869205000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G004082X - pinnedEdge 6) = q11EdgeS005G004082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G004082P06LogArgument_exact : q11EdgeS005G004082P06U ^ 2 + q11EdgeS005G004082Y ^ 2 = q11EdgeS005G004082P06LogArgument := by
  have hBridge1 : q11EdgeS005G004082P06U = N3.frac (185019142028558840409) (533749224457869205000) := by simp only [q11EdgeS005G004082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (284888234609376841934138048887332025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (185019142028558840409 : Int) * (185019142028558840409 : Int) * (284888234609376841934138048887332025000000 : Int) = (34232082916984028298791825521506731287281 : Int) * 533749224457869205000 * 533749224457869205000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082P06U * q11EdgeS005G004082P06U) = N3.frac (34232082916984028298791825521506731287281) (284888234609376841934138048887332025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P06U ^ 2) = (q11EdgeS005G004082P06U * q11EdgeS005G004082P06U) := pow_two q11EdgeS005G004082P06U
  have hBridge8 : (q11EdgeS005G004082P06U ^ 2) = N3.frac (34232082916984028298791825521506731287281) (284888234609376841934138048887332025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((34232082916984028298791825521506731287281 : Int) * 11395529384375073677365521955493281 + (14503163224743898724256250000000000 : Int) * 284888234609376841934138048887332025000000) * (284888234609376841934138048887332025000000 : Int) = (396811163535581496405198075521506731287281 : Int) * 284888234609376841934138048887332025000000 * 11395529384375073677365521955493281 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G004082P06U ^ 2) + (q11EdgeS005G004082Y ^ 2)) = N3.frac (396811163535581496405198075521506731287281) (284888234609376841934138048887332025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G004082P06LogArgument = N3.frac (396811163535581496405198075521506731287281) (284888234609376841934138048887332025000000) := by simp only [q11EdgeS005G004082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (284888234609376841934138048887332025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (284888234609376841934138048887332025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (396811163535581496405198075521506731287281 : Int) * 284888234609376841934138048887332025000000 = (396811163535581496405198075521506731287281 : Int) * 284888234609376841934138048887332025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G004082P06U ^ 2) + (q11EdgeS005G004082Y ^ 2)) = q11EdgeS005G004082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G004082P06AtanArgument_exact : q11EdgeS005G004082P06U / q11EdgeS005G004082Y = q11EdgeS005G004082P06AtanArgument := by
  have hBridge1 : q11EdgeS005G004082P06U = N3.frac (185019142028558840409) (533749224457869205000) := by simp only [q11EdgeS005G004082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082Y = N3.frac (120429079647500000) (106749844891573841) := by simp only [q11EdgeS005G004082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (120429079647500000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (185019142028558840409 : Int) * 106749844891573841 * (602145398237500000000 : Int) = (185019142028558840409 : Int) * 533749224457869205000 * (120429079647500000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082P06U / q11EdgeS005G004082Y) = N3.frac (185019142028558840409) (602145398237500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G004082P06AtanArgument = N3.frac (185019142028558840409) (602145398237500000000) := by simp only [q11EdgeS005G004082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (185019142028558840409 : Int) * 602145398237500000000 = (185019142028558840409 : Int) * 602145398237500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G004082P06U / q11EdgeS005G004082Y) = q11EdgeS005G004082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G004082P06LogK : Int := 1
def q11EdgeS005G004082P06LogDown : Rat := ((765736235013 : Rat) / 1099511627776)
def q11EdgeS005G004082P06LogUp : Rat := ((382868117507 : Rat) / 549755813888)
def q11EdgeS005G004082P06LogY : Rat := ((-333775392763 : Rat) / 1865247862789)
theorem q11EdgeS005G004082P06LogK_exact : logRed q11EdgeS005G004082P06LogArgument = q11EdgeS005G004082P06LogK := by
  have hBridge1 : q11EdgeS005G004082P06LogArgument = N3.frac (396811163535581496405198075521506731287281) (284888234609376841934138048887332025000000) := by simp only [q11EdgeS005G004082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (284888234609376841934138048887332025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-49609343017304451877354328735218761080879 : Int) * 396811163535581496405198075521506731287281 + (69099172003098308468244188524161278610345 : Int) * 284888234609376841934138048887332025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G004082P06LogArgument.num = (396811163535581496405198075521506731287281 : Int) ∧ q11EdgeS005G004082P06LogArgument.den = (284888234609376841934138048887332025000000 : Nat) := N3.canonical hInt2 (-49609343017304451877354328735218761080879) (69099172003098308468244188524161278610345) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 396811163535581496405198075521506731287281 := by decide +kernel
  have hInt6 : (396811163535581496405198075521506731287281 : Nat) < 2 ^ (138 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 396811163535581496405198075521506731287281 = 138 := N3.log2 hInt5 hInt6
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
  have hInt21 : (396811163535581496405198075521506731287281 : Int) * 1 * (569776469218753683868276097774664050000000 : Int) = (396811163535581496405198075521506731287281 : Int) * 284888234609376841934138048887332025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G004082P06LogArgument / pow2z (1 : Int)) = N3.frac (396811163535581496405198075521506731287281) (569776469218753683868276097774664050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (396811163535581496405198075521506731287281 : Int) * 3 ≤ (4 : Int) * 569776469218753683868276097774664050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G004082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (569776469218753683868276097774664050000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 569776469218753683868276097774664050000000 ≤ (396811163535581496405198075521506731287281 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G004082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (138 : Int) - 137 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G004082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G004082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 396811163535581496405198075521506731287281 : Int) - (Nat.log2 284888234609376841934138048887332025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G004082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G004082P06LogDown_exact : rdn (q11EdgeS005G004082P06LogArgument / pow2z q11EdgeS005G004082P06LogK) = q11EdgeS005G004082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G004082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G004082P06LogK]
  have hBridge8 : pow2z q11EdgeS005G004082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082P06LogArgument = N3.frac (396811163535581496405198075521506731287281) (284888234609376841934138048887332025000000) := by simp only [q11EdgeS005G004082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (284888234609376841934138048887332025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (569776469218753683868276097774664050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (396811163535581496405198075521506731287281 : Int) * 1 * (569776469218753683868276097774664050000000 : Int) = (396811163535581496405198075521506731287281 : Int) * 284888234609376841934138048887332025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082P06LogArgument / pow2z q11EdgeS005G004082P06LogK) = N3.frac (396811163535581496405198075521506731287281) (569776469218753683868276097774664050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (569776469218753683868276097774664050000000 : Nat) := by decide +kernel
  have hInt17 : (765736235013 : Int) * 569776469218753683868276097774664050000000 ≤ (396811163535581496405198075521506731287281 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (396811163535581496405198075521506731287281 : Int) * 1099511627776 < ((765736235013 : Int)+1) * 569776469218753683868276097774664050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G004082P06LogArgument / pow2z q11EdgeS005G004082P06LogK)) = N3.frac (765736235013) 1099511627776 := root129_rdn_cert (765736235013 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G004082P06LogDown = N3.frac (765736235013) (1099511627776) := by simp only [q11EdgeS005G004082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (765736235013 : Int) * 1099511627776 = (765736235013 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G004082P06LogArgument / pow2z q11EdgeS005G004082P06LogK)) = q11EdgeS005G004082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G004082P06LogUp_exact : rup (q11EdgeS005G004082P06LogArgument / pow2z q11EdgeS005G004082P06LogK) = q11EdgeS005G004082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G004082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G004082P06LogK]
  have hBridge8 : pow2z q11EdgeS005G004082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082P06LogArgument = N3.frac (396811163535581496405198075521506731287281) (284888234609376841934138048887332025000000) := by simp only [q11EdgeS005G004082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (284888234609376841934138048887332025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (569776469218753683868276097774664050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (396811163535581496405198075521506731287281 : Int) * 1 * (569776469218753683868276097774664050000000 : Int) = (396811163535581496405198075521506731287281 : Int) * 284888234609376841934138048887332025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082P06LogArgument / pow2z q11EdgeS005G004082P06LogK) = N3.frac (396811163535581496405198075521506731287281) (569776469218753683868276097774664050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (569776469218753683868276097774664050000000 : Nat) := by decide +kernel
  have hInt17 : ((765736235014 : Int)-1) * 569776469218753683868276097774664050000000 < (396811163535581496405198075521506731287281 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (396811163535581496405198075521506731287281 : Int) * 1099511627776 ≤ (765736235014 : Int) * 569776469218753683868276097774664050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G004082P06LogArgument / pow2z q11EdgeS005G004082P06LogK)) = N3.frac (765736235014) 1099511627776 := root129_rup_cert (765736235014 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G004082P06LogUp = N3.frac (382868117507) (549755813888) := by simp only [q11EdgeS005G004082P06LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (765736235014 : Int) * 549755813888 = (382868117507 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G004082P06LogArgument / pow2z q11EdgeS005G004082P06LogK)) = q11EdgeS005G004082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G004082P06LogY_exact : logCoordinate q11EdgeS005G004082P06LogDown = q11EdgeS005G004082P06LogY := by
  have hBridge1 : q11EdgeS005G004082P06LogDown = N3.frac (765736235013) (1099511627776) := by simp only [q11EdgeS005G004082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((765736235013 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-333775392763 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G004082P06LogDown - (1 : Rat)) = N3.frac (-333775392763) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((765736235013 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1865247862789 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G004082P06LogDown + (1 : Rat)) = N3.frac (1865247862789) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1865247862789 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1865247862789 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-333775392763 : Int) * 1099511627776 * (1865247862789 : Int) = (-333775392763 : Int) * 1099511627776 * (1865247862789 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G004082P06LogDown - (1 : Rat)) / (q11EdgeS005G004082P06LogDown + (1 : Rat))) = N3.frac (-333775392763) (1865247862789) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G004082P06LogDown = ((q11EdgeS005G004082P06LogDown - (1 : Rat)) / (q11EdgeS005G004082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G004082P06LogDown = N3.frac (-333775392763) (1865247862789) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G004082P06LogY = N3.frac (-333775392763) (1865247862789) := by simp only [q11EdgeS005G004082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1865247862789 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1865247862789 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-333775392763 : Int) * 1865247862789 = (-333775392763 : Int) * 1865247862789 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G004082P06LogDown = q11EdgeS005G004082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G004082P06LogH0 : Rat := ((1785541234197152834917205285321644011468597715607364328777484872999663692790114196721138050397421104034433117269117981601829388 : Rat) / 1766317408965198301033258662821930936312865197916315532136570735559686691964399588725435902902670685020473561836721497448422465)
def q11EdgeS005G004082P06LogH1 : Rat := ((172556442389098462375375141917572370427164463003395690004682892028839200494457227029562998456141230467 : Rat) / 507686537602571890865368954695215880216408770976042667014667216093735721010894133205785718745430786665)
def q11EdgeS005G004082P06LogH2 : Rat := ((29869092677495917865329216779805891730144247341360818884308281624673669489248 : Rat) / 145922595313086220468535690203509056382043726685534107137933539175941402246865)
def q11EdgeS005G004082P06LogH3 : Rat := ((1228970676871872752562016707908209364875686252283775 : Rat) / 8388405933889731833638749727454728148342291427056613)
def q11EdgeS005G004082P06LogH4 : Rat := ((39273299601355108094411252 : Rat) / 344435809374254284914993579)
def q11EdgeS005G004082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G004082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G004082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G004082P06LogP1 : Rat := ((111406012814094912774169 : Rat) / 3479149589638932170858521)
def q11EdgeS005G004082P06LogP2 : Rat := ((12411299691134279906066576812837832455593640561 : Rat) / 12104481867084750120690836547553720271778198307441)
def q11EdgeS005G004082P06LogP3 : Rat := ((1382693412430077820294644180108305773789965975287553366581398751468809 : Rat) / 42113303120659803887023287216019929691787511308956452276459895866072554761)
def q11EdgeS005G004082P06LogP4 : Rat := ((154040360023149871794361258738377158270781964575378103531926810067696612746572823625664394721 : Rat) / 146518481270583518287263767588806891837347408651094564794997753562405691489435536278726037155968481)
def q11EdgeS005G004082P06LogP5 : Rat := ((17161022322626828351668856243346474680837879796361169770127637880430266317714479567632551210788775307382738348761849 : Rat) / 509759713987070216748415198505607773827666723785372447947062261344786924087849809155969957547668307365216035162112986276601)
def q11EdgeS005G004082P06LogP6 : Rat := ((1911841072777533281722415744949183933202046666510208832019681855537118843361182593596578941436069590036691059831681452131677935334899878481 : Rat) / 1773530299732574776588367199223467476902966535623668273946226456111096289382908530685784278751252298915149115619341151348216797297290300245343767121)
theorem q11EdgeS005G004082P06LogH6_exact : hsum (q11EdgeS005G004082P06LogY ^ 2) 6 0 = q11EdgeS005G004082P06LogH6 := by
  have hBridge1 : q11EdgeS005G004082P06LogY = N3.frac (-333775392763) (1865247862789) := by simp only [q11EdgeS005G004082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1865247862789 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1865247862789 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3479149589638932170858521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-333775392763 : Int) * (-333775392763 : Int) * (3479149589638932170858521 : Int) = (111406012814094912774169 : Int) * 1865247862789 * 1865247862789 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082P06LogY * q11EdgeS005G004082P06LogY) = N3.frac (111406012814094912774169) (3479149589638932170858521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P06LogY ^ 2) = (q11EdgeS005G004082P06LogY * q11EdgeS005G004082P06LogY) := pow_two q11EdgeS005G004082P06LogY
  have hBridge8 : (q11EdgeS005G004082P06LogY ^ 2) = N3.frac (111406012814094912774169) (3479149589638932170858521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082P06LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G004082P06LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G004082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G004082P06LogH5_exact : hsum (q11EdgeS005G004082P06LogY ^ 2) 5 1 = q11EdgeS005G004082P06LogH5 := by
  have hBridge1 : q11EdgeS005G004082P06LogY = N3.frac (-333775392763) (1865247862789) := by simp only [q11EdgeS005G004082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1865247862789 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1865247862789 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3479149589638932170858521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-333775392763 : Int) * (-333775392763 : Int) * (3479149589638932170858521 : Int) = (111406012814094912774169 : Int) * 1865247862789 * 1865247862789 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082P06LogY * q11EdgeS005G004082P06LogY) = N3.frac (111406012814094912774169) (3479149589638932170858521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P06LogY ^ 2) = (q11EdgeS005G004082P06LogY * q11EdgeS005G004082P06LogY) := pow_two q11EdgeS005G004082P06LogY
  have hBridge8 : (q11EdgeS005G004082P06LogY ^ 2) = N3.frac (111406012814094912774169) (3479149589638932170858521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082P06LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G004082P06LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G004082P06LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G004082P06LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3479149589638932170858521 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (111406012814094912774169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3479149589638932170858521 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G004082P06LogY ^ 2) * q11EdgeS005G004082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G004082P06LogY ^ 2) * q11EdgeS005G004082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G004082P06LogY ^ 2) * q11EdgeS005G004082P06LogH6)) = q11EdgeS005G004082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G004082P06LogY ^ 2) 5 0 q11EdgeS005G004082P06LogH6 q11EdgeS005G004082P06LogH5 q11EdgeS005G004082P06LogH6_exact hBridge32
theorem q11EdgeS005G004082P06LogH4_exact : hsum (q11EdgeS005G004082P06LogY ^ 2) 4 2 = q11EdgeS005G004082P06LogH4 := by
  have hBridge1 : q11EdgeS005G004082P06LogY = N3.frac (-333775392763) (1865247862789) := by simp only [q11EdgeS005G004082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1865247862789 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1865247862789 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3479149589638932170858521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-333775392763 : Int) * (-333775392763 : Int) * (3479149589638932170858521 : Int) = (111406012814094912774169 : Int) * 1865247862789 * 1865247862789 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082P06LogY * q11EdgeS005G004082P06LogY) = N3.frac (111406012814094912774169) (3479149589638932170858521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P06LogY ^ 2) = (q11EdgeS005G004082P06LogY * q11EdgeS005G004082P06LogY) := pow_two q11EdgeS005G004082P06LogY
  have hBridge8 : (q11EdgeS005G004082P06LogY ^ 2) = N3.frac (111406012814094912774169) (3479149589638932170858521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082P06LogH4 = N3.frac (39273299601355108094411252) (344435809374254284914993579) := by simp only [q11EdgeS005G004082P06LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G004082P06LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G004082P06LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3479149589638932170858521 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (38270645486028253879443731 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (111406012814094912774169 : Int) * (1 : Int) * (38270645486028253879443731 : Int) = (111406012814094912774169 : Int) * 3479149589638932170858521 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G004082P06LogY ^ 2) * q11EdgeS005G004082P06LogH5) = N3.frac (111406012814094912774169) (38270645486028253879443731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (38270645486028253879443731 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (344435809374254284914993579 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 38270645486028253879443731 + (111406012814094912774169 : Int) * 9) * (344435809374254284914993579 : Int) = (39273299601355108094411252 : Int) * 9 * 38270645486028253879443731 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G004082P06LogY ^ 2) * q11EdgeS005G004082P06LogH5)) = N3.frac (39273299601355108094411252) (344435809374254284914993579) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (344435809374254284914993579 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (344435809374254284914993579 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (39273299601355108094411252 : Int) * 344435809374254284914993579 = (39273299601355108094411252 : Int) * 344435809374254284914993579 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G004082P06LogY ^ 2) * q11EdgeS005G004082P06LogH5)) = q11EdgeS005G004082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G004082P06LogY ^ 2) 4 1 q11EdgeS005G004082P06LogH5 q11EdgeS005G004082P06LogH4 q11EdgeS005G004082P06LogH5_exact hBridge32
theorem q11EdgeS005G004082P06LogH3_exact : hsum (q11EdgeS005G004082P06LogY ^ 2) 3 3 = q11EdgeS005G004082P06LogH3 := by
  have hBridge1 : q11EdgeS005G004082P06LogY = N3.frac (-333775392763) (1865247862789) := by simp only [q11EdgeS005G004082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1865247862789 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1865247862789 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3479149589638932170858521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-333775392763 : Int) * (-333775392763 : Int) * (3479149589638932170858521 : Int) = (111406012814094912774169 : Int) * 1865247862789 * 1865247862789 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082P06LogY * q11EdgeS005G004082P06LogY) = N3.frac (111406012814094912774169) (3479149589638932170858521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P06LogY ^ 2) = (q11EdgeS005G004082P06LogY * q11EdgeS005G004082P06LogY) := pow_two q11EdgeS005G004082P06LogY
  have hBridge8 : (q11EdgeS005G004082P06LogY ^ 2) = N3.frac (111406012814094912774169) (3479149589638932170858521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082P06LogH3 = N3.frac (1228970676871872752562016707908209364875686252283775) (8388405933889731833638749727454728148342291427056613) := by simp only [q11EdgeS005G004082P06LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G004082P06LogH4 = N3.frac (39273299601355108094411252) (344435809374254284914993579) := by simp only [q11EdgeS005G004082P06LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3479149589638932170858521 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (344435809374254284914993579 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1198343704841390261948392818207818306906041632436659 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (111406012814094912774169 : Int) * (39273299601355108094411252 : Int) * (1198343704841390261948392818207818306906041632436659 : Int) = (4375281718640355801946269957198722567092088549588 : Int) * 3479149589638932170858521 * 344435809374254284914993579 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G004082P06LogY ^ 2) * q11EdgeS005G004082P06LogH4) = N3.frac (4375281718640355801946269957198722567092088549588) (1198343704841390261948392818207818306906041632436659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1198343704841390261948392818207818306906041632436659 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (8388405933889731833638749727454728148342291427056613 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1198343704841390261948392818207818306906041632436659 + (4375281718640355801946269957198722567092088549588 : Int) * 7) * (8388405933889731833638749727454728148342291427056613 : Int) = (1228970676871872752562016707908209364875686252283775 : Int) * 7 * 1198343704841390261948392818207818306906041632436659 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G004082P06LogY ^ 2) * q11EdgeS005G004082P06LogH4)) = N3.frac (1228970676871872752562016707908209364875686252283775) (8388405933889731833638749727454728148342291427056613) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8388405933889731833638749727454728148342291427056613 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8388405933889731833638749727454728148342291427056613 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1228970676871872752562016707908209364875686252283775 : Int) * 8388405933889731833638749727454728148342291427056613 = (1228970676871872752562016707908209364875686252283775 : Int) * 8388405933889731833638749727454728148342291427056613 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G004082P06LogY ^ 2) * q11EdgeS005G004082P06LogH4)) = q11EdgeS005G004082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G004082P06LogY ^ 2) 3 2 q11EdgeS005G004082P06LogH4 q11EdgeS005G004082P06LogH3 q11EdgeS005G004082P06LogH4_exact hBridge32
theorem q11EdgeS005G004082P06LogH2_exact : hsum (q11EdgeS005G004082P06LogY ^ 2) 2 4 = q11EdgeS005G004082P06LogH2 := by
  have hBridge1 : q11EdgeS005G004082P06LogY = N3.frac (-333775392763) (1865247862789) := by simp only [q11EdgeS005G004082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1865247862789 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1865247862789 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3479149589638932170858521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-333775392763 : Int) * (-333775392763 : Int) * (3479149589638932170858521 : Int) = (111406012814094912774169 : Int) * 1865247862789 * 1865247862789 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082P06LogY * q11EdgeS005G004082P06LogY) = N3.frac (111406012814094912774169) (3479149589638932170858521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P06LogY ^ 2) = (q11EdgeS005G004082P06LogY * q11EdgeS005G004082P06LogY) := pow_two q11EdgeS005G004082P06LogY
  have hBridge8 : (q11EdgeS005G004082P06LogY ^ 2) = N3.frac (111406012814094912774169) (3479149589638932170858521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082P06LogH2 = N3.frac (29869092677495917865329216779805891730144247341360818884308281624673669489248) (145922595313086220468535690203509056382043726685534107137933539175941402246865) := by simp only [q11EdgeS005G004082P06LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G004082P06LogH3 = N3.frac (1228970676871872752562016707908209364875686252283775) (8388405933889731833638749727454728148342291427056613) := by simp only [q11EdgeS005G004082P06LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3479149589638932170858521 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (8388405933889731833638749727454728148342291427056613 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (29184519062617244093707138040701811276408745337106821427586707835188280449373 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (111406012814094912774169 : Int) * (1228970676871872752562016707908209364875686252283775 : Int) * (29184519062617244093707138040701811276408745337106821427586707835188280449373 : Int) = (136914722975734754324415747820816090747100400850799491344314757897077807975 : Int) * 3479149589638932170858521 * 8388405933889731833638749727454728148342291427056613 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G004082P06LogY ^ 2) * q11EdgeS005G004082P06LogH3) = N3.frac (136914722975734754324415747820816090747100400850799491344314757897077807975) (29184519062617244093707138040701811276408745337106821427586707835188280449373) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (29184519062617244093707138040701811276408745337106821427586707835188280449373 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (145922595313086220468535690203509056382043726685534107137933539175941402246865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 29184519062617244093707138040701811276408745337106821427586707835188280449373 + (136914722975734754324415747820816090747100400850799491344314757897077807975 : Int) * 5) * (145922595313086220468535690203509056382043726685534107137933539175941402246865 : Int) = (29869092677495917865329216779805891730144247341360818884308281624673669489248 : Int) * 5 * 29184519062617244093707138040701811276408745337106821427586707835188280449373 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G004082P06LogY ^ 2) * q11EdgeS005G004082P06LogH3)) = N3.frac (29869092677495917865329216779805891730144247341360818884308281624673669489248) (145922595313086220468535690203509056382043726685534107137933539175941402246865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (145922595313086220468535690203509056382043726685534107137933539175941402246865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (145922595313086220468535690203509056382043726685534107137933539175941402246865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (29869092677495917865329216779805891730144247341360818884308281624673669489248 : Int) * 145922595313086220468535690203509056382043726685534107137933539175941402246865 = (29869092677495917865329216779805891730144247341360818884308281624673669489248 : Int) * 145922595313086220468535690203509056382043726685534107137933539175941402246865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G004082P06LogY ^ 2) * q11EdgeS005G004082P06LogH3)) = q11EdgeS005G004082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G004082P06LogY ^ 2) 2 3 q11EdgeS005G004082P06LogH3 q11EdgeS005G004082P06LogH2 q11EdgeS005G004082P06LogH3_exact hBridge32
theorem q11EdgeS005G004082P06LogH1_exact : hsum (q11EdgeS005G004082P06LogY ^ 2) 1 5 = q11EdgeS005G004082P06LogH1 := by
  have hBridge1 : q11EdgeS005G004082P06LogY = N3.frac (-333775392763) (1865247862789) := by simp only [q11EdgeS005G004082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1865247862789 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1865247862789 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3479149589638932170858521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-333775392763 : Int) * (-333775392763 : Int) * (3479149589638932170858521 : Int) = (111406012814094912774169 : Int) * 1865247862789 * 1865247862789 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082P06LogY * q11EdgeS005G004082P06LogY) = N3.frac (111406012814094912774169) (3479149589638932170858521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P06LogY ^ 2) = (q11EdgeS005G004082P06LogY * q11EdgeS005G004082P06LogY) := pow_two q11EdgeS005G004082P06LogY
  have hBridge8 : (q11EdgeS005G004082P06LogY ^ 2) = N3.frac (111406012814094912774169) (3479149589638932170858521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082P06LogH1 = N3.frac (172556442389098462375375141917572370427164463003395690004682892028839200494457227029562998456141230467) (507686537602571890865368954695215880216408770976042667014667216093735721010894133205785718745430786665) := by simp only [q11EdgeS005G004082P06LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G004082P06LogH2 = N3.frac (29869092677495917865329216779805891730144247341360818884308281624673669489248) (145922595313086220468535690203509056382043726685534107137933539175941402246865) := by simp only [q11EdgeS005G004082P06LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3479149589638932170858521 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (145922595313086220468535690203509056382043726685534107137933539175941402246865 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (507686537602571890865368954695215880216408770976042667014667216093735721010894133205785718745430786665 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (111406012814094912774169 : Int) * (29869092677495917865329216779805891730144247341360818884308281624673669489248 : Int) * (507686537602571890865368954695215880216408770976042667014667216093735721010894133205785718745430786665 : Int) = (3327596521574498753585490352500410355028206011381467666460486664260626824159182627634425540997634912 : Int) * 3479149589638932170858521 * 145922595313086220468535690203509056382043726685534107137933539175941402246865 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G004082P06LogY ^ 2) * q11EdgeS005G004082P06LogH2) = N3.frac (3327596521574498753585490352500410355028206011381467666460486664260626824159182627634425540997634912) (507686537602571890865368954695215880216408770976042667014667216093735721010894133205785718745430786665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (507686537602571890865368954695215880216408770976042667014667216093735721010894133205785718745430786665 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (507686537602571890865368954695215880216408770976042667014667216093735721010894133205785718745430786665 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 507686537602571890865368954695215880216408770976042667014667216093735721010894133205785718745430786665 + (3327596521574498753585490352500410355028206011381467666460486664260626824159182627634425540997634912 : Int) * 3) * (507686537602571890865368954695215880216408770976042667014667216093735721010894133205785718745430786665 : Int) = (172556442389098462375375141917572370427164463003395690004682892028839200494457227029562998456141230467 : Int) * 3 * 507686537602571890865368954695215880216408770976042667014667216093735721010894133205785718745430786665 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G004082P06LogY ^ 2) * q11EdgeS005G004082P06LogH2)) = N3.frac (172556442389098462375375141917572370427164463003395690004682892028839200494457227029562998456141230467) (507686537602571890865368954695215880216408770976042667014667216093735721010894133205785718745430786665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (507686537602571890865368954695215880216408770976042667014667216093735721010894133205785718745430786665 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (507686537602571890865368954695215880216408770976042667014667216093735721010894133205785718745430786665 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (172556442389098462375375141917572370427164463003395690004682892028839200494457227029562998456141230467 : Int) * 507686537602571890865368954695215880216408770976042667014667216093735721010894133205785718745430786665 = (172556442389098462375375141917572370427164463003395690004682892028839200494457227029562998456141230467 : Int) * 507686537602571890865368954695215880216408770976042667014667216093735721010894133205785718745430786665 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G004082P06LogY ^ 2) * q11EdgeS005G004082P06LogH2)) = q11EdgeS005G004082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G004082P06LogY ^ 2) 1 4 q11EdgeS005G004082P06LogH2 q11EdgeS005G004082P06LogH1 q11EdgeS005G004082P06LogH2_exact hBridge32
theorem q11EdgeS005G004082P06LogH0_exact : hsum (q11EdgeS005G004082P06LogY ^ 2) 0 6 = q11EdgeS005G004082P06LogH0 := by
  have hBridge1 : q11EdgeS005G004082P06LogY = N3.frac (-333775392763) (1865247862789) := by simp only [q11EdgeS005G004082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1865247862789 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1865247862789 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3479149589638932170858521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-333775392763 : Int) * (-333775392763 : Int) * (3479149589638932170858521 : Int) = (111406012814094912774169 : Int) * 1865247862789 * 1865247862789 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082P06LogY * q11EdgeS005G004082P06LogY) = N3.frac (111406012814094912774169) (3479149589638932170858521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P06LogY ^ 2) = (q11EdgeS005G004082P06LogY * q11EdgeS005G004082P06LogY) := pow_two q11EdgeS005G004082P06LogY
  have hBridge8 : (q11EdgeS005G004082P06LogY ^ 2) = N3.frac (111406012814094912774169) (3479149589638932170858521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082P06LogH0 = N3.frac (1785541234197152834917205285321644011468597715607364328777484872999663692790114196721138050397421104034433117269117981601829388) (1766317408965198301033258662821930936312865197916315532136570735559686691964399588725435902902670685020473561836721497448422465) := by simp only [q11EdgeS005G004082P06LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G004082P06LogH1 = N3.frac (172556442389098462375375141917572370427164463003395690004682892028839200494457227029562998456141230467) (507686537602571890865368954695215880216408770976042667014667216093735721010894133205785718745430786665) := by simp only [q11EdgeS005G004082P06LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3479149589638932170858521 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (507686537602571890865368954695215880216408770976042667014667216093735721010894133205785718745430786665 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1766317408965198301033258662821930936312865197916315532136570735559686691964399588725435902902670685020473561836721497448422465 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (111406012814094912774169 : Int) * (172556442389098462375375141917572370427164463003395690004682892028839200494457227029562998456141230467 : Int) * (1766317408965198301033258662821930936312865197916315532136570735559686691964399588725435902902670685020473561836721497448422465 : Int) = (19223825231954533883946622499713075155732517691048796640914137439977000825714607995702147494750419013959555432396484153406923 : Int) * 3479149589638932170858521 * 507686537602571890865368954695215880216408770976042667014667216093735721010894133205785718745430786665 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G004082P06LogY ^ 2) * q11EdgeS005G004082P06LogH1) = N3.frac (19223825231954533883946622499713075155732517691048796640914137439977000825714607995702147494750419013959555432396484153406923) (1766317408965198301033258662821930936312865197916315532136570735559686691964399588725435902902670685020473561836721497448422465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1766317408965198301033258662821930936312865197916315532136570735559686691964399588725435902902670685020473561836721497448422465 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1766317408965198301033258662821930936312865197916315532136570735559686691964399588725435902902670685020473561836721497448422465 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1766317408965198301033258662821930936312865197916315532136570735559686691964399588725435902902670685020473561836721497448422465 + (19223825231954533883946622499713075155732517691048796640914137439977000825714607995702147494750419013959555432396484153406923 : Int) * 1) * (1766317408965198301033258662821930936312865197916315532136570735559686691964399588725435902902670685020473561836721497448422465 : Int) = (1785541234197152834917205285321644011468597715607364328777484872999663692790114196721138050397421104034433117269117981601829388 : Int) * 1 * 1766317408965198301033258662821930936312865197916315532136570735559686691964399588725435902902670685020473561836721497448422465 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G004082P06LogY ^ 2) * q11EdgeS005G004082P06LogH1)) = N3.frac (1785541234197152834917205285321644011468597715607364328777484872999663692790114196721138050397421104034433117269117981601829388) (1766317408965198301033258662821930936312865197916315532136570735559686691964399588725435902902670685020473561836721497448422465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1766317408965198301033258662821930936312865197916315532136570735559686691964399588725435902902670685020473561836721497448422465 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1766317408965198301033258662821930936312865197916315532136570735559686691964399588725435902902670685020473561836721497448422465 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1785541234197152834917205285321644011468597715607364328777484872999663692790114196721138050397421104034433117269117981601829388 : Int) * 1766317408965198301033258662821930936312865197916315532136570735559686691964399588725435902902670685020473561836721497448422465 = (1785541234197152834917205285321644011468597715607364328777484872999663692790114196721138050397421104034433117269117981601829388 : Int) * 1766317408965198301033258662821930936312865197916315532136570735559686691964399588725435902902670685020473561836721497448422465 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G004082P06LogY ^ 2) * q11EdgeS005G004082P06LogH1)) = q11EdgeS005G004082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G004082P06LogY ^ 2) 0 5 q11EdgeS005G004082P06LogH1 q11EdgeS005G004082P06LogH0 q11EdgeS005G004082P06LogH1_exact hBridge32
theorem q11EdgeS005G004082P06LogP0_exact : (q11EdgeS005G004082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G004082P06LogP0 := by
  have hBridge1 : q11EdgeS005G004082P06LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G004082P06LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G004082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G004082P06LogP1_exact : (q11EdgeS005G004082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G004082P06LogP1 := by
  have hBridge1 : q11EdgeS005G004082P06LogP1 = N3.frac (111406012814094912774169) (3479149589638932170858521) := by simp only [q11EdgeS005G004082P06LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082P06LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G004082P06LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082P06LogY = N3.frac (-333775392763) (1865247862789) := by simp only [q11EdgeS005G004082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1865247862789 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1865247862789 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3479149589638932170858521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-333775392763 : Int) * (-333775392763 : Int) * (3479149589638932170858521 : Int) = (111406012814094912774169 : Int) * 1865247862789 * 1865247862789 := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082P06LogY * q11EdgeS005G004082P06LogY) = N3.frac (111406012814094912774169) (3479149589638932170858521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P06LogY ^ 2) = (q11EdgeS005G004082P06LogY * q11EdgeS005G004082P06LogY) := pow_two q11EdgeS005G004082P06LogY
  have hBridge10 : (q11EdgeS005G004082P06LogY ^ 2) = N3.frac (111406012814094912774169) (3479149589638932170858521) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3479149589638932170858521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3479149589638932170858521 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (111406012814094912774169 : Int) * (3479149589638932170858521 : Int) = (111406012814094912774169 : Int) * 1 * 3479149589638932170858521 := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082P06LogP0 * (q11EdgeS005G004082P06LogY ^ 2)) = N3.frac (111406012814094912774169) (3479149589638932170858521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3479149589638932170858521 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3479149589638932170858521 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (111406012814094912774169 : Int) * 3479149589638932170858521 = (111406012814094912774169 : Int) * 3479149589638932170858521 := by decide +kernel
  have hBridge19 : (q11EdgeS005G004082P06LogP0 * (q11EdgeS005G004082P06LogY ^ 2)) = q11EdgeS005G004082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P06LogY ^ 2) 0 q11EdgeS005G004082P06LogP0 q11EdgeS005G004082P06LogP1 q11EdgeS005G004082P06LogP0_exact hBridge19
theorem q11EdgeS005G004082P06LogP2_exact : (q11EdgeS005G004082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G004082P06LogP2 := by
  have hBridge1 : q11EdgeS005G004082P06LogP2 = N3.frac (12411299691134279906066576812837832455593640561) (12104481867084750120690836547553720271778198307441) := by simp only [q11EdgeS005G004082P06LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082P06LogP1 = N3.frac (111406012814094912774169) (3479149589638932170858521) := by simp only [q11EdgeS005G004082P06LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082P06LogY = N3.frac (-333775392763) (1865247862789) := by simp only [q11EdgeS005G004082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1865247862789 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1865247862789 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3479149589638932170858521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-333775392763 : Int) * (-333775392763 : Int) * (3479149589638932170858521 : Int) = (111406012814094912774169 : Int) * 1865247862789 * 1865247862789 := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082P06LogY * q11EdgeS005G004082P06LogY) = N3.frac (111406012814094912774169) (3479149589638932170858521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P06LogY ^ 2) = (q11EdgeS005G004082P06LogY * q11EdgeS005G004082P06LogY) := pow_two q11EdgeS005G004082P06LogY
  have hBridge10 : (q11EdgeS005G004082P06LogY ^ 2) = N3.frac (111406012814094912774169) (3479149589638932170858521) := hBridge9.trans hBridge8
  have hInt11 : (3479149589638932170858521 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3479149589638932170858521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (12104481867084750120690836547553720271778198307441 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (111406012814094912774169 : Int) * (111406012814094912774169 : Int) * (12104481867084750120690836547553720271778198307441 : Int) = (12411299691134279906066576812837832455593640561 : Int) * 3479149589638932170858521 * 3479149589638932170858521 := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082P06LogP1 * (q11EdgeS005G004082P06LogY ^ 2)) = N3.frac (12411299691134279906066576812837832455593640561) (12104481867084750120690836547553720271778198307441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12104481867084750120690836547553720271778198307441 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (12104481867084750120690836547553720271778198307441 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (12411299691134279906066576812837832455593640561 : Int) * 12104481867084750120690836547553720271778198307441 = (12411299691134279906066576812837832455593640561 : Int) * 12104481867084750120690836547553720271778198307441 := by decide +kernel
  have hBridge19 : (q11EdgeS005G004082P06LogP1 * (q11EdgeS005G004082P06LogY ^ 2)) = q11EdgeS005G004082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P06LogY ^ 2) 1 q11EdgeS005G004082P06LogP1 q11EdgeS005G004082P06LogP2 q11EdgeS005G004082P06LogP1_exact hBridge19
theorem q11EdgeS005G004082P06LogP3_exact : (q11EdgeS005G004082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G004082P06LogP3 := by
  have hBridge1 : q11EdgeS005G004082P06LogP3 = N3.frac (1382693412430077820294644180108305773789965975287553366581398751468809) (42113303120659803887023287216019929691787511308956452276459895866072554761) := by simp only [q11EdgeS005G004082P06LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082P06LogP2 = N3.frac (12411299691134279906066576812837832455593640561) (12104481867084750120690836547553720271778198307441) := by simp only [q11EdgeS005G004082P06LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082P06LogY = N3.frac (-333775392763) (1865247862789) := by simp only [q11EdgeS005G004082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1865247862789 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1865247862789 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3479149589638932170858521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-333775392763 : Int) * (-333775392763 : Int) * (3479149589638932170858521 : Int) = (111406012814094912774169 : Int) * 1865247862789 * 1865247862789 := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082P06LogY * q11EdgeS005G004082P06LogY) = N3.frac (111406012814094912774169) (3479149589638932170858521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P06LogY ^ 2) = (q11EdgeS005G004082P06LogY * q11EdgeS005G004082P06LogY) := pow_two q11EdgeS005G004082P06LogY
  have hBridge10 : (q11EdgeS005G004082P06LogY ^ 2) = N3.frac (111406012814094912774169) (3479149589638932170858521) := hBridge9.trans hBridge8
  have hInt11 : (12104481867084750120690836547553720271778198307441 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3479149589638932170858521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (42113303120659803887023287216019929691787511308956452276459895866072554761 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (12411299691134279906066576812837832455593640561 : Int) * (111406012814094912774169 : Int) * (42113303120659803887023287216019929691787511308956452276459895866072554761 : Int) = (1382693412430077820294644180108305773789965975287553366581398751468809 : Int) * 12104481867084750120690836547553720271778198307441 * 3479149589638932170858521 := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082P06LogP2 * (q11EdgeS005G004082P06LogY ^ 2)) = N3.frac (1382693412430077820294644180108305773789965975287553366581398751468809) (42113303120659803887023287216019929691787511308956452276459895866072554761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (42113303120659803887023287216019929691787511308956452276459895866072554761 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (42113303120659803887023287216019929691787511308956452276459895866072554761 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1382693412430077820294644180108305773789965975287553366581398751468809 : Int) * 42113303120659803887023287216019929691787511308956452276459895866072554761 = (1382693412430077820294644180108305773789965975287553366581398751468809 : Int) * 42113303120659803887023287216019929691787511308956452276459895866072554761 := by decide +kernel
  have hBridge19 : (q11EdgeS005G004082P06LogP2 * (q11EdgeS005G004082P06LogY ^ 2)) = q11EdgeS005G004082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P06LogY ^ 2) 2 q11EdgeS005G004082P06LogP2 q11EdgeS005G004082P06LogP3 q11EdgeS005G004082P06LogP2_exact hBridge19
theorem q11EdgeS005G004082P06LogP4_exact : (q11EdgeS005G004082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G004082P06LogP4 := by
  have hBridge1 : q11EdgeS005G004082P06LogP4 = N3.frac (154040360023149871794361258738377158270781964575378103531926810067696612746572823625664394721) (146518481270583518287263767588806891837347408651094564794997753562405691489435536278726037155968481) := by simp only [q11EdgeS005G004082P06LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082P06LogP3 = N3.frac (1382693412430077820294644180108305773789965975287553366581398751468809) (42113303120659803887023287216019929691787511308956452276459895866072554761) := by simp only [q11EdgeS005G004082P06LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082P06LogY = N3.frac (-333775392763) (1865247862789) := by simp only [q11EdgeS005G004082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1865247862789 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1865247862789 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3479149589638932170858521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-333775392763 : Int) * (-333775392763 : Int) * (3479149589638932170858521 : Int) = (111406012814094912774169 : Int) * 1865247862789 * 1865247862789 := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082P06LogY * q11EdgeS005G004082P06LogY) = N3.frac (111406012814094912774169) (3479149589638932170858521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P06LogY ^ 2) = (q11EdgeS005G004082P06LogY * q11EdgeS005G004082P06LogY) := pow_two q11EdgeS005G004082P06LogY
  have hBridge10 : (q11EdgeS005G004082P06LogY ^ 2) = N3.frac (111406012814094912774169) (3479149589638932170858521) := hBridge9.trans hBridge8
  have hInt11 : (42113303120659803887023287216019929691787511308956452276459895866072554761 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3479149589638932170858521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (146518481270583518287263767588806891837347408651094564794997753562405691489435536278726037155968481 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1382693412430077820294644180108305773789965975287553366581398751468809 : Int) * (111406012814094912774169 : Int) * (146518481270583518287263767588806891837347408651094564794997753562405691489435536278726037155968481 : Int) = (154040360023149871794361258738377158270781964575378103531926810067696612746572823625664394721 : Int) * 42113303120659803887023287216019929691787511308956452276459895866072554761 * 3479149589638932170858521 := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082P06LogP3 * (q11EdgeS005G004082P06LogY ^ 2)) = N3.frac (154040360023149871794361258738377158270781964575378103531926810067696612746572823625664394721) (146518481270583518287263767588806891837347408651094564794997753562405691489435536278726037155968481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (146518481270583518287263767588806891837347408651094564794997753562405691489435536278726037155968481 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (146518481270583518287263767588806891837347408651094564794997753562405691489435536278726037155968481 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (154040360023149871794361258738377158270781964575378103531926810067696612746572823625664394721 : Int) * 146518481270583518287263767588806891837347408651094564794997753562405691489435536278726037155968481 = (154040360023149871794361258738377158270781964575378103531926810067696612746572823625664394721 : Int) * 146518481270583518287263767588806891837347408651094564794997753562405691489435536278726037155968481 := by decide +kernel
  have hBridge19 : (q11EdgeS005G004082P06LogP3 * (q11EdgeS005G004082P06LogY ^ 2)) = q11EdgeS005G004082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P06LogY ^ 2) 3 q11EdgeS005G004082P06LogP3 q11EdgeS005G004082P06LogP4 q11EdgeS005G004082P06LogP3_exact hBridge19
theorem q11EdgeS005G004082P06LogP5_exact : (q11EdgeS005G004082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G004082P06LogP5 := by
  have hBridge1 : q11EdgeS005G004082P06LogP5 = N3.frac (17161022322626828351668856243346474680837879796361169770127637880430266317714479567632551210788775307382738348761849) (509759713987070216748415198505607773827666723785372447947062261344786924087849809155969957547668307365216035162112986276601) := by simp only [q11EdgeS005G004082P06LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082P06LogP4 = N3.frac (154040360023149871794361258738377158270781964575378103531926810067696612746572823625664394721) (146518481270583518287263767588806891837347408651094564794997753562405691489435536278726037155968481) := by simp only [q11EdgeS005G004082P06LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082P06LogY = N3.frac (-333775392763) (1865247862789) := by simp only [q11EdgeS005G004082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1865247862789 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1865247862789 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3479149589638932170858521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-333775392763 : Int) * (-333775392763 : Int) * (3479149589638932170858521 : Int) = (111406012814094912774169 : Int) * 1865247862789 * 1865247862789 := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082P06LogY * q11EdgeS005G004082P06LogY) = N3.frac (111406012814094912774169) (3479149589638932170858521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P06LogY ^ 2) = (q11EdgeS005G004082P06LogY * q11EdgeS005G004082P06LogY) := pow_two q11EdgeS005G004082P06LogY
  have hBridge10 : (q11EdgeS005G004082P06LogY ^ 2) = N3.frac (111406012814094912774169) (3479149589638932170858521) := hBridge9.trans hBridge8
  have hInt11 : (146518481270583518287263767588806891837347408651094564794997753562405691489435536278726037155968481 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3479149589638932170858521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (509759713987070216748415198505607773827666723785372447947062261344786924087849809155969957547668307365216035162112986276601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (154040360023149871794361258738377158270781964575378103531926810067696612746572823625664394721 : Int) * (111406012814094912774169 : Int) * (509759713987070216748415198505607773827666723785372447947062261344786924087849809155969957547668307365216035162112986276601 : Int) = (17161022322626828351668856243346474680837879796361169770127637880430266317714479567632551210788775307382738348761849 : Int) * 146518481270583518287263767588806891837347408651094564794997753562405691489435536278726037155968481 * 3479149589638932170858521 := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082P06LogP4 * (q11EdgeS005G004082P06LogY ^ 2)) = N3.frac (17161022322626828351668856243346474680837879796361169770127637880430266317714479567632551210788775307382738348761849) (509759713987070216748415198505607773827666723785372447947062261344786924087849809155969957547668307365216035162112986276601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (509759713987070216748415198505607773827666723785372447947062261344786924087849809155969957547668307365216035162112986276601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (509759713987070216748415198505607773827666723785372447947062261344786924087849809155969957547668307365216035162112986276601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (17161022322626828351668856243346474680837879796361169770127637880430266317714479567632551210788775307382738348761849 : Int) * 509759713987070216748415198505607773827666723785372447947062261344786924087849809155969957547668307365216035162112986276601 = (17161022322626828351668856243346474680837879796361169770127637880430266317714479567632551210788775307382738348761849 : Int) * 509759713987070216748415198505607773827666723785372447947062261344786924087849809155969957547668307365216035162112986276601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G004082P06LogP4 * (q11EdgeS005G004082P06LogY ^ 2)) = q11EdgeS005G004082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P06LogY ^ 2) 4 q11EdgeS005G004082P06LogP4 q11EdgeS005G004082P06LogP5 q11EdgeS005G004082P06LogP4_exact hBridge19
theorem q11EdgeS005G004082P06LogP6_exact : (q11EdgeS005G004082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G004082P06LogP6 := by
  have hBridge1 : q11EdgeS005G004082P06LogP6 = N3.frac (1911841072777533281722415744949183933202046666510208832019681855537118843361182593596578941436069590036691059831681452131677935334899878481) (1773530299732574776588367199223467476902966535623668273946226456111096289382908530685784278751252298915149115619341151348216797297290300245343767121) := by simp only [q11EdgeS005G004082P06LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082P06LogP5 = N3.frac (17161022322626828351668856243346474680837879796361169770127637880430266317714479567632551210788775307382738348761849) (509759713987070216748415198505607773827666723785372447947062261344786924087849809155969957547668307365216035162112986276601) := by simp only [q11EdgeS005G004082P06LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082P06LogY = N3.frac (-333775392763) (1865247862789) := by simp only [q11EdgeS005G004082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1865247862789 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1865247862789 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3479149589638932170858521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-333775392763 : Int) * (-333775392763 : Int) * (3479149589638932170858521 : Int) = (111406012814094912774169 : Int) * 1865247862789 * 1865247862789 := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082P06LogY * q11EdgeS005G004082P06LogY) = N3.frac (111406012814094912774169) (3479149589638932170858521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P06LogY ^ 2) = (q11EdgeS005G004082P06LogY * q11EdgeS005G004082P06LogY) := pow_two q11EdgeS005G004082P06LogY
  have hBridge10 : (q11EdgeS005G004082P06LogY ^ 2) = N3.frac (111406012814094912774169) (3479149589638932170858521) := hBridge9.trans hBridge8
  have hInt11 : (509759713987070216748415198505607773827666723785372447947062261344786924087849809155969957547668307365216035162112986276601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3479149589638932170858521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1773530299732574776588367199223467476902966535623668273946226456111096289382908530685784278751252298915149115619341151348216797297290300245343767121 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (17161022322626828351668856243346474680837879796361169770127637880430266317714479567632551210788775307382738348761849 : Int) * (111406012814094912774169 : Int) * (1773530299732574776588367199223467476902966535623668273946226456111096289382908530685784278751252298915149115619341151348216797297290300245343767121 : Int) = (1911841072777533281722415744949183933202046666510208832019681855537118843361182593596578941436069590036691059831681452131677935334899878481 : Int) * 509759713987070216748415198505607773827666723785372447947062261344786924087849809155969957547668307365216035162112986276601 * 3479149589638932170858521 := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082P06LogP5 * (q11EdgeS005G004082P06LogY ^ 2)) = N3.frac (1911841072777533281722415744949183933202046666510208832019681855537118843361182593596578941436069590036691059831681452131677935334899878481) (1773530299732574776588367199223467476902966535623668273946226456111096289382908530685784278751252298915149115619341151348216797297290300245343767121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1773530299732574776588367199223467476902966535623668273946226456111096289382908530685784278751252298915149115619341151348216797297290300245343767121 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1773530299732574776588367199223467476902966535623668273946226456111096289382908530685784278751252298915149115619341151348216797297290300245343767121 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1911841072777533281722415744949183933202046666510208832019681855537118843361182593596578941436069590036691059831681452131677935334899878481 : Int) * 1773530299732574776588367199223467476902966535623668273946226456111096289382908530685784278751252298915149115619341151348216797297290300245343767121 = (1911841072777533281722415744949183933202046666510208832019681855537118843361182593596578941436069590036691059831681452131677935334899878481 : Int) * 1773530299732574776588367199223467476902966535623668273946226456111096289382908530685784278751252298915149115619341151348216797297290300245343767121 := by decide +kernel
  have hBridge19 : (q11EdgeS005G004082P06LogP5 * (q11EdgeS005G004082P06LogY ^ 2)) = q11EdgeS005G004082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P06LogY ^ 2) 5 q11EdgeS005G004082P06LogP5 q11EdgeS005G004082P06LogP6 q11EdgeS005G004082P06LogP5_exact hBridge19
def q11EdgeS005G004082P06LogPositive : QI := ⟨((182169046077 : Rat) / 549755813888), ((45542261629 : Rat) / 137438953472)⟩
theorem q11EdgeS005G004082P06LogPositive_exact : logPos q11EdgeS005G004082P06LogArgument q11EdgeS005G004082P06LogK = q11EdgeS005G004082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G004082P06LogArgument q11EdgeS005G004082P06LogK q11EdgeS005G004082P06LogDown q11EdgeS005G004082P06LogUp q11EdgeS005G004082P06LogY q11EdgeS005G004082P06LogH0 q11EdgeS005G004082P06LogP6 q11EdgeS005G004082P06LogPositive
    q11EdgeS005G004082P06LogDown_exact q11EdgeS005G004082P06LogUp_exact q11EdgeS005G004082P06LogY_exact q11EdgeS005G004082P06LogH0_exact q11EdgeS005G004082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G004082P06LogDown = N3.frac (765736235013) (1099511627776) := by simp only [q11EdgeS005G004082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G004082P06LogUp = N3.frac (382868117507) (549755813888) := by simp only [q11EdgeS005G004082P06LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G004082P06LogY = N3.frac (-333775392763) (1865247862789) := by simp only [q11EdgeS005G004082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G004082P06LogH0 = N3.frac (1785541234197152834917205285321644011468597715607364328777484872999663692790114196721138050397421104034433117269117981601829388) (1766317408965198301033258662821930936312865197916315532136570735559686691964399588725435902902670685020473561836721497448422465) := by simp only [q11EdgeS005G004082P06LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G004082P06LogP6 = N3.frac (1911841072777533281722415744949183933202046666510208832019681855537118843361182593596578941436069590036691059831681452131677935334899878481) (1773530299732574776588367199223467476902966535623668273946226456111096289382908530685784278751252298915149115619341151348216797297290300245343767121) := by simp only [q11EdgeS005G004082P06LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (765736235013 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G004082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1865247862789 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-333775392763 : Int) * 1 < (0 : Int) * 1865247862789 := by decide +kernel
  have hBridge16 : q11EdgeS005G004082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G004082P06LogY) = N3.frac (333775392763) (1865247862789) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-333775392763) (1865247862789))
  have hInt18 : (1865247862789 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1766317408965198301033258662821930936312865197916315532136570735559686691964399588725435902902670685020473561836721497448422465 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3294619772079340199081859571236826650635733482258465042391103811370227285933041712943709898411615016714720907924623206494281719600825154885 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-333775392763 : Int) * (1785541234197152834917205285321644011468597715607364328777484872999663692790114196721138050397421104034433117269117981601829388 : Int) * (3294619772079340199081859571236826650635733482258465042391103811370227285933041712943709898411615016714720907924623206494281719600825154885 : Int) = (-595969726738686454450829094694531208712798078967692603932940877116753923027931337334220099555743317241397997592554292279736411859015919044 : Int) * 1865247862789 * 1766317408965198301033258662821930936312865197916315532136570735559686691964399588725435902902670685020473561836721497448422465 := by decide +kernel
  have hBridge22 : (q11EdgeS005G004082P06LogY * q11EdgeS005G004082P06LogH0) = N3.frac (-595969726738686454450829094694531208712798078967692603932940877116753923027931337334220099555743317241397997592554292279736411859015919044) (3294619772079340199081859571236826650635733482258465042391103811370227285933041712943709898411615016714720907924623206494281719600825154885) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (3294619772079340199081859571236826650635733482258465042391103811370227285933041712943709898411615016714720907924623206494281719600825154885 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3294619772079340199081859571236826650635733482258465042391103811370227285933041712943709898411615016714720907924623206494281719600825154885 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-595969726738686454450829094694531208712798078967692603932940877116753923027931337334220099555743317241397997592554292279736411859015919044 : Int) * (3294619772079340199081859571236826650635733482258465042391103811370227285933041712943709898411615016714720907924623206494281719600825154885 : Int) = (-1191939453477372908901658189389062417425596157935385207865881754233507846055862674668440199111486634482795995185108584559472823718031838088 : Int) * 1 * 3294619772079340199081859571236826650635733482258465042391103811370227285933041712943709898411615016714720907924623206494281719600825154885 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G004082P06LogY * q11EdgeS005G004082P06LogH0)) = N3.frac (-1191939453477372908901658189389062417425596157935385207865881754233507846055862674668440199111486634482795995185108584559472823718031838088) (3294619772079340199081859571236826650635733482258465042391103811370227285933041712943709898411615016714720907924623206494281719600825154885) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1865247862789 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1773530299732574776588367199223467476902966535623668273946226456111096289382908530685784278751252298915149115619341151348216797297290300245343767121 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3308073601167719680275581071150722491707108551306034681182503468372631862119258408526335350445069176308804871164219540624539967085001163993527583971047377560469 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (333775392763 : Int) * (1911841072777533281722415744949183933202046666510208832019681855537118843361182593596578941436069590036691059831681452131677935334899878481 : Int) * (3308073601167719680275581071150722491707108551306034681182503468372631862119258408526335350445069176308804871164219540624539967085001163993527583971047377560469 : Int) = (638125504966756438429203644411589100780842282349899831456520801878206468268286995245857144950958902669496950076210209355952986460627122881276746833003 : Int) * 1865247862789 * 1773530299732574776588367199223467476902966535623668273946226456111096289382908530685784278751252298915149115619341151348216797297290300245343767121 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G004082P06LogY) * q11EdgeS005G004082P06LogP6) = N3.frac (638125504966756438429203644411589100780842282349899831456520801878206468268286995245857144950958902669496950076210209355952986460627122881276746833003) (3308073601167719680275581071150722491707108551306034681182503468372631862119258408526335350445069176308804871164219540624539967085001163993527583971047377560469) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1865247862789 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1865247862789 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3479149589638932170858521 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-333775392763 : Int) * (-333775392763 : Int) * (3479149589638932170858521 : Int) = (111406012814094912774169 : Int) * 1865247862789 * 1865247862789 := by decide +kernel
  have hBridge37 : (q11EdgeS005G004082P06LogY * q11EdgeS005G004082P06LogY) = N3.frac (111406012814094912774169) (3479149589638932170858521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G004082P06LogY ^ 2) = (q11EdgeS005G004082P06LogY * q11EdgeS005G004082P06LogY) := pow_two q11EdgeS005G004082P06LogY
  have hBridge39 : (q11EdgeS005G004082P06LogY ^ 2) = N3.frac (111406012814094912774169) (3479149589638932170858521) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (3479149589638932170858521 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (3479149589638932170858521 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 3479149589638932170858521 - (111406012814094912774169 : Int) * 1) * (3479149589638932170858521 : Int) = (3367743576824837258084352 : Int) * 1 * 3479149589638932170858521 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G004082P06LogY ^ 2)) = N3.frac (3367743576824837258084352) (3479149589638932170858521) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3308073601167719680275581071150722491707108551306034681182503468372631862119258408526335350445069176308804871164219540624539967085001163993527583971047377560469 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3479149589638932170858521 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (3202145620635009309382080624658363347202620644331522880834775435452062503457621437509006802340682768210579181929422339887265672806084023853517718806504331542528 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3367743576824837258084352 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (638125504966756438429203644411589100780842282349899831456520801878206468268286995245857144950958902669496950076210209355952986460627122881276746833003 : Int) * 3479149589638932170858521 * (3202145620635009309382080624658363347202620644331522880834775435452062503457621437509006802340682768210579181929422339887265672806084023853517718806504331542528 : Int) = (638125504966756438429203644411589100780842282349899831456520801878206468268286995245857144950958902669496950076210209355952986460627122881276746833003 : Int) * 3308073601167719680275581071150722491707108551306034681182503468372631862119258408526335350445069176308804871164219540624539967085001163993527583971047377560469 * (3367743576824837258084352 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G004082P06LogY) * q11EdgeS005G004082P06LogP6) / ((1 : Rat) - (q11EdgeS005G004082P06LogY ^ 2))) = N3.frac (638125504966756438429203644411589100780842282349899831456520801878206468268286995245857144950958902669496950076210209355952986460627122881276746833003) (3202145620635009309382080624658363347202620644331522880834775435452062503457621437509006802340682768210579181929422339887265672806084023853517718806504331542528) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (3202145620635009309382080624658363347202620644331522880834775435452062503457621437509006802340682768210579181929422339887265672806084023853517718806504331542528 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (1601072810317504654691040312329181673601310322165761440417387717726031251728810718754503401170341384105289590964711169943632836403042011926758859403252165771264 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (638125504966756438429203644411589100780842282349899831456520801878206468268286995245857144950958902669496950076210209355952986460627122881276746833003 : Int) * (1601072810317504654691040312329181673601310322165761440417387717726031251728810718754503401170341384105289590964711169943632836403042011926758859403252165771264 : Int) = (638125504966756438429203644411589100780842282349899831456520801878206468268286995245857144950958902669496950076210209355952986460627122881276746833003 : Int) * 1 * 3202145620635009309382080624658363347202620644331522880834775435452062503457621437509006802340682768210579181929422339887265672806084023853517718806504331542528 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G004082P06LogY) * q11EdgeS005G004082P06LogP6) / ((1 : Rat) - (q11EdgeS005G004082P06LogY ^ 2)))) = N3.frac (638125504966756438429203644411589100780842282349899831456520801878206468268286995245857144950958902669496950076210209355952986460627122881276746833003) (1601072810317504654691040312329181673601310322165761440417387717726031251728810718754503401170341384105289590964711169943632836403042011926758859403252165771264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G004082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G004082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G004082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G004082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((382868117507 : Int) * 1099511627776 - (765736235013 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G004082P06LogUp - q11EdgeS005G004082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (765736235013 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (765736235013 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (765736235013 : Int) = (1 : Int) * 1099511627776 * (765736235013 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G004082P06LogUp - q11EdgeS005G004082P06LogDown) / q11EdgeS005G004082P06LogDown) = N3.frac (1) (765736235013) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (3294619772079340199081859571236826650635733482258465042391103811370227285933041712943709898411615016714720907924623206494281719600825154885 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (1601072810317504654691040312329181673601310322165761440417387717726031251728810718754503401170341384105289590964711169943632836403042011926758859403252165771264 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (1849239095916717876168151560740204833009513422101454463682082813973566095746776380161451428351744298641609477564241401284895926045513523775406482610756251465809920 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-1191939453477372908901658189389062417425596157935385207865881754233507846055862674668440199111486634482795995185108584559472823718031838088 : Int) * 1601072810317504654691040312329181673601310322165761440417387717726031251728810718754503401170341384105289590964711169943632836403042011926758859403252165771264 - (638125504966756438429203644411589100780842282349899831456520801878206468268286995245857144950958902669496950076210209355952986460627122881276746833003 : Int) * 3294619772079340199081859571236826650635733482258465042391103811370227285933041712943709898411615016714720907924623206494281719600825154885) * (1849239095916717876168151560740204833009513422101454463682082813973566095746776380161451428351744298641609477564241401284895926045513523775406482610756251465809920 : Int) = (-669024407139123215889742002229806411486830999739989720086999290422202593414049774341225837463371072817527738394780007995752186327647889237056580394452859977184961 : Int) * 3294619772079340199081859571236826650635733482258465042391103811370227285933041712943709898411615016714720907924623206494281719600825154885 * 1601072810317504654691040312329181673601310322165761440417387717726031251728810718754503401170341384105289590964711169943632836403042011926758859403252165771264 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G004082P06LogY * q11EdgeS005G004082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS005G004082P06LogY) * q11EdgeS005G004082P06LogP6) / ((1 : Rat) - (q11EdgeS005G004082P06LogY ^ 2))))) = N3.frac (-669024407139123215889742002229806411486830999739989720086999290422202593414049774341225837463371072817527738394780007995752186327647889237056580394452859977184961) (1849239095916717876168151560740204833009513422101454463682082813973566095746776380161451428351744298641609477564241401284895926045513523775406482610756251465809920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G004082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1849239095916717876168151560740204833009513422101454463682082813973566095746776380161451428351744298641609477564241401284895926045513523775406482610756251465809920 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (176357183067008769623580127786655886937095014772553869598587304494244203161885869995255606494116239418183276897834911468972771267463066461125038395953774592000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-669024407139123215889742002229806411486830999739989720086999290422202593414049774341225837463371072817527738394780007995752186327647889237056580394452859977184961 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 1849239095916717876168151560740204833009513422101454463682082813973566095746776380161451428351744298641609477564241401284895926045513523775406482610756251465809920) * (176357183067008769623580127786655886937095014772553869598587304494244203161885869995255606494116239418183276897834911468972771267463066461125038395953774592000000000000000000000 : Int) = (58438344800641255624857081446069335664339981721234695792757251228546046331966856613170768039266936905976845670193563446971003755725962838928908889388069373525580469457206292239 : Int) * 1849239095916717876168151560740204833009513422101454463682082813973566095746776380161451428351744298641609477564241401284895926045513523775406482610756251465809920 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G004082P06LogY * q11EdgeS005G004082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS005G004082P06LogY) * q11EdgeS005G004082P06LogP6) / ((1 : Rat) - (q11EdgeS005G004082P06LogY ^ 2))))) + ((q11EdgeS005G004082P06LogK : Rat) * L2.lo)) = N3.frac (58438344800641255624857081446069335664339981721234695792757251228546046331966856613170768039266936905976845670193563446971003755725962838928908889388069373525580469457206292239) (176357183067008769623580127786655886937095014772553869598587304494244203161885869995255606494116239418183276897834911468972771267463066461125038395953774592000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (3294619772079340199081859571236826650635733482258465042391103811370227285933041712943709898411615016714720907924623206494281719600825154885 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1601072810317504654691040312329181673601310322165761440417387717726031251728810718754503401170341384105289590964711169943632836403042011926758859403252165771264 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (1849239095916717876168151560740204833009513422101454463682082813973566095746776380161451428351744298641609477564241401284895926045513523775406482610756251465809920 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-1191939453477372908901658189389062417425596157935385207865881754233507846055862674668440199111486634482795995185108584559472823718031838088 : Int) * 1601072810317504654691040312329181673601310322165761440417387717726031251728810718754503401170341384105289590964711169943632836403042011926758859403252165771264 + (638125504966756438429203644411589100780842282349899831456520801878206468268286995245857144950958902669496950076210209355952986460627122881276746833003 : Int) * 3294619772079340199081859571236826650635733482258465042391103811370227285933041712943709898411615016714720907924623206494281719600825154885) * (1849239095916717876168151560740204833009513422101454463682082813973566095746776380161451428351744298641609477564241401284895926045513523775406482610756251465809920 : Int) = (-669024405665053299416534629458345992896060176936244047858730679757639541075392832641482878445441067980812673228242053319706602715396490513007926538703574792948031 : Int) * 3294619772079340199081859571236826650635733482258465042391103811370227285933041712943709898411615016714720907924623206494281719600825154885 * 1601072810317504654691040312329181673601310322165761440417387717726031251728810718754503401170341384105289590964711169943632836403042011926758859403252165771264 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G004082P06LogY * q11EdgeS005G004082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS005G004082P06LogY) * q11EdgeS005G004082P06LogP6) / ((1 : Rat) - (q11EdgeS005G004082P06LogY ^ 2))))) = N3.frac (-669024405665053299416534629458345992896060176936244047858730679757639541075392832641482878445441067980812673228242053319706602715396490513007926538703574792948031) (1849239095916717876168151560740204833009513422101454463682082813973566095746776380161451428351744298641609477564241401284895926045513523775406482610756251465809920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1849239095916717876168151560740204833009513422101454463682082813973566095746776380161451428351744298641609477564241401284895926045513523775406482610756251465809920 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (765736235013 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (1849239095916717876168151560740204833009513422101454463682082813973566095746776380161451428351744298641609477564241401284895926045513523775406482610756251465809920 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-669024405665053299416534629458345992896060176936244047858730679757639541075392832641482878445441067980812673228242053319706602715396490513007926538703574792948031 : Int) * 765736235013 + (1 : Int) * 1849239095916717876168151560740204833009513422101454463682082813973566095746776380161451428351744298641609477564241401284895926045513523775406482610756251465809920) * (1849239095916717876168151560740204833009513422101454463682082813973566095746776380161451428351744298641609477564241401284895926045513523775406482610756251465809920 : Int) = (-669024405662638317584199996486004281350831077802752558934524206613963117478818781801389992258279970781437420945646687830844107328940495667705110758036659014224191 : Int) * 1849239095916717876168151560740204833009513422101454463682082813973566095746776380161451428351744298641609477564241401284895926045513523775406482610756251465809920 * 765736235013 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G004082P06LogY * q11EdgeS005G004082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS005G004082P06LogY) * q11EdgeS005G004082P06LogP6) / ((1 : Rat) - (q11EdgeS005G004082P06LogY ^ 2))))) + ((q11EdgeS005G004082P06LogUp - q11EdgeS005G004082P06LogDown) / q11EdgeS005G004082P06LogDown)) = N3.frac (-669024405662638317584199996486004281350831077802752558934524206613963117478818781801389992258279970781437420945646687830844107328940495667705110758036659014224191) (1849239095916717876168151560740204833009513422101454463682082813973566095746776380161451428351744298641609477564241401284895926045513523775406482610756251465809920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G004082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1849239095916717876168151560740204833009513422101454463682082813973566095746776380161451428351744298641609477564241401284895926045513523775406482610756251465809920 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (176357183067008769623580127786655886937095014772553869598587304494244203161885869995255606494116239418183276897834911468972771267463066461125038395953774592000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-669024405662638317584199996486004281350831077802752558934524206613963117478818781801389992258279970781437420945646687830844107328940495667705110758036659014224191 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 1849239095916717876168151560740204833009513422101454463682082813973566095746776380161451428351744298641609477564241401284895926045513523775406482610756251465809920) * (176357183067008769623580127786655886937095014772553869598587304494244203161885869995255606494116239418183276897834911468972771267463066461125038395953774592000000000000000000000 : Int) = (58438344941449828232602370756497845186984794638751152967581450640924446218948160338776676557184367632624391377656357222868000108519812304359775661320834808433129038431773348081 : Int) * 1849239095916717876168151560740204833009513422101454463682082813973566095746776380161451428351744298641609477564241401284895926045513523775406482610756251465809920 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G004082P06LogY * q11EdgeS005G004082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS005G004082P06LogY) * q11EdgeS005G004082P06LogP6) / ((1 : Rat) - (q11EdgeS005G004082P06LogY ^ 2))))) + ((q11EdgeS005G004082P06LogUp - q11EdgeS005G004082P06LogDown) / q11EdgeS005G004082P06LogDown)) + ((q11EdgeS005G004082P06LogK : Rat) * L2.hi)) = N3.frac (58438344941449828232602370756497845186984794638751152967581450640924446218948160338776676557184367632624391377656357222868000108519812304359775661320834808433129038431773348081) (176357183067008769623580127786655886937095014772553869598587304494244203161885869995255606494116239418183276897834911468972771267463066461125038395953774592000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (176357183067008769623580127786655886937095014772553869598587304494244203161885869995255606494116239418183276897834911468972771267463066461125038395953774592000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (364338092154 : Int) * 176357183067008769623580127786655886937095014772553869598587304494244203161885869995255606494116239418183276897834911468972771267463066461125038395953774592000000000000000000000 ≤ (58438344800641255624857081446069335664339981721234695792757251228546046331966856613170768039266936905976845670193563446971003755725962838928908889388069373525580469457206292239 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (58438344800641255624857081446069335664339981721234695792757251228546046331966856613170768039266936905976845670193563446971003755725962838928908889388069373525580469457206292239 : Int) * 1099511627776 < ((364338092154 : Int)+1) * 176357183067008769623580127786655886937095014772553869598587304494244203161885869995255606494116239418183276897834911468972771267463066461125038395953774592000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G004082P06LogY * q11EdgeS005G004082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS005G004082P06LogY) * q11EdgeS005G004082P06LogP6) / ((1 : Rat) - (q11EdgeS005G004082P06LogY ^ 2))))) + ((q11EdgeS005G004082P06LogK : Rat) * L2.lo))) = N3.frac (364338092154) 1099511627776 := root129_rdn_cert (364338092154 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (176357183067008769623580127786655886937095014772553869598587304494244203161885869995255606494116239418183276897834911468972771267463066461125038395953774592000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((364338093032 : Int)-1) * 176357183067008769623580127786655886937095014772553869598587304494244203161885869995255606494116239418183276897834911468972771267463066461125038395953774592000000000000000000000 < (58438344941449828232602370756497845186984794638751152967581450640924446218948160338776676557184367632624391377656357222868000108519812304359775661320834808433129038431773348081 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (58438344941449828232602370756497845186984794638751152967581450640924446218948160338776676557184367632624391377656357222868000108519812304359775661320834808433129038431773348081 : Int) * 1099511627776 ≤ (364338093032 : Int) * 176357183067008769623580127786655886937095014772553869598587304494244203161885869995255606494116239418183276897834911468972771267463066461125038395953774592000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G004082P06LogY * q11EdgeS005G004082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS005G004082P06LogY) * q11EdgeS005G004082P06LogP6) / ((1 : Rat) - (q11EdgeS005G004082P06LogY ^ 2))))) + ((q11EdgeS005G004082P06LogUp - q11EdgeS005G004082P06LogDown) / q11EdgeS005G004082P06LogDown)) + ((q11EdgeS005G004082P06LogK : Rat) * L2.hi))) = N3.frac (364338093032) 1099511627776 := root129_rup_cert (364338093032 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G004082P06LogPositive.lo = N3.frac (182169046077) (549755813888) := by simp only [q11EdgeS005G004082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G004082P06LogPositive.hi = N3.frac (45542261629) (137438953472) := by simp only [q11EdgeS005G004082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (364338092154 : Int) * 549755813888 = (182169046077 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G004082P06LogY * q11EdgeS005G004082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS005G004082P06LogY) * q11EdgeS005G004082P06LogP6) / ((1 : Rat) - (q11EdgeS005G004082P06LogY ^ 2))))) + ((q11EdgeS005G004082P06LogK : Rat) * L2.lo))) = q11EdgeS005G004082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (364338093032 : Int) * 137438953472 = (45542261629 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G004082P06LogY * q11EdgeS005G004082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS005G004082P06LogY) * q11EdgeS005G004082P06LogP6) / ((1 : Rat) - (q11EdgeS005G004082P06LogY ^ 2))))) + ((q11EdgeS005G004082P06LogUp - q11EdgeS005G004082P06LogDown) / q11EdgeS005G004082P06LogDown)) + ((q11EdgeS005G004082P06LogK : Rat) * L2.hi))) = q11EdgeS005G004082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G004082P06LogValue : QI := ⟨((182169046077 : Rat) / 549755813888), ((45542261629 : Rat) / 137438953472)⟩
theorem q11EdgeS005G004082P06LogValue_exact : logI q11EdgeS005G004082P06LogArgument = q11EdgeS005G004082P06LogValue := by
  refine q11LogI082_exact q11EdgeS005G004082P06LogArgument q11EdgeS005G004082P06LogK q11EdgeS005G004082P06LogPositive q11EdgeS005G004082P06LogValue q11EdgeS005G004082P06LogK_exact q11EdgeS005G004082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G004082P06LogArgument = N3.frac (396811163535581496405198075521506731287281) (284888234609376841934138048887332025000000) := by simp only [q11EdgeS005G004082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (284888234609376841934138048887332025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 284888234609376841934138048887332025000000 < (396811163535581496405198075521506731287281 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G004082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G004082P06LogPositive.lo = N3.frac (182169046077) (549755813888) := by simp only [q11EdgeS005G004082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G004082P06LogPositive.hi = N3.frac (45542261629) (137438953472) := by simp only [q11EdgeS005G004082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G004082P06LogValue.lo = N3.frac (182169046077) (549755813888) := by simp only [q11EdgeS005G004082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G004082P06LogValue.hi = N3.frac (45542261629) (137438953472) := by simp only [q11EdgeS005G004082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (182169046077 : Int) * 549755813888 = (182169046077 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G004082P06LogPositive.lo = q11EdgeS005G004082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (45542261629 : Int) * 137438953472 = (45542261629 : Int) * 137438953472 := by decide +kernel
  have hBridge20 : q11EdgeS005G004082P06LogPositive.hi = q11EdgeS005G004082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G004082P06AtanMagnitude : Rat := ((185019142028558840409 : Rat) / 602145398237500000000)
def q11EdgeS005G004082P06AtanReduced : Rat := ((185019142028558840409 : Rat) / 602145398237500000000)
def q11EdgeS005G004082P06AtanRatio : Rat := ((137931169876735361636 : Rat) / 2593600734978558840409)
def q11EdgeS005G004082P06AtanDown : Rat := ((58473504833 : Rat) / 1099511627776)
def q11EdgeS005G004082P06AtanUp : Rat := ((29236752417 : Rat) / 549755813888)
def q11EdgeS005G004082P06AtanIndex : Nat := 1
theorem q11EdgeS005G004082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G004082P06AtanArgument = q11EdgeS005G004082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS005G004082P06AtanArgument = N3.frac (185019142028558840409) (602145398237500000000) := by simp only [q11EdgeS005G004082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (602145398237500000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 602145398237500000000 ≤ (185019142028558840409 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G004082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G004082P06AtanMagnitude = N3.frac (185019142028558840409) (602145398237500000000) := by simp only [q11EdgeS005G004082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (185019142028558840409 : Int) * 602145398237500000000 = (185019142028558840409 : Int) * 602145398237500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G004082P06AtanArgument = q11EdgeS005G004082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G004082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS005G004082P06AtanMagnitude = q11EdgeS005G004082P06AtanReduced := by
  have hBridge1 : q11EdgeS005G004082P06AtanMagnitude = N3.frac (185019142028558840409) (602145398237500000000) := by simp only [q11EdgeS005G004082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (602145398237500000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (185019142028558840409 : Int) * 1 ≤ (1 : Int) * 602145398237500000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G004082P06AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G004082P06AtanReduced = N3.frac (185019142028558840409) (602145398237500000000) := by simp only [q11EdgeS005G004082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (185019142028558840409 : Int) * 602145398237500000000 = (185019142028558840409 : Int) * 602145398237500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G004082P06AtanMagnitude = q11EdgeS005G004082P06AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G004082P06AtanIndex_exact : atIdx q11EdgeS005G004082P06AtanReduced = q11EdgeS005G004082P06AtanIndex := by
  have hBridge1 : q11EdgeS005G004082P06AtanReduced = N3.frac (185019142028558840409) (602145398237500000000) := by simp only [q11EdgeS005G004082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt12 : (1 : Int) * 602145398237500000000 ≤ (185019142028558840409 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G004082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (602145398237500000000 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (185019142028558840409 : Int) * 8 < (3 : Int) * 602145398237500000000 := by decide +kernel
  have hBridge25 : q11EdgeS005G004082P06AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G004082P06AtanIndex]
theorem q11EdgeS005G004082P06AtanRatio_exact : (q11EdgeS005G004082P06AtanReduced - (q11EdgeS005G004082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS005G004082P06AtanReduced * ((q11EdgeS005G004082P06AtanIndex : Rat) / 4)) = q11EdgeS005G004082P06AtanRatio := by
  have hBridge1 : q11EdgeS005G004082P06AtanReduced = N3.frac (185019142028558840409) (602145398237500000000) := by simp only [q11EdgeS005G004082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G004082P06AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G004082P06AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G004082P06AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G004082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((185019142028558840409 : Int) * 4 - (1 : Int) * 602145398237500000000) * (602145398237500000000 : Int) = (34482792469183840409 : Int) * 602145398237500000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G004082P06AtanReduced - ((q11EdgeS005G004082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (34482792469183840409) (602145398237500000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2408581592950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (185019142028558840409 : Int) * (1 : Int) * (2408581592950000000000 : Int) = (185019142028558840409 : Int) * 602145398237500000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G004082P06AtanReduced * ((q11EdgeS005G004082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (185019142028558840409) (2408581592950000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2408581592950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2408581592950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 2408581592950000000000 + (185019142028558840409 : Int) * 1) * (2408581592950000000000 : Int) = (2593600734978558840409 : Int) * 1 * 2408581592950000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G004082P06AtanReduced * ((q11EdgeS005G004082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2593600734978558840409) (2408581592950000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (2408581592950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2593600734978558840409 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2593600734978558840409 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (34482792469183840409 : Int) * 2408581592950000000000 * (2593600734978558840409 : Int) = (137931169876735361636 : Int) * 602145398237500000000 * (2593600734978558840409 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G004082P06AtanReduced - ((q11EdgeS005G004082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G004082P06AtanReduced * ((q11EdgeS005G004082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (137931169876735361636) (2593600734978558840409) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G004082P06AtanRatio = N3.frac (137931169876735361636) (2593600734978558840409) := by simp only [q11EdgeS005G004082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (2593600734978558840409 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (2593600734978558840409 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (137931169876735361636 : Int) * 2593600734978558840409 = (137931169876735361636 : Int) * 2593600734978558840409 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G004082P06AtanReduced - ((q11EdgeS005G004082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G004082P06AtanReduced * ((q11EdgeS005G004082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G004082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G004082P06AtanDown_exact : rdn q11EdgeS005G004082P06AtanRatio = q11EdgeS005G004082P06AtanDown := by
  have hBridge1 : q11EdgeS005G004082P06AtanRatio = N3.frac (137931169876735361636) (2593600734978558840409) := by simp only [q11EdgeS005G004082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (2593600734978558840409 : Nat) := by decide +kernel
  have hInt3 : (58473504833 : Int) * 2593600734978558840409 ≤ (137931169876735361636 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (137931169876735361636 : Int) * 1099511627776 < ((58473504833 : Int)+1) * 2593600734978558840409 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G004082P06AtanRatio) = N3.frac (58473504833) 1099511627776 := root129_rdn_cert (58473504833 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G004082P06AtanDown = N3.frac (58473504833) (1099511627776) := by simp only [q11EdgeS005G004082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (58473504833 : Int) * 1099511627776 = (58473504833 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G004082P06AtanRatio) = q11EdgeS005G004082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G004082P06AtanUp_exact : rup q11EdgeS005G004082P06AtanRatio = q11EdgeS005G004082P06AtanUp := by
  have hBridge1 : q11EdgeS005G004082P06AtanRatio = N3.frac (137931169876735361636) (2593600734978558840409) := by simp only [q11EdgeS005G004082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (2593600734978558840409 : Nat) := by decide +kernel
  have hInt3 : ((58473504834 : Int)-1) * 2593600734978558840409 < (137931169876735361636 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (137931169876735361636 : Int) * 1099511627776 ≤ (58473504834 : Int) * 2593600734978558840409 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G004082P06AtanRatio) = N3.frac (58473504834) 1099511627776 := root129_rup_cert (58473504834 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G004082P06AtanUp = N3.frac (29236752417) (549755813888) := by simp only [q11EdgeS005G004082P06AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (58473504834 : Int) * 549755813888 = (29236752417 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G004082P06AtanRatio) = q11EdgeS005G004082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G004082P06AtanH0 : Rat := ((8939074845691780714764133113284242781769755297295999739315123701572473119331757896887518984746335347120407285935883457837893 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G004082P06AtanH1 : Rat := ((2462886971675105505469779817599505085190789552647235459650506850852586251123297377844895942731806523 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G004082P06AtanH2 : Rat := ((1221956882777553998410380453538702009456770175919044899739334911540167775813 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G004082P06AtanH3 : Rat := ((144371119130470820228897398855835112119296201613119 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G004082P06AtanH4 : Rat := ((13267411658853827052546935 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G004082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G004082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G004082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G004082P06AtanP1 : Rat := ((3419150767454874357889 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G004082P06AtanP2 : Rat := ((11690591970587256308536524383190930056536321 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G004082P06AtanP3 : Rat := ((39971896508235209363721423379893286408357281404863876482281386369 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G004082P06AtanP4 : Rat := ((136669940622759228670162738783598125312687544693818650227320799769718848733415592215041 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G004082P06AtanP5 : Rat := ((467295132368319325847420679247549372359960567447849722321137384517252857701279701035489402533044442082808449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G004082P06AtanP6 : Rat := ((1597752510465066122752825853611874261634517022708132638266254626519133351576710630566144177473338777370604426609148126004659004161 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G004082P06AtanH6_exact : hsum (-q11EdgeS005G004082P06AtanDown ^ 2) 6 0 = q11EdgeS005G004082P06AtanH6 := by
  have hBridge1 : q11EdgeS005G004082P06AtanDown = N3.frac (58473504833) (1099511627776) := by simp only [q11EdgeS005G004082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58473504833 : Int) * (58473504833 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3419150767454874357889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G004082P06AtanDown * q11EdgeS005G004082P06AtanDown) = N3.frac (3419150767454874357889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P06AtanDown ^ 2) = (q11EdgeS005G004082P06AtanDown * q11EdgeS005G004082P06AtanDown) := pow_two q11EdgeS005G004082P06AtanDown
  have hBridge8 : (q11EdgeS005G004082P06AtanDown ^ 2) = N3.frac (3419150767454874357889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082P06AtanDown ^ 2)) = N3.frac (-3419150767454874357889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3419150767454874357889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082P06AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G004082P06AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G004082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G004082P06AtanH5_exact : hsum (-q11EdgeS005G004082P06AtanDown ^ 2) 5 1 = q11EdgeS005G004082P06AtanH5 := by
  have hBridge1 : q11EdgeS005G004082P06AtanDown = N3.frac (58473504833) (1099511627776) := by simp only [q11EdgeS005G004082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58473504833 : Int) * (58473504833 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3419150767454874357889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G004082P06AtanDown * q11EdgeS005G004082P06AtanDown) = N3.frac (3419150767454874357889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P06AtanDown ^ 2) = (q11EdgeS005G004082P06AtanDown * q11EdgeS005G004082P06AtanDown) := pow_two q11EdgeS005G004082P06AtanDown
  have hBridge8 : (q11EdgeS005G004082P06AtanDown ^ 2) = N3.frac (3419150767454874357889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082P06AtanDown ^ 2)) = N3.frac (-3419150767454874357889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3419150767454874357889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082P06AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G004082P06AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G004082P06AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G004082P06AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-3419150767454874357889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G004082P06AtanDown ^ 2)) * q11EdgeS005G004082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G004082P06AtanDown ^ 2)) * q11EdgeS005G004082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G004082P06AtanDown ^ 2)) * q11EdgeS005G004082P06AtanH6)) = q11EdgeS005G004082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G004082P06AtanDown ^ 2) 5 0 q11EdgeS005G004082P06AtanH6 q11EdgeS005G004082P06AtanH5 q11EdgeS005G004082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_87a9a7a5b396a9d9 : q11EdgeS005G004082P06AtanH4 = N3.frac (13267411658853827052546935) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G004082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P06AtanH4_exact : hsum (-q11EdgeS005G004082P06AtanDown ^ 2) 4 2 = q11EdgeS005G004082P06AtanH4 := by
  have hBridge1 : q11EdgeS005G004082P06AtanDown = N3.frac (58473504833) (1099511627776) := by simp only [q11EdgeS005G004082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58473504833 : Int) * (58473504833 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3419150767454874357889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G004082P06AtanDown * q11EdgeS005G004082P06AtanDown) = N3.frac (3419150767454874357889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P06AtanDown ^ 2) = (q11EdgeS005G004082P06AtanDown * q11EdgeS005G004082P06AtanDown) := pow_two q11EdgeS005G004082P06AtanDown
  have hBridge8 : (q11EdgeS005G004082P06AtanDown ^ 2) = N3.frac (3419150767454874357889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082P06AtanDown ^ 2)) = N3.frac (-3419150767454874357889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3419150767454874357889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082P06AtanH4 = N3.frac (13267411658853827052546935) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_87a9a7a5b396a9d9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G004082P06AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G004082P06AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3419150767454874357889 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3419150767454874357889 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G004082P06AtanDown ^ 2)) * q11EdgeS005G004082P06AtanH5) = N3.frac (-3419150767454874357889) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3419150767454874357889 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13267411658853827052546935 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G004082P06AtanDown ^ 2)) * q11EdgeS005G004082P06AtanH5)) = N3.frac (13267411658853827052546935) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13267411658853827052546935 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13267411658853827052546935 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G004082P06AtanDown ^ 2)) * q11EdgeS005G004082P06AtanH5)) = q11EdgeS005G004082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G004082P06AtanDown ^ 2) 4 1 q11EdgeS005G004082P06AtanH5 q11EdgeS005G004082P06AtanH4 q11EdgeS005G004082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d0212611da0491da : q11EdgeS005G004082P06AtanH3 = N3.frac (144371119130470820228897398855835112119296201613119) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G004082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P06AtanH3_exact : hsum (-q11EdgeS005G004082P06AtanDown ^ 2) 3 3 = q11EdgeS005G004082P06AtanH3 := by
  have hBridge1 : q11EdgeS005G004082P06AtanDown = N3.frac (58473504833) (1099511627776) := by simp only [q11EdgeS005G004082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58473504833 : Int) * (58473504833 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3419150767454874357889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G004082P06AtanDown * q11EdgeS005G004082P06AtanDown) = N3.frac (3419150767454874357889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P06AtanDown ^ 2) = (q11EdgeS005G004082P06AtanDown * q11EdgeS005G004082P06AtanDown) := pow_two q11EdgeS005G004082P06AtanDown
  have hBridge8 : (q11EdgeS005G004082P06AtanDown ^ 2) = N3.frac (3419150767454874357889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082P06AtanDown ^ 2)) = N3.frac (-3419150767454874357889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3419150767454874357889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082P06AtanH3 = N3.frac (144371119130470820228897398855835112119296201613119) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d0212611da0491da
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G004082P06AtanH4 = N3.frac (13267411658853827052546935) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_87a9a7a5b396a9d9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3419150767454874357889 : Int) * (13267411658853827052546935 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-45363280755509810466771369010986689520160020215 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G004082P06AtanDown ^ 2)) * q11EdgeS005G004082P06AtanH4) = N3.frac (-45363280755509810466771369010986689520160020215) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-45363280755509810466771369010986689520160020215 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144371119130470820228897398855835112119296201613119 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G004082P06AtanDown ^ 2)) * q11EdgeS005G004082P06AtanH4)) = N3.frac (144371119130470820228897398855835112119296201613119) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144371119130470820228897398855835112119296201613119 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144371119130470820228897398855835112119296201613119 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G004082P06AtanDown ^ 2)) * q11EdgeS005G004082P06AtanH4)) = q11EdgeS005G004082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G004082P06AtanDown ^ 2) 3 2 q11EdgeS005G004082P06AtanH4 q11EdgeS005G004082P06AtanH3 q11EdgeS005G004082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0e3a5398594cbf4b : q11EdgeS005G004082P06AtanH2 = N3.frac (1221956882777553998410380453538702009456770175919044899739334911540167775813) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G004082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P06AtanH2_exact : hsum (-q11EdgeS005G004082P06AtanDown ^ 2) 2 4 = q11EdgeS005G004082P06AtanH2 := by
  have hBridge1 : q11EdgeS005G004082P06AtanDown = N3.frac (58473504833) (1099511627776) := by simp only [q11EdgeS005G004082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58473504833 : Int) * (58473504833 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3419150767454874357889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G004082P06AtanDown * q11EdgeS005G004082P06AtanDown) = N3.frac (3419150767454874357889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P06AtanDown ^ 2) = (q11EdgeS005G004082P06AtanDown * q11EdgeS005G004082P06AtanDown) := pow_two q11EdgeS005G004082P06AtanDown
  have hBridge8 : (q11EdgeS005G004082P06AtanDown ^ 2) = N3.frac (3419150767454874357889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082P06AtanDown ^ 2)) = N3.frac (-3419150767454874357889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3419150767454874357889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082P06AtanH2 = N3.frac (1221956882777553998410380453538702009456770175919044899739334911540167775813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0e3a5398594cbf4b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G004082P06AtanH3 = N3.frac (144371119130470820228897398855835112119296201613119) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d0212611da0491da
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3419150767454874357889 : Int) * (144371119130470820228897398855835112119296201613119 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-493626622773268398168942895228104402335232923151807647787637191123545791 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G004082P06AtanDown ^ 2)) * q11EdgeS005G004082P06AtanH3) = N3.frac (-493626622773268398168942895228104402335232923151807647787637191123545791) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-493626622773268398168942895228104402335232923151807647787637191123545791 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1221956882777553998410380453538702009456770175919044899739334911540167775813 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G004082P06AtanDown ^ 2)) * q11EdgeS005G004082P06AtanH3)) = N3.frac (1221956882777553998410380453538702009456770175919044899739334911540167775813) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1221956882777553998410380453538702009456770175919044899739334911540167775813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1221956882777553998410380453538702009456770175919044899739334911540167775813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G004082P06AtanDown ^ 2)) * q11EdgeS005G004082P06AtanH3)) = q11EdgeS005G004082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G004082P06AtanDown ^ 2) 2 3 q11EdgeS005G004082P06AtanH3 q11EdgeS005G004082P06AtanH2 q11EdgeS005G004082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b0e171796ef14c27 : q11EdgeS005G004082P06AtanH1 = N3.frac (2462886971675105505469779817599505085190789552647235459650506850852586251123297377844895942731806523) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G004082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P06AtanH1_exact : hsum (-q11EdgeS005G004082P06AtanDown ^ 2) 1 5 = q11EdgeS005G004082P06AtanH1 := by
  have hBridge1 : q11EdgeS005G004082P06AtanDown = N3.frac (58473504833) (1099511627776) := by simp only [q11EdgeS005G004082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58473504833 : Int) * (58473504833 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3419150767454874357889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G004082P06AtanDown * q11EdgeS005G004082P06AtanDown) = N3.frac (3419150767454874357889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P06AtanDown ^ 2) = (q11EdgeS005G004082P06AtanDown * q11EdgeS005G004082P06AtanDown) := pow_two q11EdgeS005G004082P06AtanDown
  have hBridge8 : (q11EdgeS005G004082P06AtanDown ^ 2) = N3.frac (3419150767454874357889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082P06AtanDown ^ 2)) = N3.frac (-3419150767454874357889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3419150767454874357889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082P06AtanH1 = N3.frac (2462886971675105505469779817599505085190789552647235459650506850852586251123297377844895942731806523) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b0e171796ef14c27
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G004082P06AtanH2 = N3.frac (1221956882777553998410380453538702009456770175919044899739334911540167775813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0e3a5398594cbf4b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3419150767454874357889 : Int) * (1221956882777553998410380453538702009456770175919044899739334911540167775813 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-4178054813545639696470253026327607175334170674698489638326206182077532153342457431625267679938757 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G004082P06AtanDown ^ 2)) * q11EdgeS005G004082P06AtanH2) = N3.frac (-4178054813545639696470253026327607175334170674698489638326206182077532153342457431625267679938757) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-4178054813545639696470253026327607175334170674698489638326206182077532153342457431625267679938757 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2462886971675105505469779817599505085190789552647235459650506850852586251123297377844895942731806523 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G004082P06AtanDown ^ 2)) * q11EdgeS005G004082P06AtanH2)) = N3.frac (2462886971675105505469779817599505085190789552647235459650506850852586251123297377844895942731806523) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2462886971675105505469779817599505085190789552647235459650506850852586251123297377844895942731806523 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2462886971675105505469779817599505085190789552647235459650506850852586251123297377844895942731806523 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G004082P06AtanDown ^ 2)) * q11EdgeS005G004082P06AtanH2)) = q11EdgeS005G004082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G004082P06AtanDown ^ 2) 1 4 q11EdgeS005G004082P06AtanH2 q11EdgeS005G004082P06AtanH1 q11EdgeS005G004082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_021cb59041ff89ad : q11EdgeS005G004082P06AtanH0 = N3.frac (8939074845691780714764133113284242781769755297295999739315123701572473119331757896887518984746335347120407285935883457837893) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G004082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P06AtanH0_exact : hsum (-q11EdgeS005G004082P06AtanDown ^ 2) 0 6 = q11EdgeS005G004082P06AtanH0 := by
  have hBridge1 : q11EdgeS005G004082P06AtanDown = N3.frac (58473504833) (1099511627776) := by simp only [q11EdgeS005G004082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58473504833 : Int) * (58473504833 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3419150767454874357889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G004082P06AtanDown * q11EdgeS005G004082P06AtanDown) = N3.frac (3419150767454874357889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P06AtanDown ^ 2) = (q11EdgeS005G004082P06AtanDown * q11EdgeS005G004082P06AtanDown) := pow_two q11EdgeS005G004082P06AtanDown
  have hBridge8 : (q11EdgeS005G004082P06AtanDown ^ 2) = N3.frac (3419150767454874357889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082P06AtanDown ^ 2)) = N3.frac (-3419150767454874357889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3419150767454874357889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082P06AtanH0 = N3.frac (8939074845691780714764133113284242781769755297295999739315123701572473119331757896887518984746335347120407285935883457837893) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_021cb59041ff89ad
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G004082P06AtanH1 = N3.frac (2462886971675105505469779817599505085190789552647235459650506850852586251123297377844895942731806523) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b0e171796ef14c27
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3419150767454874357889 : Int) * (2462886971675105505469779817599505085190789552647235459650506850852586251123297377844895942731806523 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-8420981879357548393626817706193362782675274857259732643110968840870890956596842504202164369342238804997204949686606709947 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G004082P06AtanDown ^ 2)) * q11EdgeS005G004082P06AtanH1) = N3.frac (-8420981879357548393626817706193362782675274857259732643110968840870890956596842504202164369342238804997204949686606709947) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-8420981879357548393626817706193362782675274857259732643110968840870890956596842504202164369342238804997204949686606709947 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8939074845691780714764133113284242781769755297295999739315123701572473119331757896887518984746335347120407285935883457837893 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G004082P06AtanDown ^ 2)) * q11EdgeS005G004082P06AtanH1)) = N3.frac (8939074845691780714764133113284242781769755297295999739315123701572473119331757896887518984746335347120407285935883457837893) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8939074845691780714764133113284242781769755297295999739315123701572473119331757896887518984746335347120407285935883457837893 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8939074845691780714764133113284242781769755297295999739315123701572473119331757896887518984746335347120407285935883457837893 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G004082P06AtanDown ^ 2)) * q11EdgeS005G004082P06AtanH1)) = q11EdgeS005G004082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G004082P06AtanDown ^ 2) 0 5 q11EdgeS005G004082P06AtanH1 q11EdgeS005G004082P06AtanH0 q11EdgeS005G004082P06AtanH1_exact hBridge33
theorem q11EdgeS005G004082P06AtanP0_exact : (q11EdgeS005G004082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G004082P06AtanP0 := by
  have hBridge1 : q11EdgeS005G004082P06AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G004082P06AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G004082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d0e09d7cb3b1fb4c : q11EdgeS005G004082P06AtanP1 = N3.frac (3419150767454874357889) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G004082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P06AtanP1_exact : (q11EdgeS005G004082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G004082P06AtanP1 := by
  have hBridge1 : q11EdgeS005G004082P06AtanP1 = N3.frac (3419150767454874357889) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d0e09d7cb3b1fb4c
  have hBridge2 : q11EdgeS005G004082P06AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G004082P06AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082P06AtanDown = N3.frac (58473504833) (1099511627776) := by simp only [q11EdgeS005G004082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (58473504833 : Int) * (58473504833 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3419150767454874357889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G004082P06AtanDown * q11EdgeS005G004082P06AtanDown) = N3.frac (3419150767454874357889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P06AtanDown ^ 2) = (q11EdgeS005G004082P06AtanDown * q11EdgeS005G004082P06AtanDown) := pow_two q11EdgeS005G004082P06AtanDown
  have hBridge10 : (q11EdgeS005G004082P06AtanDown ^ 2) = N3.frac (3419150767454874357889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3419150767454874357889 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3419150767454874357889 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G004082P06AtanP0 * (q11EdgeS005G004082P06AtanDown ^ 2)) = N3.frac (3419150767454874357889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3419150767454874357889 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3419150767454874357889 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G004082P06AtanP0 * (q11EdgeS005G004082P06AtanDown ^ 2)) = q11EdgeS005G004082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P06AtanDown ^ 2) 0 q11EdgeS005G004082P06AtanP0 q11EdgeS005G004082P06AtanP1 q11EdgeS005G004082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b5cc367c8e2d0bdf : q11EdgeS005G004082P06AtanP2 = N3.frac (11690591970587256308536524383190930056536321) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G004082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P06AtanP2_exact : (q11EdgeS005G004082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G004082P06AtanP2 := by
  have hBridge1 : q11EdgeS005G004082P06AtanP2 = N3.frac (11690591970587256308536524383190930056536321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b5cc367c8e2d0bdf
  have hBridge2 : q11EdgeS005G004082P06AtanP1 = N3.frac (3419150767454874357889) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d0e09d7cb3b1fb4c
  have hBridge3 : q11EdgeS005G004082P06AtanDown = N3.frac (58473504833) (1099511627776) := by simp only [q11EdgeS005G004082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (58473504833 : Int) * (58473504833 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3419150767454874357889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G004082P06AtanDown * q11EdgeS005G004082P06AtanDown) = N3.frac (3419150767454874357889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P06AtanDown ^ 2) = (q11EdgeS005G004082P06AtanDown * q11EdgeS005G004082P06AtanDown) := pow_two q11EdgeS005G004082P06AtanDown
  have hBridge10 : (q11EdgeS005G004082P06AtanDown ^ 2) = N3.frac (3419150767454874357889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3419150767454874357889 : Int) * (3419150767454874357889 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (11690591970587256308536524383190930056536321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G004082P06AtanP1 * (q11EdgeS005G004082P06AtanDown ^ 2)) = N3.frac (11690591970587256308536524383190930056536321) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11690591970587256308536524383190930056536321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (11690591970587256308536524383190930056536321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G004082P06AtanP1 * (q11EdgeS005G004082P06AtanDown ^ 2)) = q11EdgeS005G004082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P06AtanDown ^ 2) 1 q11EdgeS005G004082P06AtanP1 q11EdgeS005G004082P06AtanP2 q11EdgeS005G004082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d37f5af697a6f200 : q11EdgeS005G004082P06AtanP3 = N3.frac (39971896508235209363721423379893286408357281404863876482281386369) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G004082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P06AtanP3_exact : (q11EdgeS005G004082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G004082P06AtanP3 := by
  have hBridge1 : q11EdgeS005G004082P06AtanP3 = N3.frac (39971896508235209363721423379893286408357281404863876482281386369) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d37f5af697a6f200
  have hBridge2 : q11EdgeS005G004082P06AtanP2 = N3.frac (11690591970587256308536524383190930056536321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b5cc367c8e2d0bdf
  have hBridge3 : q11EdgeS005G004082P06AtanDown = N3.frac (58473504833) (1099511627776) := by simp only [q11EdgeS005G004082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (58473504833 : Int) * (58473504833 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3419150767454874357889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G004082P06AtanDown * q11EdgeS005G004082P06AtanDown) = N3.frac (3419150767454874357889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P06AtanDown ^ 2) = (q11EdgeS005G004082P06AtanDown * q11EdgeS005G004082P06AtanDown) := pow_two q11EdgeS005G004082P06AtanDown
  have hBridge10 : (q11EdgeS005G004082P06AtanDown ^ 2) = N3.frac (3419150767454874357889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11690591970587256308536524383190930056536321 : Int) * (3419150767454874357889 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (39971896508235209363721423379893286408357281404863876482281386369 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G004082P06AtanP2 * (q11EdgeS005G004082P06AtanDown ^ 2)) = N3.frac (39971896508235209363721423379893286408357281404863876482281386369) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (39971896508235209363721423379893286408357281404863876482281386369 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (39971896508235209363721423379893286408357281404863876482281386369 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G004082P06AtanP2 * (q11EdgeS005G004082P06AtanDown ^ 2)) = q11EdgeS005G004082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P06AtanDown ^ 2) 2 q11EdgeS005G004082P06AtanP2 q11EdgeS005G004082P06AtanP3 q11EdgeS005G004082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_95ecf0b875991486 : q11EdgeS005G004082P06AtanP4 = N3.frac (136669940622759228670162738783598125312687544693818650227320799769718848733415592215041) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G004082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P06AtanP4_exact : (q11EdgeS005G004082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G004082P06AtanP4 := by
  have hBridge1 : q11EdgeS005G004082P06AtanP4 = N3.frac (136669940622759228670162738783598125312687544693818650227320799769718848733415592215041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_95ecf0b875991486
  have hBridge2 : q11EdgeS005G004082P06AtanP3 = N3.frac (39971896508235209363721423379893286408357281404863876482281386369) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d37f5af697a6f200
  have hBridge3 : q11EdgeS005G004082P06AtanDown = N3.frac (58473504833) (1099511627776) := by simp only [q11EdgeS005G004082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (58473504833 : Int) * (58473504833 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3419150767454874357889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G004082P06AtanDown * q11EdgeS005G004082P06AtanDown) = N3.frac (3419150767454874357889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P06AtanDown ^ 2) = (q11EdgeS005G004082P06AtanDown * q11EdgeS005G004082P06AtanDown) := pow_two q11EdgeS005G004082P06AtanDown
  have hBridge10 : (q11EdgeS005G004082P06AtanDown ^ 2) = N3.frac (3419150767454874357889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (39971896508235209363721423379893286408357281404863876482281386369 : Int) * (3419150767454874357889 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (136669940622759228670162738783598125312687544693818650227320799769718848733415592215041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G004082P06AtanP3 * (q11EdgeS005G004082P06AtanDown ^ 2)) = N3.frac (136669940622759228670162738783598125312687544693818650227320799769718848733415592215041) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (136669940622759228670162738783598125312687544693818650227320799769718848733415592215041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (136669940622759228670162738783598125312687544693818650227320799769718848733415592215041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G004082P06AtanP3 * (q11EdgeS005G004082P06AtanDown ^ 2)) = q11EdgeS005G004082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P06AtanDown ^ 2) 3 q11EdgeS005G004082P06AtanP3 q11EdgeS005G004082P06AtanP4 q11EdgeS005G004082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_28433aac61ee4297 : q11EdgeS005G004082P06AtanP5 = N3.frac (467295132368319325847420679247549372359960567447849722321137384517252857701279701035489402533044442082808449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G004082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P06AtanP5_exact : (q11EdgeS005G004082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G004082P06AtanP5 := by
  have hBridge1 : q11EdgeS005G004082P06AtanP5 = N3.frac (467295132368319325847420679247549372359960567447849722321137384517252857701279701035489402533044442082808449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_28433aac61ee4297
  have hBridge2 : q11EdgeS005G004082P06AtanP4 = N3.frac (136669940622759228670162738783598125312687544693818650227320799769718848733415592215041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_95ecf0b875991486
  have hBridge3 : q11EdgeS005G004082P06AtanDown = N3.frac (58473504833) (1099511627776) := by simp only [q11EdgeS005G004082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (58473504833 : Int) * (58473504833 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3419150767454874357889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G004082P06AtanDown * q11EdgeS005G004082P06AtanDown) = N3.frac (3419150767454874357889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P06AtanDown ^ 2) = (q11EdgeS005G004082P06AtanDown * q11EdgeS005G004082P06AtanDown) := pow_two q11EdgeS005G004082P06AtanDown
  have hBridge10 : (q11EdgeS005G004082P06AtanDown ^ 2) = N3.frac (3419150767454874357889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (136669940622759228670162738783598125312687544693818650227320799769718848733415592215041 : Int) * (3419150767454874357889 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (467295132368319325847420679247549372359960567447849722321137384517252857701279701035489402533044442082808449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G004082P06AtanP4 * (q11EdgeS005G004082P06AtanDown ^ 2)) = N3.frac (467295132368319325847420679247549372359960567447849722321137384517252857701279701035489402533044442082808449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (467295132368319325847420679247549372359960567447849722321137384517252857701279701035489402533044442082808449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (467295132368319325847420679247549372359960567447849722321137384517252857701279701035489402533044442082808449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G004082P06AtanP4 * (q11EdgeS005G004082P06AtanDown ^ 2)) = q11EdgeS005G004082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P06AtanDown ^ 2) 4 q11EdgeS005G004082P06AtanP4 q11EdgeS005G004082P06AtanP5 q11EdgeS005G004082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_04154213aaaae97a : q11EdgeS005G004082P06AtanP6 = N3.frac (1597752510465066122752825853611874261634517022708132638266254626519133351576710630566144177473338777370604426609148126004659004161) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G004082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P06AtanP6_exact : (q11EdgeS005G004082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G004082P06AtanP6 := by
  have hBridge1 : q11EdgeS005G004082P06AtanP6 = N3.frac (1597752510465066122752825853611874261634517022708132638266254626519133351576710630566144177473338777370604426609148126004659004161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_04154213aaaae97a
  have hBridge2 : q11EdgeS005G004082P06AtanP5 = N3.frac (467295132368319325847420679247549372359960567447849722321137384517252857701279701035489402533044442082808449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_28433aac61ee4297
  have hBridge3 : q11EdgeS005G004082P06AtanDown = N3.frac (58473504833) (1099511627776) := by simp only [q11EdgeS005G004082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (58473504833 : Int) * (58473504833 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3419150767454874357889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G004082P06AtanDown * q11EdgeS005G004082P06AtanDown) = N3.frac (3419150767454874357889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P06AtanDown ^ 2) = (q11EdgeS005G004082P06AtanDown * q11EdgeS005G004082P06AtanDown) := pow_two q11EdgeS005G004082P06AtanDown
  have hBridge10 : (q11EdgeS005G004082P06AtanDown ^ 2) = N3.frac (3419150767454874357889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (467295132368319325847420679247549372359960567447849722321137384517252857701279701035489402533044442082808449 : Int) * (3419150767454874357889 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1597752510465066122752825853611874261634517022708132638266254626519133351576710630566144177473338777370604426609148126004659004161 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G004082P06AtanP5 * (q11EdgeS005G004082P06AtanDown ^ 2)) = N3.frac (1597752510465066122752825853611874261634517022708132638266254626519133351576710630566144177473338777370604426609148126004659004161) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1597752510465066122752825853611874261634517022708132638266254626519133351576710630566144177473338777370604426609148126004659004161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1597752510465066122752825853611874261634517022708132638266254626519133351576710630566144177473338777370604426609148126004659004161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G004082P06AtanP5 * (q11EdgeS005G004082P06AtanDown ^ 2)) = q11EdgeS005G004082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P06AtanDown ^ 2) 5 q11EdgeS005G004082P06AtanP5 q11EdgeS005G004082P06AtanP6 q11EdgeS005G004082P06AtanP5_exact hBridge19
def q11EdgeS005G004082P06AtanSeries : QI := ⟨((8214756689624156514462923948768715495806133661070891281473745947658604777075348285941114709036513751355977964575452972944513822945998642968106030161572039996727 : Rat) / (45045 * 2 ^ 520)), ((8214756689764776325355398577166603697734068179291608281858556189276273986745156022822068274113314120466202937914594536735475956500556160300585905026834109057737 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G004082P06AtanShifted : QI := ⟨((4395627693454598641794444018331930771187230836230886491433815127402991421198575934835372570830957245734568227152226618755700803072789439707587940526682856317177461786665003399 : Rat) / (4295825958251953125 * 2 ^ 520)), ((4395627693468009192026539683214444915754653153708621854236007048132878849657360166345531715973793605328730755414625985536927385209056793965434966857126172326846517449237223033 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G004082P06AtanPositive : QI := ⟨((4395627693454598641794444018331930771187230836230886491433815127402991421198575934835372570830957245734568227152226618755700803072789439707587940526682856317177461786665003399 : Rat) / (4295825958251953125 * 2 ^ 520)), ((4395627693468009192026539683214444915754653153708621854236007048132878849657360166345531715973793605328730755414625985536927385209056793965434966857126172326846517449237223033 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G004082P06AtanValue : QI := ⟨((327775360857 : Rat) / 1099511627776), ((327775360859 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_f12d1c848e922dde : q11EdgeS005G004082P06AtanSeries.lo = N3.frac (8214756689624156514462923948768715495806133661070891281473745947658604777075348285941114709036513751355977964575452972944513822945998642968106030161572039996727) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G004082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_98604ce8ff6d17a4 : q11EdgeS005G004082P06AtanSeries.hi = N3.frac (8214756689764776325355398577166603697734068179291608281858556189276273986745156022822068274113314120466202937914594536735475956500556160300585905026834109057737) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G004082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P06AtanSeries_exact : atser q11EdgeS005G004082P06AtanRatio = q11EdgeS005G004082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G004082P06AtanRatio q11EdgeS005G004082P06AtanDown q11EdgeS005G004082P06AtanUp q11EdgeS005G004082P06AtanH0 q11EdgeS005G004082P06AtanP6 q11EdgeS005G004082P06AtanSeries
    q11EdgeS005G004082P06AtanDown_exact q11EdgeS005G004082P06AtanUp_exact q11EdgeS005G004082P06AtanH0_exact q11EdgeS005G004082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G004082P06AtanDown = N3.frac (58473504833) (1099511627776) := by simp only [q11EdgeS005G004082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G004082P06AtanUp = N3.frac (29236752417) (549755813888) := by simp only [q11EdgeS005G004082P06AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G004082P06AtanH0 = N3.frac (8939074845691780714764133113284242781769755297295999739315123701572473119331757896887518984746335347120407285935883457837893) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_021cb59041ff89ad
  have hBridge7 : q11EdgeS005G004082P06AtanP6 = N3.frac (1597752510465066122752825853611874261634517022708132638266254626519133351576710630566144177473338777370604426609148126004659004161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_04154213aaaae97a
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (58473504833 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G004082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (58473504833 : Int) * (8939074845691780714764133113284242781769755297295999739315123701572473119331757896887518984746335347120407285935883457837893 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (522699036192107068853136732054681506802559150669664992588409625873890856643008131114038257011944093198883868067100294300008788066036869 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G004082P06AtanDown * q11EdgeS005G004082P06AtanH0) = N3.frac (522699036192107068853136732054681506802559150669664992588409625873890856643008131114038257011944093198883868067100294300008788066036869) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (58473504833 : Int) * (1597752510465066122752825853611874261634517022708132638266254626519133351576710630566144177473338777370604426609148126004659004161 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (93426189142616927006451933815581280143874237606944764572066880644575154000392277226651909087662084727226348971461216747946321260325200610113 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G004082P06AtanDown * q11EdgeS005G004082P06AtanP6) = N3.frac (93426189142616927006451933815581280143874237606944764572066880644575154000392277226651909087662084727226348971461216747946321260325200610113) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (93426189142616927006451933815581280143874237606944764572066880644575154000392277226651909087662084727226348971461216747946321260325200610113 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (93426189142616927006451933815581280143874237606944764572066880644575154000392277226651909087662084727226348971461216747946321260325200610113 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G004082P06AtanDown * q11EdgeS005G004082P06AtanP6) / (13 : Rat)) = N3.frac (93426189142616927006451933815581280143874237606944764572066880644575154000392277226651909087662084727226348971461216747946321260325200610113) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((522699036192107068853136732054681506802559150669664992588409625873890856643008131114038257011944093198883868067100294300008788066036869 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (93426189142616927006451933815581280143874237606944764572066880644575154000392277226651909087662084727226348971461216747946321260325200610113 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8214756689624156514462923948768715495806133661070891281473745947658604777075348285941114709036513751355977964575452972944513822945998642968106030161572039996727 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G004082P06AtanDown * q11EdgeS005G004082P06AtanH0) - ((q11EdgeS005G004082P06AtanDown * q11EdgeS005G004082P06AtanP6) / (13 : Rat))) = N3.frac (8214756689624156514462923948768715495806133661070891281473745947658604777075348285941114709036513751355977964575452972944513822945998642968106030161572039996727) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((522699036192107068853136732054681506802559150669664992588409625873890856643008131114038257011944093198883868067100294300008788066036869 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (93426189142616927006451933815581280143874237606944764572066880644575154000392277226651909087662084727226348971461216747946321260325200610113 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8214756689624157161906414707104019650518035003049162678522212563785823261498831152846931931754994932053707942073700132623112195172230706236112364215212268079817 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G004082P06AtanDown * q11EdgeS005G004082P06AtanH0) + ((q11EdgeS005G004082P06AtanDown * q11EdgeS005G004082P06AtanP6) / (13 : Rat))) = N3.frac (8214756689624157161906414707104019650518035003049162678522212563785823261498831152846931931754994932053707942073700132623112195172230706236112364215212268079817) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((29236752417 : Int) * 1099511627776 - (58473504833 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G004082P06AtanUp - q11EdgeS005G004082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((8214756689624157161906414707104019650518035003049162678522212563785823261498831152846931931754994932053707942073700132623112195172230706236112364215212268079817 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8214756689764776325355398577166603697734068179291608281858556189276273986745156022822068274113314120466202937914594536735475956500556160300585905026834109057737 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G004082P06AtanDown * q11EdgeS005G004082P06AtanH0) + ((q11EdgeS005G004082P06AtanDown * q11EdgeS005G004082P06AtanP6) / (13 : Rat))) + (q11EdgeS005G004082P06AtanUp - q11EdgeS005G004082P06AtanDown)) = N3.frac (8214756689764776325355398577166603697734068179291608281858556189276273986745156022822068274113314120466202937914594536735475956500556160300585905026834109057737) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G004082P06AtanSeries.lo = N3.frac (8214756689624156514462923948768715495806133661070891281473745947658604777075348285941114709036513751355977964575452972944513822945998642968106030161572039996727) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f12d1c848e922dde
  have hBridge52 : q11EdgeS005G004082P06AtanSeries.hi = N3.frac (8214756689764776325355398577166603697734068179291608281858556189276273986745156022822068274113314120466202937914594536735475956500556160300585905026834109057737) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_98604ce8ff6d17a4
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (8214756689624156514462923948768715495806133661070891281473745947658604777075348285941114709036513751355977964575452972944513822945998642968106030161572039996727 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (8214756689624156514462923948768715495806133661070891281473745947658604777075348285941114709036513751355977964575452972944513822945998642968106030161572039996727 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G004082P06AtanDown * q11EdgeS005G004082P06AtanH0) - ((q11EdgeS005G004082P06AtanDown * q11EdgeS005G004082P06AtanP6) / (13 : Rat))) = q11EdgeS005G004082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (8214756689764776325355398577166603697734068179291608281858556189276273986745156022822068274113314120466202937914594536735475956500556160300585905026834109057737 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (8214756689764776325355398577166603697734068179291608281858556189276273986745156022822068274113314120466202937914594536735475956500556160300585905026834109057737 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G004082P06AtanDown * q11EdgeS005G004082P06AtanH0) + ((q11EdgeS005G004082P06AtanDown * q11EdgeS005G004082P06AtanP6) / (13 : Rat))) + (q11EdgeS005G004082P06AtanUp - q11EdgeS005G004082P06AtanDown)) = q11EdgeS005G004082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_df7f91e8f5dccb93 : q11EdgeS005G004082P06AtanShifted.lo = N3.frac (4395627693454598641794444018331930771187230836230886491433815127402991421198575934835372570830957245734568227152226618755700803072789439707587940526682856317177461786665003399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G004082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0422f37cfd6fda1d : q11EdgeS005G004082P06AtanShifted.hi = N3.frac (4395627693468009192026539683214444915754653153708621854236007048132878849657360166345531715973793605328730755414625985536927385209056793965434966857126172326846517449237223033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G004082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P06AtanShifted_exact : atanS q11EdgeS005G004082P06AtanReduced = q11EdgeS005G004082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G004082P06AtanReduced q11EdgeS005G004082P06AtanRatio q11EdgeS005G004082P06AtanIndex q11EdgeS005G004082P06AtanSeries q11EdgeS005G004082P06AtanShifted
    q11EdgeS005G004082P06AtanIndex_exact q11EdgeS005G004082P06AtanRatio_exact q11EdgeS005G004082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G004082P06AtanSeries.lo = N3.frac (8214756689624156514462923948768715495806133661070891281473745947658604777075348285941114709036513751355977964575452972944513822945998642968106030161572039996727) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f12d1c848e922dde
  have hBridge9 : q11EdgeS005G004082P06AtanSeries.hi = N3.frac (8214756689764776325355398577166603697734068179291608281858556189276273986745156022822068274113314120466202937914594536735475956500556160300585905026834109057737) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_98604ce8ff6d17a4
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (8214756689624156514462923948768715495806133661070891281473745947658604777075348285941114709036513751355977964575452972944513822945998642968106030161572039996727 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (4395627693454598641794444018331930771187230836230886491433815127402991421198575934835372570830957245734568227152226618755700803072789439707587940526682856317177461786665003399 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G004082P06AtanSeries.lo) = N3.frac (4395627693454598641794444018331930771187230836230886491433815127402991421198575934835372570830957245734568227152226618755700803072789439707587940526682856317177461786665003399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (8214756689764776325355398577166603697734068179291608281858556189276273986745156022822068274113314120466202937914594536735475956500556160300585905026834109057737 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (4395627693468009192026539683214444915754653153708621854236007048132878849657360166345531715973793605328730755414625985536927385209056793965434966857126172326846517449237223033 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G004082P06AtanSeries.hi) = N3.frac (4395627693468009192026539683214444915754653153708621854236007048132878849657360166345531715973793605328730755414625985536927385209056793965434966857126172326846517449237223033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G004082P06AtanShifted.lo = N3.frac (4395627693454598641794444018331930771187230836230886491433815127402991421198575934835372570830957245734568227152226618755700803072789439707587940526682856317177461786665003399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_df7f91e8f5dccb93
  have hBridge21 : q11EdgeS005G004082P06AtanShifted.hi = N3.frac (4395627693468009192026539683214444915754653153708621854236007048132878849657360166345531715973793605328730755414625985536927385209056793965434966857126172326846517449237223033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0422f37cfd6fda1d
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (4395627693454598641794444018331930771187230836230886491433815127402991421198575934835372570830957245734568227152226618755700803072789439707587940526682856317177461786665003399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4395627693454598641794444018331930771187230836230886491433815127402991421198575934835372570830957245734568227152226618755700803072789439707587940526682856317177461786665003399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G004082P06AtanSeries.lo) = q11EdgeS005G004082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (4395627693468009192026539683214444915754653153708621854236007048132878849657360166345531715973793605328730755414625985536927385209056793965434966857126172326846517449237223033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4395627693468009192026539683214444915754653153708621854236007048132878849657360166345531715973793605328730755414625985536927385209056793965434966857126172326846517449237223033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G004082P06AtanSeries.hi) = q11EdgeS005G004082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G004082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_455850a6cff3d32b : q11EdgeS005G004082P06AtanPositive.lo = N3.frac (4395627693454598641794444018331930771187230836230886491433815127402991421198575934835372570830957245734568227152226618755700803072789439707587940526682856317177461786665003399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G004082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0a4507760464799b : q11EdgeS005G004082P06AtanPositive.hi = N3.frac (4395627693468009192026539683214444915754653153708621854236007048132878849657360166345531715973793605328730755414625985536927385209056793965434966857126172326846517449237223033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G004082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P06AtanPositive_exact : atanP q11EdgeS005G004082P06AtanMagnitude = q11EdgeS005G004082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G004082P06AtanMagnitude q11EdgeS005G004082P06AtanReduced q11EdgeS005G004082P06AtanShifted q11EdgeS005G004082P06AtanPositive
    q11EdgeS005G004082P06AtanReduced_exact q11EdgeS005G004082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G004082P06AtanMagnitude = N3.frac (185019142028558840409) (602145398237500000000) := by simp only [q11EdgeS005G004082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (602145398237500000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (185019142028558840409 : Int) * 1 ≤ (1 : Int) * 602145398237500000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G004082P06AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G004082P06AtanShifted.lo = N3.frac (4395627693454598641794444018331930771187230836230886491433815127402991421198575934835372570830957245734568227152226618755700803072789439707587940526682856317177461786665003399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_df7f91e8f5dccb93
  have hBridge10 : q11EdgeS005G004082P06AtanShifted.hi = N3.frac (4395627693468009192026539683214444915754653153708621854236007048132878849657360166345531715973793605328730755414625985536927385209056793965434966857126172326846517449237223033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0422f37cfd6fda1d
  have hBridge11 : q11EdgeS005G004082P06AtanPositive.lo = N3.frac (4395627693454598641794444018331930771187230836230886491433815127402991421198575934835372570830957245734568227152226618755700803072789439707587940526682856317177461786665003399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_455850a6cff3d32b
  have hBridge12 : q11EdgeS005G004082P06AtanPositive.hi = N3.frac (4395627693468009192026539683214444915754653153708621854236007048132878849657360166345531715973793605328730755414625985536927385209056793965434966857126172326846517449237223033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0a4507760464799b
  have hInt13 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (4395627693454598641794444018331930771187230836230886491433815127402991421198575934835372570830957245734568227152226618755700803072789439707587940526682856317177461786665003399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4395627693454598641794444018331930771187230836230886491433815127402991421198575934835372570830957245734568227152226618755700803072789439707587940526682856317177461786665003399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G004082P06AtanShifted.lo = q11EdgeS005G004082P06AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (4395627693468009192026539683214444915754653153708621854236007048132878849657360166345531715973793605328730755414625985536927385209056793965434966857126172326846517449237223033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4395627693468009192026539683214444915754653153708621854236007048132878849657360166345531715973793605328730755414625985536927385209056793965434966857126172326846517449237223033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G004082P06AtanShifted.hi = q11EdgeS005G004082P06AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G004082P06AtanValue_exact : atanI q11EdgeS005G004082P06AtanArgument = q11EdgeS005G004082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G004082P06AtanArgument q11EdgeS005G004082P06AtanMagnitude q11EdgeS005G004082P06AtanPositive q11EdgeS005G004082P06AtanValue
    q11EdgeS005G004082P06AtanMagnitude_exact q11EdgeS005G004082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G004082P06AtanArgument = N3.frac (185019142028558840409) (602145398237500000000) := by simp only [q11EdgeS005G004082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (602145398237500000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 602145398237500000000 ≤ (185019142028558840409 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G004082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G004082P06AtanPositive.lo = N3.frac (4395627693454598641794444018331930771187230836230886491433815127402991421198575934835372570830957245734568227152226618755700803072789439707587940526682856317177461786665003399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_455850a6cff3d32b
  have hBridge10 : q11EdgeS005G004082P06AtanPositive.hi = N3.frac (4395627693468009192026539683214444915754653153708621854236007048132878849657360166345531715973793605328730755414625985536927385209056793965434966857126172326846517449237223033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0a4507760464799b
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (327775360857 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (4395627693454598641794444018331930771187230836230886491433815127402991421198575934835372570830957245734568227152226618755700803072789439707587940526682856317177461786665003399 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1923039567190326985351582117551738407172476589350975976316270605055857544259427151222985937684127335759494013735916410748577990613059480759540979226823014916075137647062810624 rfl
  have hInt13 : (4395627693454598641794444018331930771187230836230886491433815127402991421198575934835372570830957245734568227152226618755700803072789439707587940526682856317177461786665003399 : Int) * 1099511627776 < ((327775360857 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12821948426077844068122830871808181973987387507050009367911215362533177141645429381248704193197907940126675054916677929112441141497881272249177373299521177083924862352937189375 rfl
  have hBridge14 : (rdn q11EdgeS005G004082P06AtanPositive.lo) = N3.frac (327775360857) 1099511627776 := root129_rdn_cert (327775360857 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((327775360859 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (4395627693468009192026539683214444915754653153708621854236007048132878849657360166345531715973793605328730755414625985536927385209056793965434966857126172326846517449237223033 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1923107488985475026603296020862517696387675885745950094563269115423420172050882975563945569777808257167657570101423073415840983276347069537685076190863169527606546583789764607 rfl
  have hInt17 : (4395627693468009192026539683214444915754653153708621854236007048132878849657360166345531715973793605328730755414625985536927385209056793965434966857126172326846517449237223033 : Int) * 1099511627776 ≤ (327775360859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12821880504282696026871116968497402684772188210655035249664216852165614513853973556907744561104227018718511498551171266445178148834593683471033276335481022472393453416210235392 rfl
  have hBridge18 : (rup q11EdgeS005G004082P06AtanPositive.hi) = N3.frac (327775360859) 1099511627776 := root129_rup_cert (327775360859 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G004082P06AtanValue.lo = N3.frac (327775360857) (1099511627776) := by simp only [q11EdgeS005G004082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G004082P06AtanValue.hi = N3.frac (327775360859) (1099511627776) := by simp only [q11EdgeS005G004082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (327775360857 : Int) * 1099511627776 = (327775360857 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G004082P06AtanPositive.lo) = q11EdgeS005G004082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (327775360859 : Int) * 1099511627776 = (327775360859 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G004082P06AtanPositive.hi) = q11EdgeS005G004082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G004082P06 : EV := ⟨⟨((6473659941 : Rat) / 137438953472), ((51789279683 : Rat) / 1099511627776)⟩, ⟨((182169046077 : Rat) / 1099511627776), ((45542261629 : Rat) / 274877906944)⟩, ⟨((327775360857 : Rat) / 1099511627776), ((327775360859 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G004082P06AtU_exact : edge q11EdgeS005G004082P06U q11EdgeS005G004082Y = q11EdgeS005G004082P06 := by
  refine q11Edge082_exact q11EdgeS005G004082P06U q11EdgeS005G004082Y q11EdgeS005G004082P06LogArgument q11EdgeS005G004082P06AtanArgument q11EdgeS005G004082P06LogValue q11EdgeS005G004082P06AtanValue q11EdgeS005G004082P06
    q11EdgeS005G004082P06LogArgument_exact q11EdgeS005G004082P06AtanArgument_exact q11EdgeS005G004082P06LogValue_exact q11EdgeS005G004082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G004082P06U = N3.frac (185019142028558840409) (533749224457869205000) := by simp only [q11EdgeS005G004082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (1 : Int) := by decide +kernel
  have hInt17 : 0 < (533749224457869205000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 533749224457869205000 ≤ (185019142028558840409 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G004082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (106749844891573841 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 106749844891573841 ≤ (120429079647500000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G004082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G004082P06LogValue.lo = N3.frac (182169046077) (549755813888) := by simp only [q11EdgeS005G004082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G004082P06LogValue.hi = N3.frac (45542261629) (137438953472) := by simp only [q11EdgeS005G004082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (182169046077 : Int) * (1099511627776 : Int) = (182169046077 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P06LogValue.lo) = N3.frac (182169046077) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (45542261629 : Int) * (274877906944 : Int) = (45542261629 : Int) * 2 * 137438953472 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P06LogValue.hi) = N3.frac (45542261629) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G004082P06AtanValue.lo = N3.frac (327775360857) (1099511627776) := by simp only [q11EdgeS005G004082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G004082P06AtanValue.hi = N3.frac (327775360859) (1099511627776) := by simp only [q11EdgeS005G004082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((182169046077 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-917342581699 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P06LogValue.lo) - (1 : Rat)) = N3.frac (-917342581699) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (586863478607849360722053038080000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (185019142028558840409 : Int) * (-917342581699 : Int) * (586863478607849360722053038080000 : Int) = (-169725937412212122649121785074891 : Int) * 533749224457869205000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G004082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P06LogValue.lo) - (1 : Rat))) = N3.frac (-169725937412212122649121785074891) (586863478607849360722053038080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (3667896741299058504512831488 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (120429079647500000 : Int) * (327775360857 : Int) * (3667896741299058504512831488 : Int) = (1233552657472990839309609375 : Int) * 106749844891573841 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G004082Y * q11EdgeS005G004082P06AtanValue.lo) = N3.frac (1233552657472990839309609375) (3667896741299058504512831488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (586863478607849360722053038080000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (3667896741299058504512831488 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (586863478607849360722053038080000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-169725937412212122649121785074891 : Int) * 3667896741299058504512831488 + (1233552657472990839309609375 : Int) * 586863478607849360722053038080000) * (586863478607849360722053038080000 : Int) = (27642487783466411640415714925109 : Int) * 586863478607849360722053038080000 * 3667896741299058504512831488 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G004082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G004082Y * q11EdgeS005G004082P06AtanValue.lo)) = N3.frac (27642487783466411640415714925109) (586863478607849360722053038080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((45542261629 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-229335645315 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P06LogValue.hi) - (1 : Rat)) = N3.frac (-229335645315) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (29343173930392468036102651904000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (185019142028558840409 : Int) * (-229335645315 : Int) * (29343173930392468036102651904000 : Int) = (-8486296866549435964929222706767 : Int) * 533749224457869205000 * 274877906944 := by decide +kernel
  have hBridge67 : (q11EdgeS005G004082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P06LogValue.hi) - (1 : Rat))) = N3.frac (-8486296866549435964929222706767) (29343173930392468036102651904000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (3667896741299058504512831488 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (120429079647500000 : Int) * (327775360859 : Int) * (3667896741299058504512831488 : Int) = (1233552657480517656787578125 : Int) * 106749844891573841 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G004082Y * q11EdgeS005G004082P06AtanValue.hi) = N3.frac (1233552657480517656787578125) (3667896741299058504512831488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (29343173930392468036102651904000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (3667896741299058504512831488 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (29343173930392468036102651904000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-8486296866549435964929222706767 : Int) * 3667896741299058504512831488 + (1233552657480517656787578125 : Int) * 29343173930392468036102651904000) * (29343173930392468036102651904000 : Int) = (1382124393294705289371402293233 : Int) * 29343173930392468036102651904000 * 3667896741299058504512831488 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G004082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G004082Y * q11EdgeS005G004082P06AtanValue.hi)) = N3.frac (1382124393294705289371402293233) (29343173930392468036102651904000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (586863478607849360722053038080000 : Nat) := by decide +kernel
  have hInt79 : (51789279528 : Int) * 586863478607849360722053038080000 ≤ (27642487783466411640415714925109 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (27642487783466411640415714925109 : Int) * 1099511627776 < ((51789279528 : Int)+1) * 586863478607849360722053038080000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G004082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G004082Y * q11EdgeS005G004082P06AtanValue.lo))) = N3.frac (51789279528) 1099511627776 := root129_rdn_cert (51789279528 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (29343173930392468036102651904000 : Nat) := by decide +kernel
  have hInt83 : ((51789279683 : Int)-1) * 29343173930392468036102651904000 < (1382124393294705289371402293233 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (1382124393294705289371402293233 : Int) * 1099511627776 ≤ (51789279683 : Int) * 29343173930392468036102651904000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G004082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G004082Y * q11EdgeS005G004082P06AtanValue.hi))) = N3.frac (51789279683) 1099511627776 := root129_rup_cert (51789279683 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G004082P06.g.lo = N3.frac (6473659941) (137438953472) := by simp only [q11EdgeS005G004082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (51789279528 : Int) * 137438953472 = (6473659941 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G004082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G004082Y * q11EdgeS005G004082P06AtanValue.lo))) = q11EdgeS005G004082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G004082P06.g.hi = N3.frac (51789279683) (1099511627776) := by simp only [q11EdgeS005G004082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (51789279683 : Int) * 1099511627776 = (51789279683 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G004082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G004082Y * q11EdgeS005G004082P06AtanValue.hi))) = q11EdgeS005G004082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G004082P06.l.lo = N3.frac (182169046077) (1099511627776) := by simp only [q11EdgeS005G004082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (182169046077 : Int) * 1099511627776 = (182169046077 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P06LogValue.lo) = q11EdgeS005G004082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G004082P06.l.hi = N3.frac (45542261629) (274877906944) := by simp only [q11EdgeS005G004082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (45542261629 : Int) * 274877906944 = (45542261629 : Int) * 274877906944 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P06LogValue.hi) = q11EdgeS005G004082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G004082P06.a.lo = N3.frac (327775360857) (1099511627776) := by simp only [q11EdgeS005G004082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (327775360857 : Int) * 1099511627776 = (327775360857 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G004082P06AtanValue.lo = q11EdgeS005G004082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G004082P06.a.hi = N3.frac (327775360859) (1099511627776) := by simp only [q11EdgeS005G004082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (327775360859 : Int) * 1099511627776 = (327775360859 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G004082P06AtanValue.hi = q11EdgeS005G004082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G004082P06_exact : edge (q11EdgeS005G004082X - pinnedEdge 6) q11EdgeS005G004082Y = q11EdgeS005G004082P06 := by
  rw [q11EdgeS005G004082P06U_exact]
  exact q11EdgeS005G004082P06AtU_exact

end Li2Lean.P0.Q11Data
end
