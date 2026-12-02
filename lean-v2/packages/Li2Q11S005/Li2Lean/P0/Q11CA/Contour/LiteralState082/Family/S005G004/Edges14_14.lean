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

def q11EdgeS005G004082E0U : Rat := ((718768366486428045409 : Rat) / 533749224457869205000)
def q11EdgeS005G004082E0LogArgument : Rat := ((879207045280165607093419956748420165977281 : Rat) / 284888234609376841934138048887332025000000)
def q11EdgeS005G004082E0AtanArgument : Rat := ((718768366486428045409 : Rat) / 602145398237500000000)
theorem q11EdgeS005G004082E0U_exact : q11EdgeS005G004082X = q11EdgeS005G004082E0U := by
  have hBridge1 : q11EdgeS005G004082X = N3.frac (718768366486428045409) (533749224457869205000) := by simp only [q11EdgeS005G004082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082E0U = N3.frac (718768366486428045409) (533749224457869205000) := by simp only [q11EdgeS005G004082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (718768366486428045409 : Int) * 533749224457869205000 = (718768366486428045409 : Int) * 533749224457869205000 := by decide +kernel
  have hBridge6 : q11EdgeS005G004082X = q11EdgeS005G004082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS005G004082E0LogArgument_exact : q11EdgeS005G004082E0U ^ 2 + q11EdgeS005G004082Y ^ 2 = q11EdgeS005G004082E0LogArgument := by
  have hBridge1 : q11EdgeS005G004082E0U = N3.frac (718768366486428045409) (533749224457869205000) := by simp only [q11EdgeS005G004082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (284888234609376841934138048887332025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (718768366486428045409 : Int) * (718768366486428045409 : Int) * (284888234609376841934138048887332025000000 : Int) = (516627964661568138987013706748420165977281 : Int) * 533749224457869205000 * 533749224457869205000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082E0U * q11EdgeS005G004082E0U) = N3.frac (516627964661568138987013706748420165977281) (284888234609376841934138048887332025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082E0U ^ 2) = (q11EdgeS005G004082E0U * q11EdgeS005G004082E0U) := pow_two q11EdgeS005G004082E0U
  have hBridge8 : (q11EdgeS005G004082E0U ^ 2) = N3.frac (516627964661568138987013706748420165977281) (284888234609376841934138048887332025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((516627964661568138987013706748420165977281 : Int) * 11395529384375073677365521955493281 + (14503163224743898724256250000000000 : Int) * 284888234609376841934138048887332025000000) * (284888234609376841934138048887332025000000 : Int) = (879207045280165607093419956748420165977281 : Int) * 284888234609376841934138048887332025000000 * 11395529384375073677365521955493281 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G004082E0U ^ 2) + (q11EdgeS005G004082Y ^ 2)) = N3.frac (879207045280165607093419956748420165977281) (284888234609376841934138048887332025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G004082E0LogArgument = N3.frac (879207045280165607093419956748420165977281) (284888234609376841934138048887332025000000) := by simp only [q11EdgeS005G004082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (284888234609376841934138048887332025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (284888234609376841934138048887332025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (879207045280165607093419956748420165977281 : Int) * 284888234609376841934138048887332025000000 = (879207045280165607093419956748420165977281 : Int) * 284888234609376841934138048887332025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G004082E0U ^ 2) + (q11EdgeS005G004082Y ^ 2)) = q11EdgeS005G004082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G004082E0AtanArgument_exact : q11EdgeS005G004082E0U / q11EdgeS005G004082Y = q11EdgeS005G004082E0AtanArgument := by
  have hBridge1 : q11EdgeS005G004082E0U = N3.frac (718768366486428045409) (533749224457869205000) := by simp only [q11EdgeS005G004082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082Y = N3.frac (120429079647500000) (106749844891573841) := by simp only [q11EdgeS005G004082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (120429079647500000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (718768366486428045409 : Int) * 106749844891573841 * (602145398237500000000 : Int) = (718768366486428045409 : Int) * 533749224457869205000 * (120429079647500000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082E0U / q11EdgeS005G004082Y) = N3.frac (718768366486428045409) (602145398237500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G004082E0AtanArgument = N3.frac (718768366486428045409) (602145398237500000000) := by simp only [q11EdgeS005G004082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (718768366486428045409 : Int) * 602145398237500000000 = (718768366486428045409 : Int) * 602145398237500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G004082E0U / q11EdgeS005G004082Y) = q11EdgeS005G004082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G004082E0LogK : Int := 2
def q11EdgeS005G004082E0LogDown : Rat := ((848313699961 : Rat) / 1099511627776)
def q11EdgeS005G004082E0LogUp : Rat := ((424156849981 : Rat) / 549755813888)
def q11EdgeS005G004082E0LogY : Rat := ((-251197927815 : Rat) / 1947825327737)
theorem q11EdgeS005G004082E0LogK_exact : logRed q11EdgeS005G004082E0LogArgument = q11EdgeS005G004082E0LogK := by
  have hBridge1 : q11EdgeS005G004082E0LogArgument = N3.frac (879207045280165607093419956748420165977281) (284888234609376841934138048887332025000000) := by simp only [q11EdgeS005G004082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (284888234609376841934138048887332025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-86634758023408603545752347329285527370879 : Int) * 879207045280165607093419956748420165977281 + (267367621287566274261777668547285691710943 : Int) * 284888234609376841934138048887332025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G004082E0LogArgument.num = (879207045280165607093419956748420165977281 : Int) ∧ q11EdgeS005G004082E0LogArgument.den = (284888234609376841934138048887332025000000 : Nat) := N3.canonical hInt2 (-86634758023408603545752347329285527370879) (267367621287566274261777668547285691710943) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 879207045280165607093419956748420165977281 := by decide +kernel
  have hInt6 : (879207045280165607093419956748420165977281 : Nat) < 2 ^ (139 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 879207045280165607093419956748420165977281 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 137 ≤ 284888234609376841934138048887332025000000 := by decide +kernel
  have hInt9 : (284888234609376841934138048887332025000000 : Nat) < 2 ^ (137 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 284888234609376841934138048887332025000000 = 137 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (284888234609376841934138048887332025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1139552938437507367736552195549328100000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (879207045280165607093419956748420165977281 : Int) * 1 * (1139552938437507367736552195549328100000000 : Int) = (879207045280165607093419956748420165977281 : Int) * 284888234609376841934138048887332025000000 * (4 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G004082E0LogArgument / pow2z (2 : Int)) = N3.frac (879207045280165607093419956748420165977281) (1139552938437507367736552195549328100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1139552938437507367736552195549328100000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (879207045280165607093419956748420165977281 : Int) * 3 ≤ (4 : Int) * 1139552938437507367736552195549328100000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G004082E0LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (1139552938437507367736552195549328100000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 1139552938437507367736552195549328100000000 ≤ (879207045280165607093419956748420165977281 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G004082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 137 = 2 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G004082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G004082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 879207045280165607093419956748420165977281 : Int) - (Nat.log2 284888234609376841934138048887332025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G004082E0LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS005G004082E0LogDown_exact : rdn (q11EdgeS005G004082E0LogArgument / pow2z q11EdgeS005G004082E0LogK) = q11EdgeS005G004082E0LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G004082E0LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G004082E0LogK]
  have hBridge8 : pow2z q11EdgeS005G004082E0LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082E0LogArgument = N3.frac (879207045280165607093419956748420165977281) (284888234609376841934138048887332025000000) := by simp only [q11EdgeS005G004082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (284888234609376841934138048887332025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1139552938437507367736552195549328100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (879207045280165607093419956748420165977281 : Int) * 1 * (1139552938437507367736552195549328100000000 : Int) = (879207045280165607093419956748420165977281 : Int) * 284888234609376841934138048887332025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082E0LogArgument / pow2z q11EdgeS005G004082E0LogK) = N3.frac (879207045280165607093419956748420165977281) (1139552938437507367736552195549328100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1139552938437507367736552195549328100000000 : Nat) := by decide +kernel
  have hInt17 : (848313699961 : Int) * 1139552938437507367736552195549328100000000 ≤ (879207045280165607093419956748420165977281 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (879207045280165607093419956748420165977281 : Int) * 1099511627776 < ((848313699961 : Int)+1) * 1139552938437507367736552195549328100000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G004082E0LogArgument / pow2z q11EdgeS005G004082E0LogK)) = N3.frac (848313699961) 1099511627776 := root129_rdn_cert (848313699961 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G004082E0LogDown = N3.frac (848313699961) (1099511627776) := by simp only [q11EdgeS005G004082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (848313699961 : Int) * 1099511627776 = (848313699961 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G004082E0LogArgument / pow2z q11EdgeS005G004082E0LogK)) = q11EdgeS005G004082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G004082E0LogUp_exact : rup (q11EdgeS005G004082E0LogArgument / pow2z q11EdgeS005G004082E0LogK) = q11EdgeS005G004082E0LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G004082E0LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G004082E0LogK]
  have hBridge8 : pow2z q11EdgeS005G004082E0LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082E0LogArgument = N3.frac (879207045280165607093419956748420165977281) (284888234609376841934138048887332025000000) := by simp only [q11EdgeS005G004082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (284888234609376841934138048887332025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1139552938437507367736552195549328100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (879207045280165607093419956748420165977281 : Int) * 1 * (1139552938437507367736552195549328100000000 : Int) = (879207045280165607093419956748420165977281 : Int) * 284888234609376841934138048887332025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082E0LogArgument / pow2z q11EdgeS005G004082E0LogK) = N3.frac (879207045280165607093419956748420165977281) (1139552938437507367736552195549328100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1139552938437507367736552195549328100000000 : Nat) := by decide +kernel
  have hInt17 : ((848313699962 : Int)-1) * 1139552938437507367736552195549328100000000 < (879207045280165607093419956748420165977281 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (879207045280165607093419956748420165977281 : Int) * 1099511627776 ≤ (848313699962 : Int) * 1139552938437507367736552195549328100000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G004082E0LogArgument / pow2z q11EdgeS005G004082E0LogK)) = N3.frac (848313699962) 1099511627776 := root129_rup_cert (848313699962 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G004082E0LogUp = N3.frac (424156849981) (549755813888) := by simp only [q11EdgeS005G004082E0LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (848313699962 : Int) * 549755813888 = (424156849981 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G004082E0LogArgument / pow2z q11EdgeS005G004082E0LogK)) = q11EdgeS005G004082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G004082E0LogY_exact : logCoordinate q11EdgeS005G004082E0LogDown = q11EdgeS005G004082E0LogY := by
  have hBridge1 : q11EdgeS005G004082E0LogDown = N3.frac (848313699961) (1099511627776) := by simp only [q11EdgeS005G004082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((848313699961 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-251197927815 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G004082E0LogDown - (1 : Rat)) = N3.frac (-251197927815) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((848313699961 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1947825327737 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G004082E0LogDown + (1 : Rat)) = N3.frac (1947825327737) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1947825327737 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1947825327737 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-251197927815 : Int) * 1099511627776 * (1947825327737 : Int) = (-251197927815 : Int) * 1099511627776 * (1947825327737 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G004082E0LogDown - (1 : Rat)) / (q11EdgeS005G004082E0LogDown + (1 : Rat))) = N3.frac (-251197927815) (1947825327737) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G004082E0LogDown = ((q11EdgeS005G004082E0LogDown - (1 : Rat)) / (q11EdgeS005G004082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G004082E0LogDown = N3.frac (-251197927815) (1947825327737) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G004082E0LogY = N3.frac (-251197927815) (1947825327737) := by simp only [q11EdgeS005G004082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1947825327737 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1947825327737 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-251197927815 : Int) * 1947825327737 = (-251197927815 : Int) * 1947825327737 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G004082E0LogDown = q11EdgeS005G004082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G004082E0LogH0 : Rat := ((60871780226945444745751968294359154015652217442631751737985162044955665406033690754344511371361456908609080548595323817213148 : Rat) / 60532806847610415351116440600803836847405916655925023598923141168193040436289601425590492990413772735379514661627065342357373)
def q11EdgeS005G004082E0LogH1 : Rat := ((16115906636270421073486161590092404336253924687911301295315804861124551176044325484627081825919604397 : Rat) / 47864337210850570532612822978248649897518781253292873288468388954571370698714635630537188174725952551)
def q11EdgeS005G004082E0LogH2 : Rat := ((4255851751001102825264829161440068657436789652002909655747898242004915395168 : Rat) / 21026199546833499559302920048343045017552961384787533646639125182843391976465)
def q11EdgeS005G004082E0LogH3 : Rat := ((160416867359875285302073481883318948868342738374871 : Rat) / 1108385306836855948736627593611311496616828505265197)
def q11EdgeS005G004082E0LogH4 : Rat := ((42302162171558215633020884 : Rat) / 375608327230001394692575731)
def q11EdgeS005G004082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G004082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G004082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G004082E0LogP1 : Rat := ((63100398938549950674225 : Rat) / 3794023507373751461541169)
def q11EdgeS005G004082E0LogP2 : Rat := ((3981660346204155741723941593690180532079350625 : Rat) / 14394614374504622710865293423523525930088681886561)
def q11EdgeS005G004082E0LogP3 : Rat := ((251244356283287138088193928797319881790722566898858644367418925140625 : Rat) / 54613505316450648205981610515176740305332367233214373108153571903489329809)
def q11EdgeS005G004082E0LogP4 : Rat := ((15853619112534597358502551411711324014848233510961179132469950804597426787160361521687890625 : Rat) / 207204922990695110530791441464279869686228490273995122460902116686456150210885868530464018072406721)
def q11EdgeS005G004082E0LogP5 : Rat := ((1000369690620753318168556748335787012814356738269264019020137984459034564792607364290109553953257158659236806640625 : Rat) / 786140348670265134430083644166283595420856060466558748037962872314195330341423395137538870005373671888045644956195653796849)
def q11EdgeS005G004082E0LogP6 : Rat := ((63123726564203325224354312293784431816727668033032265466790780282026983265150512550702881889462807653597911486176060176492197676025390625 : Rat) / 2982634962949983216242248181543247254748952007832238666972911193061443211213133982393457366404378133394134509713812048675526088773164956715975976481)
theorem q11EdgeS005G004082E0LogH6_exact : hsum (q11EdgeS005G004082E0LogY ^ 2) 6 0 = q11EdgeS005G004082E0LogH6 := by
  have hBridge1 : q11EdgeS005G004082E0LogY = N3.frac (-251197927815) (1947825327737) := by simp only [q11EdgeS005G004082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1947825327737 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1947825327737 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3794023507373751461541169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-251197927815 : Int) * (-251197927815 : Int) * (3794023507373751461541169 : Int) = (63100398938549950674225 : Int) * 1947825327737 * 1947825327737 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082E0LogY * q11EdgeS005G004082E0LogY) = N3.frac (63100398938549950674225) (3794023507373751461541169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082E0LogY ^ 2) = (q11EdgeS005G004082E0LogY * q11EdgeS005G004082E0LogY) := pow_two q11EdgeS005G004082E0LogY
  have hBridge8 : (q11EdgeS005G004082E0LogY ^ 2) = N3.frac (63100398938549950674225) (3794023507373751461541169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082E0LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G004082E0LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G004082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G004082E0LogH5_exact : hsum (q11EdgeS005G004082E0LogY ^ 2) 5 1 = q11EdgeS005G004082E0LogH5 := by
  have hBridge1 : q11EdgeS005G004082E0LogY = N3.frac (-251197927815) (1947825327737) := by simp only [q11EdgeS005G004082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1947825327737 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1947825327737 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3794023507373751461541169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-251197927815 : Int) * (-251197927815 : Int) * (3794023507373751461541169 : Int) = (63100398938549950674225 : Int) * 1947825327737 * 1947825327737 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082E0LogY * q11EdgeS005G004082E0LogY) = N3.frac (63100398938549950674225) (3794023507373751461541169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082E0LogY ^ 2) = (q11EdgeS005G004082E0LogY * q11EdgeS005G004082E0LogY) := pow_two q11EdgeS005G004082E0LogY
  have hBridge8 : (q11EdgeS005G004082E0LogY ^ 2) = N3.frac (63100398938549950674225) (3794023507373751461541169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082E0LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G004082E0LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G004082E0LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G004082E0LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3794023507373751461541169 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (63100398938549950674225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3794023507373751461541169 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G004082E0LogY ^ 2) * q11EdgeS005G004082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G004082E0LogY ^ 2) * q11EdgeS005G004082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G004082E0LogY ^ 2) * q11EdgeS005G004082E0LogH6)) = q11EdgeS005G004082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G004082E0LogY ^ 2) 5 0 q11EdgeS005G004082E0LogH6 q11EdgeS005G004082E0LogH5 q11EdgeS005G004082E0LogH6_exact hBridge32
theorem q11EdgeS005G004082E0LogH4_exact : hsum (q11EdgeS005G004082E0LogY ^ 2) 4 2 = q11EdgeS005G004082E0LogH4 := by
  have hBridge1 : q11EdgeS005G004082E0LogY = N3.frac (-251197927815) (1947825327737) := by simp only [q11EdgeS005G004082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1947825327737 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1947825327737 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3794023507373751461541169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-251197927815 : Int) * (-251197927815 : Int) * (3794023507373751461541169 : Int) = (63100398938549950674225 : Int) * 1947825327737 * 1947825327737 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082E0LogY * q11EdgeS005G004082E0LogY) = N3.frac (63100398938549950674225) (3794023507373751461541169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082E0LogY ^ 2) = (q11EdgeS005G004082E0LogY * q11EdgeS005G004082E0LogY) := pow_two q11EdgeS005G004082E0LogY
  have hBridge8 : (q11EdgeS005G004082E0LogY ^ 2) = N3.frac (63100398938549950674225) (3794023507373751461541169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082E0LogH4 = N3.frac (42302162171558215633020884) (375608327230001394692575731) := by simp only [q11EdgeS005G004082E0LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G004082E0LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G004082E0LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3794023507373751461541169 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (41734258581111266076952859 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (63100398938549950674225 : Int) * (1 : Int) * (41734258581111266076952859 : Int) = (63100398938549950674225 : Int) * 3794023507373751461541169 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G004082E0LogY ^ 2) * q11EdgeS005G004082E0LogH5) = N3.frac (63100398938549950674225) (41734258581111266076952859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (41734258581111266076952859 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (375608327230001394692575731 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 41734258581111266076952859 + (63100398938549950674225 : Int) * 9) * (375608327230001394692575731 : Int) = (42302162171558215633020884 : Int) * 9 * 41734258581111266076952859 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G004082E0LogY ^ 2) * q11EdgeS005G004082E0LogH5)) = N3.frac (42302162171558215633020884) (375608327230001394692575731) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (375608327230001394692575731 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (375608327230001394692575731 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (42302162171558215633020884 : Int) * 375608327230001394692575731 = (42302162171558215633020884 : Int) * 375608327230001394692575731 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G004082E0LogY ^ 2) * q11EdgeS005G004082E0LogH5)) = q11EdgeS005G004082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G004082E0LogY ^ 2) 4 1 q11EdgeS005G004082E0LogH5 q11EdgeS005G004082E0LogH4 q11EdgeS005G004082E0LogH5_exact hBridge32
theorem q11EdgeS005G004082E0LogH3_exact : hsum (q11EdgeS005G004082E0LogY ^ 2) 3 3 = q11EdgeS005G004082E0LogH3 := by
  have hBridge1 : q11EdgeS005G004082E0LogY = N3.frac (-251197927815) (1947825327737) := by simp only [q11EdgeS005G004082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1947825327737 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1947825327737 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3794023507373751461541169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-251197927815 : Int) * (-251197927815 : Int) * (3794023507373751461541169 : Int) = (63100398938549950674225 : Int) * 1947825327737 * 1947825327737 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082E0LogY * q11EdgeS005G004082E0LogY) = N3.frac (63100398938549950674225) (3794023507373751461541169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082E0LogY ^ 2) = (q11EdgeS005G004082E0LogY * q11EdgeS005G004082E0LogY) := pow_two q11EdgeS005G004082E0LogY
  have hBridge8 : (q11EdgeS005G004082E0LogY ^ 2) = N3.frac (63100398938549950674225) (3794023507373751461541169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082E0LogH3 = N3.frac (160416867359875285302073481883318948868342738374871) (1108385306836855948736627593611311496616828505265197) := by simp only [q11EdgeS005G004082E0LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G004082E0LogH4 = N3.frac (42302162171558215633020884) (375608327230001394692575731) := by simp only [q11EdgeS005G004082E0LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3794023507373751461541169 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (375608327230001394692575731 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (158340758119550849819518227658758785230975500752171 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (63100398938549950674225 : Int) * (42302162171558215633020884 : Int) * (158340758119550849819518227658758785230975500752171 : Int) = (296587034332062211793607746365737662481033946100 : Int) * 3794023507373751461541169 * 375608327230001394692575731 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G004082E0LogY ^ 2) * q11EdgeS005G004082E0LogH4) = N3.frac (296587034332062211793607746365737662481033946100) (158340758119550849819518227658758785230975500752171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (158340758119550849819518227658758785230975500752171 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1108385306836855948736627593611311496616828505265197 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 158340758119550849819518227658758785230975500752171 + (296587034332062211793607746365737662481033946100 : Int) * 7) * (1108385306836855948736627593611311496616828505265197 : Int) = (160416867359875285302073481883318948868342738374871 : Int) * 7 * 158340758119550849819518227658758785230975500752171 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G004082E0LogY ^ 2) * q11EdgeS005G004082E0LogH4)) = N3.frac (160416867359875285302073481883318948868342738374871) (1108385306836855948736627593611311496616828505265197) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1108385306836855948736627593611311496616828505265197 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1108385306836855948736627593611311496616828505265197 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (160416867359875285302073481883318948868342738374871 : Int) * 1108385306836855948736627593611311496616828505265197 = (160416867359875285302073481883318948868342738374871 : Int) * 1108385306836855948736627593611311496616828505265197 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G004082E0LogY ^ 2) * q11EdgeS005G004082E0LogH4)) = q11EdgeS005G004082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G004082E0LogY ^ 2) 3 2 q11EdgeS005G004082E0LogH4 q11EdgeS005G004082E0LogH3 q11EdgeS005G004082E0LogH4_exact hBridge32
theorem q11EdgeS005G004082E0LogH2_exact : hsum (q11EdgeS005G004082E0LogY ^ 2) 2 4 = q11EdgeS005G004082E0LogH2 := by
  have hBridge1 : q11EdgeS005G004082E0LogY = N3.frac (-251197927815) (1947825327737) := by simp only [q11EdgeS005G004082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1947825327737 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1947825327737 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3794023507373751461541169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-251197927815 : Int) * (-251197927815 : Int) * (3794023507373751461541169 : Int) = (63100398938549950674225 : Int) * 1947825327737 * 1947825327737 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082E0LogY * q11EdgeS005G004082E0LogY) = N3.frac (63100398938549950674225) (3794023507373751461541169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082E0LogY ^ 2) = (q11EdgeS005G004082E0LogY * q11EdgeS005G004082E0LogY) := pow_two q11EdgeS005G004082E0LogY
  have hBridge8 : (q11EdgeS005G004082E0LogY ^ 2) = N3.frac (63100398938549950674225) (3794023507373751461541169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082E0LogH2 = N3.frac (4255851751001102825264829161440068657436789652002909655747898242004915395168) (21026199546833499559302920048343045017552961384787533646639125182843391976465) := by simp only [q11EdgeS005G004082E0LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G004082E0LogH3 = N3.frac (160416867359875285302073481883318948868342738374871) (1108385306836855948736627593611311496616828505265197) := by simp only [q11EdgeS005G004082E0LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3794023507373751461541169 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1108385306836855948736627593611311496616828505265197 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4205239909366699911860584009668609003510592276957506729327825036568678395293 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (63100398938549950674225 : Int) * (160416867359875285302073481883318948868342738374871 : Int) * (4205239909366699911860584009668609003510592276957506729327825036568678395293 : Int) = (10122368326880582680849030354291930785239475009080585284014641087247399975 : Int) * 3794023507373751461541169 * 1108385306836855948736627593611311496616828505265197 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G004082E0LogY ^ 2) * q11EdgeS005G004082E0LogH3) = N3.frac (10122368326880582680849030354291930785239475009080585284014641087247399975) (4205239909366699911860584009668609003510592276957506729327825036568678395293) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4205239909366699911860584009668609003510592276957506729327825036568678395293 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (21026199546833499559302920048343045017552961384787533646639125182843391976465 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4205239909366699911860584009668609003510592276957506729327825036568678395293 + (10122368326880582680849030354291930785239475009080585284014641087247399975 : Int) * 5) * (21026199546833499559302920048343045017552961384787533646639125182843391976465 : Int) = (4255851751001102825264829161440068657436789652002909655747898242004915395168 : Int) * 5 * 4205239909366699911860584009668609003510592276957506729327825036568678395293 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G004082E0LogY ^ 2) * q11EdgeS005G004082E0LogH3)) = N3.frac (4255851751001102825264829161440068657436789652002909655747898242004915395168) (21026199546833499559302920048343045017552961384787533646639125182843391976465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21026199546833499559302920048343045017552961384787533646639125182843391976465 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (21026199546833499559302920048343045017552961384787533646639125182843391976465 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4255851751001102825264829161440068657436789652002909655747898242004915395168 : Int) * 21026199546833499559302920048343045017552961384787533646639125182843391976465 = (4255851751001102825264829161440068657436789652002909655747898242004915395168 : Int) * 21026199546833499559302920048343045017552961384787533646639125182843391976465 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G004082E0LogY ^ 2) * q11EdgeS005G004082E0LogH3)) = q11EdgeS005G004082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G004082E0LogY ^ 2) 2 3 q11EdgeS005G004082E0LogH3 q11EdgeS005G004082E0LogH2 q11EdgeS005G004082E0LogH3_exact hBridge32
theorem q11EdgeS005G004082E0LogH1_exact : hsum (q11EdgeS005G004082E0LogY ^ 2) 1 5 = q11EdgeS005G004082E0LogH1 := by
  have hBridge1 : q11EdgeS005G004082E0LogY = N3.frac (-251197927815) (1947825327737) := by simp only [q11EdgeS005G004082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1947825327737 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1947825327737 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3794023507373751461541169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-251197927815 : Int) * (-251197927815 : Int) * (3794023507373751461541169 : Int) = (63100398938549950674225 : Int) * 1947825327737 * 1947825327737 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082E0LogY * q11EdgeS005G004082E0LogY) = N3.frac (63100398938549950674225) (3794023507373751461541169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082E0LogY ^ 2) = (q11EdgeS005G004082E0LogY * q11EdgeS005G004082E0LogY) := pow_two q11EdgeS005G004082E0LogY
  have hBridge8 : (q11EdgeS005G004082E0LogY ^ 2) = N3.frac (63100398938549950674225) (3794023507373751461541169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082E0LogH1 = N3.frac (16115906636270421073486161590092404336253924687911301295315804861124551176044325484627081825919604397) (47864337210850570532612822978248649897518781253292873288468388954571370698714635630537188174725952551) := by simp only [q11EdgeS005G004082E0LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G004082E0LogH2 = N3.frac (4255851751001102825264829161440068657436789652002909655747898242004915395168) (21026199546833499559302920048343045017552961384787533646639125182843391976465) := by simp only [q11EdgeS005G004082E0LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3794023507373751461541169 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (21026199546833499559302920048343045017552961384787533646639125182843391976465 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (15954779070283523510870940992749549965839593751097624429489462984857123566238211876845729391575317517 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (63100398938549950674225 : Int) * (4255851751001102825264829161440068657436789652002909655747898242004915395168 : Int) * (15954779070283523510870940992749549965839593751097624429489462984857123566238211876845729391575317517 : Int) = (53709188662299187538406865780951456804776978937892288608780625422475869935371202593784144781428960 : Int) * 3794023507373751461541169 * 21026199546833499559302920048343045017552961384787533646639125182843391976465 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G004082E0LogY ^ 2) * q11EdgeS005G004082E0LogH2) = N3.frac (53709188662299187538406865780951456804776978937892288608780625422475869935371202593784144781428960) (15954779070283523510870940992749549965839593751097624429489462984857123566238211876845729391575317517) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (15954779070283523510870940992749549965839593751097624429489462984857123566238211876845729391575317517 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (47864337210850570532612822978248649897518781253292873288468388954571370698714635630537188174725952551 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 15954779070283523510870940992749549965839593751097624429489462984857123566238211876845729391575317517 + (53709188662299187538406865780951456804776978937892288608780625422475869935371202593784144781428960 : Int) * 3) * (47864337210850570532612822978248649897518781253292873288468388954571370698714635630537188174725952551 : Int) = (16115906636270421073486161590092404336253924687911301295315804861124551176044325484627081825919604397 : Int) * 3 * 15954779070283523510870940992749549965839593751097624429489462984857123566238211876845729391575317517 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G004082E0LogY ^ 2) * q11EdgeS005G004082E0LogH2)) = N3.frac (16115906636270421073486161590092404336253924687911301295315804861124551176044325484627081825919604397) (47864337210850570532612822978248649897518781253292873288468388954571370698714635630537188174725952551) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (47864337210850570532612822978248649897518781253292873288468388954571370698714635630537188174725952551 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (47864337210850570532612822978248649897518781253292873288468388954571370698714635630537188174725952551 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (16115906636270421073486161590092404336253924687911301295315804861124551176044325484627081825919604397 : Int) * 47864337210850570532612822978248649897518781253292873288468388954571370698714635630537188174725952551 = (16115906636270421073486161590092404336253924687911301295315804861124551176044325484627081825919604397 : Int) * 47864337210850570532612822978248649897518781253292873288468388954571370698714635630537188174725952551 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G004082E0LogY ^ 2) * q11EdgeS005G004082E0LogH2)) = q11EdgeS005G004082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G004082E0LogY ^ 2) 1 4 q11EdgeS005G004082E0LogH2 q11EdgeS005G004082E0LogH1 q11EdgeS005G004082E0LogH2_exact hBridge32
theorem q11EdgeS005G004082E0LogH0_exact : hsum (q11EdgeS005G004082E0LogY ^ 2) 0 6 = q11EdgeS005G004082E0LogH0 := by
  have hBridge1 : q11EdgeS005G004082E0LogY = N3.frac (-251197927815) (1947825327737) := by simp only [q11EdgeS005G004082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1947825327737 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1947825327737 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3794023507373751461541169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-251197927815 : Int) * (-251197927815 : Int) * (3794023507373751461541169 : Int) = (63100398938549950674225 : Int) * 1947825327737 * 1947825327737 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082E0LogY * q11EdgeS005G004082E0LogY) = N3.frac (63100398938549950674225) (3794023507373751461541169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082E0LogY ^ 2) = (q11EdgeS005G004082E0LogY * q11EdgeS005G004082E0LogY) := pow_two q11EdgeS005G004082E0LogY
  have hBridge8 : (q11EdgeS005G004082E0LogY ^ 2) = N3.frac (63100398938549950674225) (3794023507373751461541169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082E0LogH0 = N3.frac (60871780226945444745751968294359154015652217442631751737985162044955665406033690754344511371361456908609080548595323817213148) (60532806847610415351116440600803836847405916655925023598923141168193040436289601425590492990413772735379514661627065342357373) := by simp only [q11EdgeS005G004082E0LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G004082E0LogH1 = N3.frac (16115906636270421073486161590092404336253924687911301295315804861124551176044325484627081825919604397) (47864337210850570532612822978248649897518781253292873288468388954571370698714635630537188174725952551) := by simp only [q11EdgeS005G004082E0LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3794023507373751461541169 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (47864337210850570532612822978248649897518781253292873288468388954571370698714635630537188174725952551 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (60532806847610415351116440600803836847405916655925023598923141168193040436289601425590492990413772735379514661627065342357373 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (63100398938549950674225 : Int) * (16115906636270421073486161590092404336253924687911301295315804861124551176044325484627081825919604397 : Int) * (60532806847610415351116440600803836847405916655925023598923141168193040436289601425590492990413772735379514661627065342357373 : Int) = (338973379335029394635527693555317168246300786706728139062020876762624969744089328754018380947684173229565886968258474855775 : Int) * 3794023507373751461541169 * 47864337210850570532612822978248649897518781253292873288468388954571370698714635630537188174725952551 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G004082E0LogY ^ 2) * q11EdgeS005G004082E0LogH1) = N3.frac (338973379335029394635527693555317168246300786706728139062020876762624969744089328754018380947684173229565886968258474855775) (60532806847610415351116440600803836847405916655925023598923141168193040436289601425590492990413772735379514661627065342357373) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (60532806847610415351116440600803836847405916655925023598923141168193040436289601425590492990413772735379514661627065342357373 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (60532806847610415351116440600803836847405916655925023598923141168193040436289601425590492990413772735379514661627065342357373 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 60532806847610415351116440600803836847405916655925023598923141168193040436289601425590492990413772735379514661627065342357373 + (338973379335029394635527693555317168246300786706728139062020876762624969744089328754018380947684173229565886968258474855775 : Int) * 1) * (60532806847610415351116440600803836847405916655925023598923141168193040436289601425590492990413772735379514661627065342357373 : Int) = (60871780226945444745751968294359154015652217442631751737985162044955665406033690754344511371361456908609080548595323817213148 : Int) * 1 * 60532806847610415351116440600803836847405916655925023598923141168193040436289601425590492990413772735379514661627065342357373 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G004082E0LogY ^ 2) * q11EdgeS005G004082E0LogH1)) = N3.frac (60871780226945444745751968294359154015652217442631751737985162044955665406033690754344511371361456908609080548595323817213148) (60532806847610415351116440600803836847405916655925023598923141168193040436289601425590492990413772735379514661627065342357373) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (60532806847610415351116440600803836847405916655925023598923141168193040436289601425590492990413772735379514661627065342357373 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (60532806847610415351116440600803836847405916655925023598923141168193040436289601425590492990413772735379514661627065342357373 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (60871780226945444745751968294359154015652217442631751737985162044955665406033690754344511371361456908609080548595323817213148 : Int) * 60532806847610415351116440600803836847405916655925023598923141168193040436289601425590492990413772735379514661627065342357373 = (60871780226945444745751968294359154015652217442631751737985162044955665406033690754344511371361456908609080548595323817213148 : Int) * 60532806847610415351116440600803836847405916655925023598923141168193040436289601425590492990413772735379514661627065342357373 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G004082E0LogY ^ 2) * q11EdgeS005G004082E0LogH1)) = q11EdgeS005G004082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G004082E0LogY ^ 2) 0 5 q11EdgeS005G004082E0LogH1 q11EdgeS005G004082E0LogH0 q11EdgeS005G004082E0LogH1_exact hBridge32
theorem q11EdgeS005G004082E0LogP0_exact : (q11EdgeS005G004082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G004082E0LogP0 := by
  have hBridge1 : q11EdgeS005G004082E0LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G004082E0LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G004082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G004082E0LogP1_exact : (q11EdgeS005G004082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G004082E0LogP1 := by
  have hBridge1 : q11EdgeS005G004082E0LogP1 = N3.frac (63100398938549950674225) (3794023507373751461541169) := by simp only [q11EdgeS005G004082E0LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082E0LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G004082E0LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082E0LogY = N3.frac (-251197927815) (1947825327737) := by simp only [q11EdgeS005G004082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1947825327737 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1947825327737 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3794023507373751461541169 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-251197927815 : Int) * (-251197927815 : Int) * (3794023507373751461541169 : Int) = (63100398938549950674225 : Int) * 1947825327737 * 1947825327737 := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082E0LogY * q11EdgeS005G004082E0LogY) = N3.frac (63100398938549950674225) (3794023507373751461541169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082E0LogY ^ 2) = (q11EdgeS005G004082E0LogY * q11EdgeS005G004082E0LogY) := pow_two q11EdgeS005G004082E0LogY
  have hBridge10 : (q11EdgeS005G004082E0LogY ^ 2) = N3.frac (63100398938549950674225) (3794023507373751461541169) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3794023507373751461541169 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3794023507373751461541169 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (63100398938549950674225 : Int) * (3794023507373751461541169 : Int) = (63100398938549950674225 : Int) * 1 * 3794023507373751461541169 := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082E0LogP0 * (q11EdgeS005G004082E0LogY ^ 2)) = N3.frac (63100398938549950674225) (3794023507373751461541169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3794023507373751461541169 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3794023507373751461541169 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (63100398938549950674225 : Int) * 3794023507373751461541169 = (63100398938549950674225 : Int) * 3794023507373751461541169 := by decide +kernel
  have hBridge19 : (q11EdgeS005G004082E0LogP0 * (q11EdgeS005G004082E0LogY ^ 2)) = q11EdgeS005G004082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082E0LogY ^ 2) 0 q11EdgeS005G004082E0LogP0 q11EdgeS005G004082E0LogP1 q11EdgeS005G004082E0LogP0_exact hBridge19
theorem q11EdgeS005G004082E0LogP2_exact : (q11EdgeS005G004082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G004082E0LogP2 := by
  have hBridge1 : q11EdgeS005G004082E0LogP2 = N3.frac (3981660346204155741723941593690180532079350625) (14394614374504622710865293423523525930088681886561) := by simp only [q11EdgeS005G004082E0LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082E0LogP1 = N3.frac (63100398938549950674225) (3794023507373751461541169) := by simp only [q11EdgeS005G004082E0LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082E0LogY = N3.frac (-251197927815) (1947825327737) := by simp only [q11EdgeS005G004082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1947825327737 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1947825327737 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3794023507373751461541169 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-251197927815 : Int) * (-251197927815 : Int) * (3794023507373751461541169 : Int) = (63100398938549950674225 : Int) * 1947825327737 * 1947825327737 := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082E0LogY * q11EdgeS005G004082E0LogY) = N3.frac (63100398938549950674225) (3794023507373751461541169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082E0LogY ^ 2) = (q11EdgeS005G004082E0LogY * q11EdgeS005G004082E0LogY) := pow_two q11EdgeS005G004082E0LogY
  have hBridge10 : (q11EdgeS005G004082E0LogY ^ 2) = N3.frac (63100398938549950674225) (3794023507373751461541169) := hBridge9.trans hBridge8
  have hInt11 : (3794023507373751461541169 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3794023507373751461541169 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (14394614374504622710865293423523525930088681886561 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (63100398938549950674225 : Int) * (63100398938549950674225 : Int) * (14394614374504622710865293423523525930088681886561 : Int) = (3981660346204155741723941593690180532079350625 : Int) * 3794023507373751461541169 * 3794023507373751461541169 := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082E0LogP1 * (q11EdgeS005G004082E0LogY ^ 2)) = N3.frac (3981660346204155741723941593690180532079350625) (14394614374504622710865293423523525930088681886561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14394614374504622710865293423523525930088681886561 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (14394614374504622710865293423523525930088681886561 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3981660346204155741723941593690180532079350625 : Int) * 14394614374504622710865293423523525930088681886561 = (3981660346204155741723941593690180532079350625 : Int) * 14394614374504622710865293423523525930088681886561 := by decide +kernel
  have hBridge19 : (q11EdgeS005G004082E0LogP1 * (q11EdgeS005G004082E0LogY ^ 2)) = q11EdgeS005G004082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082E0LogY ^ 2) 1 q11EdgeS005G004082E0LogP1 q11EdgeS005G004082E0LogP2 q11EdgeS005G004082E0LogP1_exact hBridge19
theorem q11EdgeS005G004082E0LogP3_exact : (q11EdgeS005G004082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G004082E0LogP3 := by
  have hBridge1 : q11EdgeS005G004082E0LogP3 = N3.frac (251244356283287138088193928797319881790722566898858644367418925140625) (54613505316450648205981610515176740305332367233214373108153571903489329809) := by simp only [q11EdgeS005G004082E0LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082E0LogP2 = N3.frac (3981660346204155741723941593690180532079350625) (14394614374504622710865293423523525930088681886561) := by simp only [q11EdgeS005G004082E0LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082E0LogY = N3.frac (-251197927815) (1947825327737) := by simp only [q11EdgeS005G004082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1947825327737 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1947825327737 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3794023507373751461541169 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-251197927815 : Int) * (-251197927815 : Int) * (3794023507373751461541169 : Int) = (63100398938549950674225 : Int) * 1947825327737 * 1947825327737 := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082E0LogY * q11EdgeS005G004082E0LogY) = N3.frac (63100398938549950674225) (3794023507373751461541169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082E0LogY ^ 2) = (q11EdgeS005G004082E0LogY * q11EdgeS005G004082E0LogY) := pow_two q11EdgeS005G004082E0LogY
  have hBridge10 : (q11EdgeS005G004082E0LogY ^ 2) = N3.frac (63100398938549950674225) (3794023507373751461541169) := hBridge9.trans hBridge8
  have hInt11 : (14394614374504622710865293423523525930088681886561 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3794023507373751461541169 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (54613505316450648205981610515176740305332367233214373108153571903489329809 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3981660346204155741723941593690180532079350625 : Int) * (63100398938549950674225 : Int) * (54613505316450648205981610515176740305332367233214373108153571903489329809 : Int) = (251244356283287138088193928797319881790722566898858644367418925140625 : Int) * 14394614374504622710865293423523525930088681886561 * 3794023507373751461541169 := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082E0LogP2 * (q11EdgeS005G004082E0LogY ^ 2)) = N3.frac (251244356283287138088193928797319881790722566898858644367418925140625) (54613505316450648205981610515176740305332367233214373108153571903489329809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (54613505316450648205981610515176740305332367233214373108153571903489329809 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (54613505316450648205981610515176740305332367233214373108153571903489329809 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (251244356283287138088193928797319881790722566898858644367418925140625 : Int) * 54613505316450648205981610515176740305332367233214373108153571903489329809 = (251244356283287138088193928797319881790722566898858644367418925140625 : Int) * 54613505316450648205981610515176740305332367233214373108153571903489329809 := by decide +kernel
  have hBridge19 : (q11EdgeS005G004082E0LogP2 * (q11EdgeS005G004082E0LogY ^ 2)) = q11EdgeS005G004082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082E0LogY ^ 2) 2 q11EdgeS005G004082E0LogP2 q11EdgeS005G004082E0LogP3 q11EdgeS005G004082E0LogP2_exact hBridge19
theorem q11EdgeS005G004082E0LogP4_exact : (q11EdgeS005G004082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G004082E0LogP4 := by
  have hBridge1 : q11EdgeS005G004082E0LogP4 = N3.frac (15853619112534597358502551411711324014848233510961179132469950804597426787160361521687890625) (207204922990695110530791441464279869686228490273995122460902116686456150210885868530464018072406721) := by simp only [q11EdgeS005G004082E0LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082E0LogP3 = N3.frac (251244356283287138088193928797319881790722566898858644367418925140625) (54613505316450648205981610515176740305332367233214373108153571903489329809) := by simp only [q11EdgeS005G004082E0LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082E0LogY = N3.frac (-251197927815) (1947825327737) := by simp only [q11EdgeS005G004082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1947825327737 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1947825327737 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3794023507373751461541169 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-251197927815 : Int) * (-251197927815 : Int) * (3794023507373751461541169 : Int) = (63100398938549950674225 : Int) * 1947825327737 * 1947825327737 := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082E0LogY * q11EdgeS005G004082E0LogY) = N3.frac (63100398938549950674225) (3794023507373751461541169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082E0LogY ^ 2) = (q11EdgeS005G004082E0LogY * q11EdgeS005G004082E0LogY) := pow_two q11EdgeS005G004082E0LogY
  have hBridge10 : (q11EdgeS005G004082E0LogY ^ 2) = N3.frac (63100398938549950674225) (3794023507373751461541169) := hBridge9.trans hBridge8
  have hInt11 : (54613505316450648205981610515176740305332367233214373108153571903489329809 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3794023507373751461541169 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (207204922990695110530791441464279869686228490273995122460902116686456150210885868530464018072406721 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (251244356283287138088193928797319881790722566898858644367418925140625 : Int) * (63100398938549950674225 : Int) * (207204922990695110530791441464279869686228490273995122460902116686456150210885868530464018072406721 : Int) = (15853619112534597358502551411711324014848233510961179132469950804597426787160361521687890625 : Int) * 54613505316450648205981610515176740305332367233214373108153571903489329809 * 3794023507373751461541169 := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082E0LogP3 * (q11EdgeS005G004082E0LogY ^ 2)) = N3.frac (15853619112534597358502551411711324014848233510961179132469950804597426787160361521687890625) (207204922990695110530791441464279869686228490273995122460902116686456150210885868530464018072406721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (207204922990695110530791441464279869686228490273995122460902116686456150210885868530464018072406721 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (207204922990695110530791441464279869686228490273995122460902116686456150210885868530464018072406721 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (15853619112534597358502551411711324014848233510961179132469950804597426787160361521687890625 : Int) * 207204922990695110530791441464279869686228490273995122460902116686456150210885868530464018072406721 = (15853619112534597358502551411711324014848233510961179132469950804597426787160361521687890625 : Int) * 207204922990695110530791441464279869686228490273995122460902116686456150210885868530464018072406721 := by decide +kernel
  have hBridge19 : (q11EdgeS005G004082E0LogP3 * (q11EdgeS005G004082E0LogY ^ 2)) = q11EdgeS005G004082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082E0LogY ^ 2) 3 q11EdgeS005G004082E0LogP3 q11EdgeS005G004082E0LogP4 q11EdgeS005G004082E0LogP3_exact hBridge19
theorem q11EdgeS005G004082E0LogP5_exact : (q11EdgeS005G004082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G004082E0LogP5 := by
  have hBridge1 : q11EdgeS005G004082E0LogP5 = N3.frac (1000369690620753318168556748335787012814356738269264019020137984459034564792607364290109553953257158659236806640625) (786140348670265134430083644166283595420856060466558748037962872314195330341423395137538870005373671888045644956195653796849) := by simp only [q11EdgeS005G004082E0LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082E0LogP4 = N3.frac (15853619112534597358502551411711324014848233510961179132469950804597426787160361521687890625) (207204922990695110530791441464279869686228490273995122460902116686456150210885868530464018072406721) := by simp only [q11EdgeS005G004082E0LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082E0LogY = N3.frac (-251197927815) (1947825327737) := by simp only [q11EdgeS005G004082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1947825327737 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1947825327737 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3794023507373751461541169 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-251197927815 : Int) * (-251197927815 : Int) * (3794023507373751461541169 : Int) = (63100398938549950674225 : Int) * 1947825327737 * 1947825327737 := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082E0LogY * q11EdgeS005G004082E0LogY) = N3.frac (63100398938549950674225) (3794023507373751461541169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082E0LogY ^ 2) = (q11EdgeS005G004082E0LogY * q11EdgeS005G004082E0LogY) := pow_two q11EdgeS005G004082E0LogY
  have hBridge10 : (q11EdgeS005G004082E0LogY ^ 2) = N3.frac (63100398938549950674225) (3794023507373751461541169) := hBridge9.trans hBridge8
  have hInt11 : (207204922990695110530791441464279869686228490273995122460902116686456150210885868530464018072406721 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3794023507373751461541169 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (786140348670265134430083644166283595420856060466558748037962872314195330341423395137538870005373671888045644956195653796849 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (15853619112534597358502551411711324014848233510961179132469950804597426787160361521687890625 : Int) * (63100398938549950674225 : Int) * (786140348670265134430083644166283595420856060466558748037962872314195330341423395137538870005373671888045644956195653796849 : Int) = (1000369690620753318168556748335787012814356738269264019020137984459034564792607364290109553953257158659236806640625 : Int) * 207204922990695110530791441464279869686228490273995122460902116686456150210885868530464018072406721 * 3794023507373751461541169 := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082E0LogP4 * (q11EdgeS005G004082E0LogY ^ 2)) = N3.frac (1000369690620753318168556748335787012814356738269264019020137984459034564792607364290109553953257158659236806640625) (786140348670265134430083644166283595420856060466558748037962872314195330341423395137538870005373671888045644956195653796849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (786140348670265134430083644166283595420856060466558748037962872314195330341423395137538870005373671888045644956195653796849 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (786140348670265134430083644166283595420856060466558748037962872314195330341423395137538870005373671888045644956195653796849 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1000369690620753318168556748335787012814356738269264019020137984459034564792607364290109553953257158659236806640625 : Int) * 786140348670265134430083644166283595420856060466558748037962872314195330341423395137538870005373671888045644956195653796849 = (1000369690620753318168556748335787012814356738269264019020137984459034564792607364290109553953257158659236806640625 : Int) * 786140348670265134430083644166283595420856060466558748037962872314195330341423395137538870005373671888045644956195653796849 := by decide +kernel
  have hBridge19 : (q11EdgeS005G004082E0LogP4 * (q11EdgeS005G004082E0LogY ^ 2)) = q11EdgeS005G004082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082E0LogY ^ 2) 4 q11EdgeS005G004082E0LogP4 q11EdgeS005G004082E0LogP5 q11EdgeS005G004082E0LogP4_exact hBridge19
theorem q11EdgeS005G004082E0LogP6_exact : (q11EdgeS005G004082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G004082E0LogP6 := by
  have hBridge1 : q11EdgeS005G004082E0LogP6 = N3.frac (63123726564203325224354312293784431816727668033032265466790780282026983265150512550702881889462807653597911486176060176492197676025390625) (2982634962949983216242248181543247254748952007832238666972911193061443211213133982393457366404378133394134509713812048675526088773164956715975976481) := by simp only [q11EdgeS005G004082E0LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082E0LogP5 = N3.frac (1000369690620753318168556748335787012814356738269264019020137984459034564792607364290109553953257158659236806640625) (786140348670265134430083644166283595420856060466558748037962872314195330341423395137538870005373671888045644956195653796849) := by simp only [q11EdgeS005G004082E0LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082E0LogY = N3.frac (-251197927815) (1947825327737) := by simp only [q11EdgeS005G004082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1947825327737 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1947825327737 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3794023507373751461541169 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-251197927815 : Int) * (-251197927815 : Int) * (3794023507373751461541169 : Int) = (63100398938549950674225 : Int) * 1947825327737 * 1947825327737 := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082E0LogY * q11EdgeS005G004082E0LogY) = N3.frac (63100398938549950674225) (3794023507373751461541169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082E0LogY ^ 2) = (q11EdgeS005G004082E0LogY * q11EdgeS005G004082E0LogY) := pow_two q11EdgeS005G004082E0LogY
  have hBridge10 : (q11EdgeS005G004082E0LogY ^ 2) = N3.frac (63100398938549950674225) (3794023507373751461541169) := hBridge9.trans hBridge8
  have hInt11 : (786140348670265134430083644166283595420856060466558748037962872314195330341423395137538870005373671888045644956195653796849 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3794023507373751461541169 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2982634962949983216242248181543247254748952007832238666972911193061443211213133982393457366404378133394134509713812048675526088773164956715975976481 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1000369690620753318168556748335787012814356738269264019020137984459034564792607364290109553953257158659236806640625 : Int) * (63100398938549950674225 : Int) * (2982634962949983216242248181543247254748952007832238666972911193061443211213133982393457366404378133394134509713812048675526088773164956715975976481 : Int) = (63123726564203325224354312293784431816727668033032265466790780282026983265150512550702881889462807653597911486176060176492197676025390625 : Int) * 786140348670265134430083644166283595420856060466558748037962872314195330341423395137538870005373671888045644956195653796849 * 3794023507373751461541169 := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082E0LogP5 * (q11EdgeS005G004082E0LogY ^ 2)) = N3.frac (63123726564203325224354312293784431816727668033032265466790780282026983265150512550702881889462807653597911486176060176492197676025390625) (2982634962949983216242248181543247254748952007832238666972911193061443211213133982393457366404378133394134509713812048675526088773164956715975976481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2982634962949983216242248181543247254748952007832238666972911193061443211213133982393457366404378133394134509713812048675526088773164956715975976481 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2982634962949983216242248181543247254748952007832238666972911193061443211213133982393457366404378133394134509713812048675526088773164956715975976481 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (63123726564203325224354312293784431816727668033032265466790780282026983265150512550702881889462807653597911486176060176492197676025390625 : Int) * 2982634962949983216242248181543247254748952007832238666972911193061443211213133982393457366404378133394134509713812048675526088773164956715975976481 = (63123726564203325224354312293784431816727668033032265466790780282026983265150512550702881889462807653597911486176060176492197676025390625 : Int) * 2982634962949983216242248181543247254748952007832238666972911193061443211213133982393457366404378133394134509713812048675526088773164956715975976481 := by decide +kernel
  have hBridge19 : (q11EdgeS005G004082E0LogP5 * (q11EdgeS005G004082E0LogY ^ 2)) = q11EdgeS005G004082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082E0LogY ^ 2) 5 q11EdgeS005G004082E0LogP5 q11EdgeS005G004082E0LogP6 q11EdgeS005G004082E0LogP5_exact hBridge19
def q11EdgeS005G004082E0LogPositive : QI := ⟨((1239065461349 : Rat) / 1099511627776), ((309766365341 : Rat) / 274877906944)⟩
theorem q11EdgeS005G004082E0LogPositive_exact : logPos q11EdgeS005G004082E0LogArgument q11EdgeS005G004082E0LogK = q11EdgeS005G004082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G004082E0LogArgument q11EdgeS005G004082E0LogK q11EdgeS005G004082E0LogDown q11EdgeS005G004082E0LogUp q11EdgeS005G004082E0LogY q11EdgeS005G004082E0LogH0 q11EdgeS005G004082E0LogP6 q11EdgeS005G004082E0LogPositive
    q11EdgeS005G004082E0LogDown_exact q11EdgeS005G004082E0LogUp_exact q11EdgeS005G004082E0LogY_exact q11EdgeS005G004082E0LogH0_exact q11EdgeS005G004082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G004082E0LogDown = N3.frac (848313699961) (1099511627776) := by simp only [q11EdgeS005G004082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G004082E0LogUp = N3.frac (424156849981) (549755813888) := by simp only [q11EdgeS005G004082E0LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G004082E0LogY = N3.frac (-251197927815) (1947825327737) := by simp only [q11EdgeS005G004082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G004082E0LogH0 = N3.frac (60871780226945444745751968294359154015652217442631751737985162044955665406033690754344511371361456908609080548595323817213148) (60532806847610415351116440600803836847405916655925023598923141168193040436289601425590492990413772735379514661627065342357373) := by simp only [q11EdgeS005G004082E0LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G004082E0LogP6 = N3.frac (63123726564203325224354312293784431816727668033032265466790780282026983265150512550702881889462807653597911486176060176492197676025390625) (2982634962949983216242248181543247254748952007832238666972911193061443211213133982393457366404378133394134509713812048675526088773164956715975976481) := by simp only [q11EdgeS005G004082E0LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (848313699961 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G004082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1947825327737 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-251197927815 : Int) * 1 < (0 : Int) * 1947825327737 := by decide +kernel
  have hBridge16 : q11EdgeS005G004082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G004082E0LogY) = N3.frac (251197927815) (1947825327737) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-251197927815) (1947825327737))
  have hInt18 : (1947825327737 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (60532806847610415351116440600803836847405916655925023598923141168193040436289601425590492990413772735379514661627065342357373 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (117907334336787275096583076842109626692945506468600066154471926686209126027898286365045904427804108077529238120859735208146764171903354901 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-251197927815 : Int) * (60871780226945444745751968294359154015652217442631751737985162044955665406033690754344511371361456908609080548595323817213148 : Int) * (117907334336787275096583076842109626692945506468600066154471926686209126027898286365045904427804108077529238120859735208146764171903354901 : Int) = (-15290865055418786147186473959500599442108273097298894676705397528909851023540143715567865465104701910802016867699568751882858605772911620 : Int) * 1947825327737 * 60532806847610415351116440600803836847405916655925023598923141168193040436289601425590492990413772735379514661627065342357373 := by decide +kernel
  have hBridge22 : (q11EdgeS005G004082E0LogY * q11EdgeS005G004082E0LogH0) = N3.frac (-15290865055418786147186473959500599442108273097298894676705397528909851023540143715567865465104701910802016867699568751882858605772911620) (117907334336787275096583076842109626692945506468600066154471926686209126027898286365045904427804108077529238120859735208146764171903354901) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (117907334336787275096583076842109626692945506468600066154471926686209126027898286365045904427804108077529238120859735208146764171903354901 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (117907334336787275096583076842109626692945506468600066154471926686209126027898286365045904427804108077529238120859735208146764171903354901 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-15290865055418786147186473959500599442108273097298894676705397528909851023540143715567865465104701910802016867699568751882858605772911620 : Int) * (117907334336787275096583076842109626692945506468600066154471926686209126027898286365045904427804108077529238120859735208146764171903354901 : Int) = (-30581730110837572294372947919001198884216546194597789353410795057819702047080287431135730930209403821604033735399137503765717211545823240 : Int) * 1 * 117907334336787275096583076842109626692945506468600066154471926686209126027898286365045904427804108077529238120859735208146764171903354901 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G004082E0LogY * q11EdgeS005G004082E0LogH0)) = N3.frac (-30581730110837572294372947919001198884216546194597789353410795057819702047080287431135730930209403821604033735399137503765717211545823240) (117907334336787275096583076842109626692945506468600066154471926686209126027898286365045904427804108077529238120859735208146764171903354901) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1947825327737 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (2982634962949983216242248181543247254748952007832238666972911193061443211213133982393457366404378133394134509713812048675526088773164956715975976481 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5809651924227885910515706405800167858420602974313114472410914742325901303259436412614428082401144730950106355576767763787026000635483788066059325612922428953497 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (251197927815 : Int) * (63123726564203325224354312293784431816727668033032265466790780282026983265150512550702881889462807653597911486176060176492197676025390625 : Int) * (5809651924227885910515706405800167858420602974313114472410914742325901303259436412614428082401144730950106355576767763787026000635483788066059325612922428953497 : Int) = (15856549308888544852690323219558028776669146064074922056292827704992139484121491456821714052381749166095717694539213334595583231732936830325927734375 : Int) * 1947825327737 * 2982634962949983216242248181543247254748952007832238666972911193061443211213133982393457366404378133394134509713812048675526088773164956715975976481 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G004082E0LogY) * q11EdgeS005G004082E0LogP6) = N3.frac (15856549308888544852690323219558028776669146064074922056292827704992139484121491456821714052381749166095717694539213334595583231732936830325927734375) (5809651924227885910515706405800167858420602974313114472410914742325901303259436412614428082401144730950106355576767763787026000635483788066059325612922428953497) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1947825327737 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1947825327737 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3794023507373751461541169 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-251197927815 : Int) * (-251197927815 : Int) * (3794023507373751461541169 : Int) = (63100398938549950674225 : Int) * 1947825327737 * 1947825327737 := by decide +kernel
  have hBridge37 : (q11EdgeS005G004082E0LogY * q11EdgeS005G004082E0LogY) = N3.frac (63100398938549950674225) (3794023507373751461541169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G004082E0LogY ^ 2) = (q11EdgeS005G004082E0LogY * q11EdgeS005G004082E0LogY) := pow_two q11EdgeS005G004082E0LogY
  have hBridge39 : (q11EdgeS005G004082E0LogY ^ 2) = N3.frac (63100398938549950674225) (3794023507373751461541169) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (3794023507373751461541169 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (3794023507373751461541169 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 3794023507373751461541169 - (63100398938549950674225 : Int) * 1) * (3794023507373751461541169 : Int) = (3730923108435201510866944 : Int) * 1 * 3794023507373751461541169 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G004082E0LogY ^ 2)) = N3.frac (3730923108435201510866944) (3794023507373751461541169) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (5809651924227885910515706405800167858420602974313114472410914742325901303259436412614428082401144730950106355576767763787026000635483788066059325612922428953497 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3794023507373751461541169 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (5713028549754739599790369609896838077940626892994487560942681485029864736579740092274306613221616952266723122578600118017521810111908694706282860431528345731072 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3730923108435201510866944 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (15856549308888544852690323219558028776669146064074922056292827704992139484121491456821714052381749166095717694539213334595583231732936830325927734375 : Int) * 3794023507373751461541169 * (5713028549754739599790369609896838077940626892994487560942681485029864736579740092274306613221616952266723122578600118017521810111908694706282860431528345731072 : Int) = (15856549308888544852690323219558028776669146064074922056292827704992139484121491456821714052381749166095717694539213334595583231732936830325927734375 : Int) * 5809651924227885910515706405800167858420602974313114472410914742325901303259436412614428082401144730950106355576767763787026000635483788066059325612922428953497 * (3730923108435201510866944 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G004082E0LogY) * q11EdgeS005G004082E0LogP6) / ((1 : Rat) - (q11EdgeS005G004082E0LogY ^ 2))) = N3.frac (15856549308888544852690323219558028776669146064074922056292827704992139484121491456821714052381749166095717694539213334595583231732936830325927734375) (5713028549754739599790369609896838077940626892994487560942681485029864736579740092274306613221616952266723122578600118017521810111908694706282860431528345731072) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (5713028549754739599790369609896838077940626892994487560942681485029864736579740092274306613221616952266723122578600118017521810111908694706282860431528345731072 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2856514274877369799895184804948419038970313446497243780471340742514932368289870046137153306610808476133361561289300059008760905055954347353141430215764172865536 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (15856549308888544852690323219558028776669146064074922056292827704992139484121491456821714052381749166095717694539213334595583231732936830325927734375 : Int) * (2856514274877369799895184804948419038970313446497243780471340742514932368289870046137153306610808476133361561289300059008760905055954347353141430215764172865536 : Int) = (15856549308888544852690323219558028776669146064074922056292827704992139484121491456821714052381749166095717694539213334595583231732936830325927734375 : Int) * 1 * 5713028549754739599790369609896838077940626892994487560942681485029864736579740092274306613221616952266723122578600118017521810111908694706282860431528345731072 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G004082E0LogY) * q11EdgeS005G004082E0LogP6) / ((1 : Rat) - (q11EdgeS005G004082E0LogY ^ 2)))) = N3.frac (15856549308888544852690323219558028776669146064074922056292827704992139484121491456821714052381749166095717694539213334595583231732936830325927734375) (2856514274877369799895184804948419038970313446497243780471340742514932368289870046137153306610808476133361561289300059008760905055954347353141430215764172865536) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS005G004082E0LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS005G004082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G004082E0LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G004082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((424156849981 : Int) * 1099511627776 - (848313699961 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G004082E0LogUp - q11EdgeS005G004082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (848313699961 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (848313699961 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (848313699961 : Int) = (1 : Int) * 1099511627776 * (848313699961 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G004082E0LogUp - q11EdgeS005G004082E0LogDown) / q11EdgeS005G004082E0LogDown) = N3.frac (1) (848313699961) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (117907334336787275096583076842109626692945506468600066154471926686209126027898286365045904427804108077529238120859735208146764171903354901 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (2856514274877369799895184804948419038970313446497243780471340742514932368289870046137153306610808476133361561289300059008760905055954347353141430215764172865536 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (31421657023651067798847032854432609428673447911469681585184748167664256051188570507508686372718893237466977174182300649096369955615497820884555732373405901520896 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-30581730110837572294372947919001198884216546194597789353410795057819702047080287431135730930209403821604033735399137503765717211545823240 : Int) * 2856514274877369799895184804948419038970313446497243780471340742514932368289870046137153306610808476133361561289300059008760905055954347353141430215764172865536 - (15856549308888544852690323219558028776669146064074922056292827704992139484121491456821714052381749166095717694539213334595583231732936830325927734375 : Int) * 117907334336787275096583076842109626692945506468600066154471926686209126027898286365045904427804108077529238120859735208146764171903354901) * (31421657023651067798847032854432609428673447911469681585184748167664256051188570507508686372718893237466977174182300649096369955615497820884555732373405901520896 : Int) = (-8149863112063887389316219423203688191808057536563809785326870934852607534597326981279060203507671984533725766850874837962951623808264058960621417311261961005165 : Int) * 117907334336787275096583076842109626692945506468600066154471926686209126027898286365045904427804108077529238120859735208146764171903354901 * 2856514274877369799895184804948419038970313446497243780471340742514932368289870046137153306610808476133361561289300059008760905055954347353141430215764172865536 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G004082E0LogY * q11EdgeS005G004082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS005G004082E0LogY) * q11EdgeS005G004082E0LogP6) / ((1 : Rat) - (q11EdgeS005G004082E0LogY ^ 2))))) = N3.frac (-8149863112063887389316219423203688191808057536563809785326870934852607534597326981279060203507671984533725766850874837962951623808264058960621417311261961005165) (31421657023651067798847032854432609428673447911469681585184748167664256051188570507508686372718893237466977174182300649096369955615497820884555732373405901520896) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G004082E0LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (31421657023651067798847032854432609428673447911469681585184748167664256051188570507508686372718893237466977174182300649096369955615497820884555732373405901520896 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (14983013641191038035796657969681076731049274402365532677261709293205383325189862493280738054618307703717697703448438953922448137099980268900182596384718848000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-8149863112063887389316219423203688191808057536563809785326870934852607534597326981279060203507671984533725766850874837962951623808264058960621417311261961005165 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 31421657023651067798847032854432609428673447911469681585184748167664256051188570507508686372718893237466977174182300649096369955615497820884555732373405901520896) * (14983013641191038035796657969681076731049274402365532677261709293205383325189862493280738054618307703717697703448438953922448137099980268900182596384718848000000000000000000000 : Int) = (16884709757264515608410517509921375805997862814849338470693040640288432461960425809502776514474454785148367642782810662240054332724249139414393126285096961338417134077579442607 : Int) * 31421657023651067798847032854432609428673447911469681585184748167664256051188570507508686372718893237466977174182300649096369955615497820884555732373405901520896 * 500000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G004082E0LogY * q11EdgeS005G004082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS005G004082E0LogY) * q11EdgeS005G004082E0LogP6) / ((1 : Rat) - (q11EdgeS005G004082E0LogY ^ 2))))) + ((q11EdgeS005G004082E0LogK : Rat) * L2.lo)) = N3.frac (16884709757264515608410517509921375805997862814849338470693040640288432461960425809502776514474454785148367642782810662240054332724249139414393126285096961338417134077579442607) (14983013641191038035796657969681076731049274402365532677261709293205383325189862493280738054618307703717697703448438953922448137099980268900182596384718848000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (117907334336787275096583076842109626692945506468600066154471926686209126027898286365045904427804108077529238120859735208146764171903354901 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (2856514274877369799895184804948419038970313446497243780471340742514932368289870046137153306610808476133361561289300059008760905055954347353141430215764172865536 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (31421657023651067798847032854432609428673447911469681585184748167664256051188570507508686372718893237466977174182300649096369955615497820884555732373405901520896 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-30581730110837572294372947919001198884216546194597789353410795057819702047080287431135730930209403821604033735399137503765717211545823240 : Int) * 2856514274877369799895184804948419038970313446497243780471340742514932368289870046137153306610808476133361561289300059008760905055954347353141430215764172865536 + (15856549308888544852690323219558028776669146064074922056292827704992139484121491456821714052381749166095717694539213334595583231732936830325927734375 : Int) * 117907334336787275096583076842109626692945506468600066154471926686209126027898286365045904427804108077529238120859735208146764171903354901) * (31421657023651067798847032854432609428673447911469681585184748167664256051188570507508686372718893237466977174182300649096369955615497820884555732373405901520896 : Int) = (-8149863111715043304520671436444501080977780903477088571917222649614165325087499912628387391457594275381327285196769048683088930447161227862496807044091550848915 : Int) * 117907334336787275096583076842109626692945506468600066154471926686209126027898286365045904427804108077529238120859735208146764171903354901 * 2856514274877369799895184804948419038970313446497243780471340742514932368289870046137153306610808476133361561289300059008760905055954347353141430215764172865536 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G004082E0LogY * q11EdgeS005G004082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G004082E0LogY) * q11EdgeS005G004082E0LogP6) / ((1 : Rat) - (q11EdgeS005G004082E0LogY ^ 2))))) = N3.frac (-8149863111715043304520671436444501080977780903477088571917222649614165325087499912628387391457594275381327285196769048683088930447161227862496807044091550848915) (31421657023651067798847032854432609428673447911469681585184748167664256051188570507508686372718893237466977174182300649096369955615497820884555732373405901520896) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (31421657023651067798847032854432609428673447911469681585184748167664256051188570507508686372718893237466977174182300649096369955615497820884555732373405901520896 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (848313699961 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (31421657023651067798847032854432609428673447911469681585184748167664256051188570507508686372718893237466977174182300649096369955615497820884555732373405901520896 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-8149863111715043304520671436444501080977780903477088571917222649614165325087499912628387391457594275381327285196769048683088930447161227862496807044091550848915 : Int) * 848313699961 + (1 : Int) * 31421657023651067798847032854432609428673447911469681585184748167664256051188570507508686372718893237466977174182300649096369955615497820884555732373405901520896) * (31421657023651067798847032854432609428673447911469681585184748167664256051188570507508686372718893237466977174182300649096369955615497820884555732373405901520896 : Int) = (-8149863111678003165919708569518876061996557347652231368044835450708609692866800275562764313163482101516648136412316476507517616481651003047937762920847568754579 : Int) * 31421657023651067798847032854432609428673447911469681585184748167664256051188570507508686372718893237466977174182300649096369955615497820884555732373405901520896 * 848313699961 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G004082E0LogY * q11EdgeS005G004082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G004082E0LogY) * q11EdgeS005G004082E0LogP6) / ((1 : Rat) - (q11EdgeS005G004082E0LogY ^ 2))))) + ((q11EdgeS005G004082E0LogUp - q11EdgeS005G004082E0LogDown) / q11EdgeS005G004082E0LogDown)) = N3.frac (-8149863111678003165919708569518876061996557347652231368044835450708609692866800275562764313163482101516648136412316476507517616481651003047937762920847568754579) (31421657023651067798847032854432609428673447911469681585184748167664256051188570507508686372718893237466977174182300649096369955615497820884555732373405901520896) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G004082E0LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (31421657023651067798847032854432609428673447911469681585184748167664256051188570507508686372718893237466977174182300649096369955615497820884555732373405901520896 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (14983013641191038035796657969681076731049274402365532677261709293205383325189862493280738054618307703717697703448438953922448137099980268900182596384718848000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-8149863111678003165919708569518876061996557347652231368044835450708609692866800275562764313163482101516648136412316476507517616481651003047937762920847568754579 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 31421657023651067798847032854432609428673447911469681585184748167664256051188570507508686372718893237466977174182300649096369955615497820884555732373405901520896) * (14983013641191038035796657969681076731049274402365532677261709293205383325189862493280738054618307703717697703448438953922448137099980268900182596384718848000000000000000000000 : Int) = (16884709757448519544920295612668393792967426420453721765818707439817954978640616945887561404862260258491308451643587634023867791011954397407555469454140210417337074770837161553 : Int) * 31421657023651067798847032854432609428673447911469681585184748167664256051188570507508686372718893237466977174182300649096369955615497820884555732373405901520896 * 250000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G004082E0LogY * q11EdgeS005G004082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G004082E0LogY) * q11EdgeS005G004082E0LogP6) / ((1 : Rat) - (q11EdgeS005G004082E0LogY ^ 2))))) + ((q11EdgeS005G004082E0LogUp - q11EdgeS005G004082E0LogDown) / q11EdgeS005G004082E0LogDown)) + ((q11EdgeS005G004082E0LogK : Rat) * L2.hi)) = N3.frac (16884709757448519544920295612668393792967426420453721765818707439817954978640616945887561404862260258491308451643587634023867791011954397407555469454140210417337074770837161553) (14983013641191038035796657969681076731049274402365532677261709293205383325189862493280738054618307703717697703448438953922448137099980268900182596384718848000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (14983013641191038035796657969681076731049274402365532677261709293205383325189862493280738054618307703717697703448438953922448137099980268900182596384718848000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (1239065461349 : Int) * 14983013641191038035796657969681076731049274402365532677261709293205383325189862493280738054618307703717697703448438953922448137099980268900182596384718848000000000000000000000 ≤ (16884709757264515608410517509921375805997862814849338470693040640288432461960425809502776514474454785148367642782810662240054332724249139414393126285096961338417134077579442607 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (16884709757264515608410517509921375805997862814849338470693040640288432461960425809502776514474454785148367642782810662240054332724249139414393126285096961338417134077579442607 : Int) * 1099511627776 < ((1239065461349 : Int)+1) * 14983013641191038035796657969681076731049274402365532677261709293205383325189862493280738054618307703717697703448438953922448137099980268900182596384718848000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G004082E0LogY * q11EdgeS005G004082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS005G004082E0LogY) * q11EdgeS005G004082E0LogP6) / ((1 : Rat) - (q11EdgeS005G004082E0LogY ^ 2))))) + ((q11EdgeS005G004082E0LogK : Rat) * L2.lo))) = N3.frac (1239065461349) 1099511627776 := root129_rdn_cert (1239065461349 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (14983013641191038035796657969681076731049274402365532677261709293205383325189862493280738054618307703717697703448438953922448137099980268900182596384718848000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((1239065461364 : Int)-1) * 14983013641191038035796657969681076731049274402365532677261709293205383325189862493280738054618307703717697703448438953922448137099980268900182596384718848000000000000000000000 < (16884709757448519544920295612668393792967426420453721765818707439817954978640616945887561404862260258491308451643587634023867791011954397407555469454140210417337074770837161553 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (16884709757448519544920295612668393792967426420453721765818707439817954978640616945887561404862260258491308451643587634023867791011954397407555469454140210417337074770837161553 : Int) * 1099511627776 ≤ (1239065461364 : Int) * 14983013641191038035796657969681076731049274402365532677261709293205383325189862493280738054618307703717697703448438953922448137099980268900182596384718848000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G004082E0LogY * q11EdgeS005G004082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G004082E0LogY) * q11EdgeS005G004082E0LogP6) / ((1 : Rat) - (q11EdgeS005G004082E0LogY ^ 2))))) + ((q11EdgeS005G004082E0LogUp - q11EdgeS005G004082E0LogDown) / q11EdgeS005G004082E0LogDown)) + ((q11EdgeS005G004082E0LogK : Rat) * L2.hi))) = N3.frac (1239065461364) 1099511627776 := root129_rup_cert (1239065461364 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G004082E0LogPositive.lo = N3.frac (1239065461349) (1099511627776) := by simp only [q11EdgeS005G004082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G004082E0LogPositive.hi = N3.frac (309766365341) (274877906944) := by simp only [q11EdgeS005G004082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (1239065461349 : Int) * 1099511627776 = (1239065461349 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G004082E0LogY * q11EdgeS005G004082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS005G004082E0LogY) * q11EdgeS005G004082E0LogP6) / ((1 : Rat) - (q11EdgeS005G004082E0LogY ^ 2))))) + ((q11EdgeS005G004082E0LogK : Rat) * L2.lo))) = q11EdgeS005G004082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (1239065461364 : Int) * 274877906944 = (309766365341 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G004082E0LogY * q11EdgeS005G004082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G004082E0LogY) * q11EdgeS005G004082E0LogP6) / ((1 : Rat) - (q11EdgeS005G004082E0LogY ^ 2))))) + ((q11EdgeS005G004082E0LogUp - q11EdgeS005G004082E0LogDown) / q11EdgeS005G004082E0LogDown)) + ((q11EdgeS005G004082E0LogK : Rat) * L2.hi))) = q11EdgeS005G004082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G004082E0LogValue : QI := ⟨((1239065461349 : Rat) / 1099511627776), ((309766365341 : Rat) / 274877906944)⟩
theorem q11EdgeS005G004082E0LogValue_exact : logI q11EdgeS005G004082E0LogArgument = q11EdgeS005G004082E0LogValue := by
  refine q11LogI082_exact q11EdgeS005G004082E0LogArgument q11EdgeS005G004082E0LogK q11EdgeS005G004082E0LogPositive q11EdgeS005G004082E0LogValue q11EdgeS005G004082E0LogK_exact q11EdgeS005G004082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G004082E0LogArgument = N3.frac (879207045280165607093419956748420165977281) (284888234609376841934138048887332025000000) := by simp only [q11EdgeS005G004082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (284888234609376841934138048887332025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 284888234609376841934138048887332025000000 < (879207045280165607093419956748420165977281 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G004082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G004082E0LogPositive.lo = N3.frac (1239065461349) (1099511627776) := by simp only [q11EdgeS005G004082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G004082E0LogPositive.hi = N3.frac (309766365341) (274877906944) := by simp only [q11EdgeS005G004082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G004082E0LogValue.lo = N3.frac (1239065461349) (1099511627776) := by simp only [q11EdgeS005G004082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G004082E0LogValue.hi = N3.frac (309766365341) (274877906944) := by simp only [q11EdgeS005G004082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1239065461349 : Int) * 1099511627776 = (1239065461349 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G004082E0LogPositive.lo = q11EdgeS005G004082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (309766365341 : Int) * 274877906944 = (309766365341 : Int) * 274877906944 := by decide +kernel
  have hBridge20 : q11EdgeS005G004082E0LogPositive.hi = q11EdgeS005G004082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G004082E0AtanMagnitude : Rat := ((718768366486428045409 : Rat) / 602145398237500000000)
def q11EdgeS005G004082E0AtanReduced : Rat := ((602145398237500000000 : Rat) / 718768366486428045409)
def q11EdgeS005G004082E0AtanRatio : Rat := ((252276493490715863773 : Rat) / 4681509660658212181636)
def q11EdgeS005G004082E0AtanDown : Rat := ((14812579601 : Rat) / 274877906944)
def q11EdgeS005G004082E0AtanUp : Rat := ((59250318405 : Rat) / 1099511627776)
def q11EdgeS005G004082E0AtanIndex : Nat := 3
theorem q11EdgeS005G004082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G004082E0AtanArgument = q11EdgeS005G004082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS005G004082E0AtanArgument = N3.frac (718768366486428045409) (602145398237500000000) := by simp only [q11EdgeS005G004082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (602145398237500000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 602145398237500000000 ≤ (718768366486428045409 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G004082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G004082E0AtanMagnitude = N3.frac (718768366486428045409) (602145398237500000000) := by simp only [q11EdgeS005G004082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (718768366486428045409 : Int) * 602145398237500000000 = (718768366486428045409 : Int) * 602145398237500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G004082E0AtanArgument = q11EdgeS005G004082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G004082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS005G004082E0AtanMagnitude = q11EdgeS005G004082E0AtanReduced := by
  have hBridge1 : q11EdgeS005G004082E0AtanMagnitude = N3.frac (718768366486428045409) (602145398237500000000) := by simp only [q11EdgeS005G004082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (602145398237500000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 602145398237500000000 < (718768366486428045409 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G004082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (718768366486428045409 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (718768366486428045409 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 602145398237500000000 * (718768366486428045409 : Int) = (602145398237500000000 : Int) * 1 * (718768366486428045409 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G004082E0AtanMagnitude) = N3.frac (602145398237500000000) (718768366486428045409) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G004082E0AtanReduced = N3.frac (602145398237500000000) (718768366486428045409) := by simp only [q11EdgeS005G004082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (718768366486428045409 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (718768366486428045409 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (602145398237500000000 : Int) * 718768366486428045409 = (602145398237500000000 : Int) * 718768366486428045409 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G004082E0AtanMagnitude) = q11EdgeS005G004082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G004082E0AtanIndex_exact : atIdx q11EdgeS005G004082E0AtanReduced = q11EdgeS005G004082E0AtanIndex := by
  have hBridge1 : q11EdgeS005G004082E0AtanReduced = N3.frac (602145398237500000000) (718768366486428045409) := by simp only [q11EdgeS005G004082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (718768366486428045409 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 718768366486428045409 ≤ (602145398237500000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G004082E0AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (718768366486428045409 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 718768366486428045409 ≤ (602145398237500000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G004082E0AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (718768366486428045409 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 718768366486428045409 ≤ (602145398237500000000 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G004082E0AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G004082E0AtanIndex]
theorem q11EdgeS005G004082E0AtanRatio_exact : (q11EdgeS005G004082E0AtanReduced - (q11EdgeS005G004082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS005G004082E0AtanReduced * ((q11EdgeS005G004082E0AtanIndex : Rat) / 4)) = q11EdgeS005G004082E0AtanRatio := by
  have hBridge1 : q11EdgeS005G004082E0AtanReduced = N3.frac (602145398237500000000) (718768366486428045409) := by simp only [q11EdgeS005G004082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G004082E0AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G004082E0AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G004082E0AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G004082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (718768366486428045409 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2875073465945712181636 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((602145398237500000000 : Int) * 4 - (3 : Int) * 718768366486428045409) * (2875073465945712181636 : Int) = (252276493490715863773 : Int) * 718768366486428045409 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G004082E0AtanReduced - ((q11EdgeS005G004082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (252276493490715863773) (2875073465945712181636) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (718768366486428045409 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (718768366486428045409 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (602145398237500000000 : Int) * (3 : Int) * (718768366486428045409 : Int) = (451609048678125000000 : Int) * 718768366486428045409 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G004082E0AtanReduced * ((q11EdgeS005G004082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (451609048678125000000) (718768366486428045409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (718768366486428045409 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (718768366486428045409 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 718768366486428045409 + (451609048678125000000 : Int) * 1) * (718768366486428045409 : Int) = (1170377415164553045409 : Int) * 1 * 718768366486428045409 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G004082E0AtanReduced * ((q11EdgeS005G004082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1170377415164553045409) (718768366486428045409) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2875073465945712181636 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (718768366486428045409 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4681509660658212181636 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1170377415164553045409 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (252276493490715863773 : Int) * 718768366486428045409 * (4681509660658212181636 : Int) = (252276493490715863773 : Int) * 2875073465945712181636 * (1170377415164553045409 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G004082E0AtanReduced - ((q11EdgeS005G004082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G004082E0AtanReduced * ((q11EdgeS005G004082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (252276493490715863773) (4681509660658212181636) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G004082E0AtanRatio = N3.frac (252276493490715863773) (4681509660658212181636) := by simp only [q11EdgeS005G004082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (4681509660658212181636 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (4681509660658212181636 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (252276493490715863773 : Int) * 4681509660658212181636 = (252276493490715863773 : Int) * 4681509660658212181636 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G004082E0AtanReduced - ((q11EdgeS005G004082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G004082E0AtanReduced * ((q11EdgeS005G004082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G004082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G004082E0AtanDown_exact : rdn q11EdgeS005G004082E0AtanRatio = q11EdgeS005G004082E0AtanDown := by
  have hBridge1 : q11EdgeS005G004082E0AtanRatio = N3.frac (252276493490715863773) (4681509660658212181636) := by simp only [q11EdgeS005G004082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (4681509660658212181636 : Nat) := by decide +kernel
  have hInt3 : (59250318404 : Int) * 4681509660658212181636 ≤ (252276493490715863773 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (252276493490715863773 : Int) * 1099511627776 < ((59250318404 : Int)+1) * 4681509660658212181636 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G004082E0AtanRatio) = N3.frac (59250318404) 1099511627776 := root129_rdn_cert (59250318404 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G004082E0AtanDown = N3.frac (14812579601) (274877906944) := by simp only [q11EdgeS005G004082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (59250318404 : Int) * 274877906944 = (14812579601 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G004082E0AtanRatio) = q11EdgeS005G004082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G004082E0AtanUp_exact : rup q11EdgeS005G004082E0AtanRatio = q11EdgeS005G004082E0AtanUp := by
  have hBridge1 : q11EdgeS005G004082E0AtanRatio = N3.frac (252276493490715863773) (4681509660658212181636) := by simp only [q11EdgeS005G004082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (4681509660658212181636 : Nat) := by decide +kernel
  have hInt3 : ((59250318405 : Int)-1) * 4681509660658212181636 < (252276493490715863773 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (252276493490715863773 : Int) * 1099511627776 ≤ (59250318405 : Int) * 4681509660658212181636 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G004082E0AtanRatio) = N3.frac (59250318405) 1099511627776 := root129_rup_cert (59250318405 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G004082E0AtanUp = N3.frac (59250318405) (1099511627776) := by simp only [q11EdgeS005G004082E0AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (59250318405 : Int) * 1099511627776 = (59250318405 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G004082E0AtanRatio) = q11EdgeS005G004082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G004082E0AtanH0 : Rat := ((8524751670349002456562900760956667358491959328625855156273649700819182391753052213520315087608365372168153859974437093 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS005G004082E0AtanH1 : Rat := ((37578971185271456276789892079557016616270159169650286957158713719084465634025317928452894620347 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS005G004082E0AtanH2 : Rat := ((298313236863935505395387499071889822861295390770092573631836820788954533 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS005G004082E0AtanH3 : Rat := ((563916587001559584644052877635509408754490666495 : Rat) / (693 * 2 ^ 152))
def q11EdgeS005G004082E0AtanH4 : Rat := ((829161788355133905737687 : Rat) / (99 * 2 ^ 76))
def q11EdgeS005G004082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G004082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G004082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G004082E0AtanP1 : Rat := ((219412514435961319201 : Rat) / (1 * 2 ^ 76))
def q11EdgeS005G004082E0AtanP2 : Rat := ((48141851491110934295358034467476211278401 : Rat) / (1 * 2 ^ 152))
def q11EdgeS005G004082E0AtanP3 : Rat := ((10562924685267283831476676713047528828844473908131094637877601 : Rat) / (1 * 2 ^ 228))
def q11EdgeS005G004082E0AtanP4 : Rat := ((2317637864992180087825782758431684649507838932426563901516300158476210314729116801 : Rat) / (1 * 2 ^ 304))
def q11EdgeS005G004082E0AtanP5 : Rat := ((508518751509927284462775755682842917430041748507047282384652124310435375641420757091476875529572996001 : Rat) / (1 * 2 ^ 380))
def q11EdgeS005G004082E0AtanP6 : Rat := ((111575377906628947187884177554597660206151750009747508252521443084088051433862939660516044032313126888349675338821857515201 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS005G004082E0AtanH6_exact : hsum (-q11EdgeS005G004082E0AtanDown ^ 2) 6 0 = q11EdgeS005G004082E0AtanH6 := by
  have hBridge1 : q11EdgeS005G004082E0AtanDown = N3.frac (14812579601) (274877906944) := by simp only [q11EdgeS005G004082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14812579601 : Int) * (14812579601 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (219412514435961319201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G004082E0AtanDown * q11EdgeS005G004082E0AtanDown) = N3.frac (219412514435961319201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082E0AtanDown ^ 2) = (q11EdgeS005G004082E0AtanDown * q11EdgeS005G004082E0AtanDown) := pow_two q11EdgeS005G004082E0AtanDown
  have hBridge8 : (q11EdgeS005G004082E0AtanDown ^ 2) = N3.frac (219412514435961319201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082E0AtanDown ^ 2)) = N3.frac (-219412514435961319201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (219412514435961319201) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082E0AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G004082E0AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G004082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G004082E0AtanH5_exact : hsum (-q11EdgeS005G004082E0AtanDown ^ 2) 5 1 = q11EdgeS005G004082E0AtanH5 := by
  have hBridge1 : q11EdgeS005G004082E0AtanDown = N3.frac (14812579601) (274877906944) := by simp only [q11EdgeS005G004082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14812579601 : Int) * (14812579601 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (219412514435961319201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G004082E0AtanDown * q11EdgeS005G004082E0AtanDown) = N3.frac (219412514435961319201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082E0AtanDown ^ 2) = (q11EdgeS005G004082E0AtanDown * q11EdgeS005G004082E0AtanDown) := pow_two q11EdgeS005G004082E0AtanDown
  have hBridge8 : (q11EdgeS005G004082E0AtanDown ^ 2) = N3.frac (219412514435961319201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082E0AtanDown ^ 2)) = N3.frac (-219412514435961319201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (219412514435961319201) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082E0AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G004082E0AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G004082E0AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G004082E0AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-219412514435961319201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G004082E0AtanDown ^ 2)) * q11EdgeS005G004082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G004082E0AtanDown ^ 2)) * q11EdgeS005G004082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G004082E0AtanDown ^ 2)) * q11EdgeS005G004082E0AtanH6)) = q11EdgeS005G004082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G004082E0AtanDown ^ 2) 5 0 q11EdgeS005G004082E0AtanH6 q11EdgeS005G004082E0AtanH5 q11EdgeS005G004082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2728d18a10f1b181 : q11EdgeS005G004082E0AtanH4 = N3.frac (829161788355133905737687) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G004082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082E0AtanH4_exact : hsum (-q11EdgeS005G004082E0AtanDown ^ 2) 4 2 = q11EdgeS005G004082E0AtanH4 := by
  have hBridge1 : q11EdgeS005G004082E0AtanDown = N3.frac (14812579601) (274877906944) := by simp only [q11EdgeS005G004082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14812579601 : Int) * (14812579601 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (219412514435961319201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G004082E0AtanDown * q11EdgeS005G004082E0AtanDown) = N3.frac (219412514435961319201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082E0AtanDown ^ 2) = (q11EdgeS005G004082E0AtanDown * q11EdgeS005G004082E0AtanDown) := pow_two q11EdgeS005G004082E0AtanDown
  have hBridge8 : (q11EdgeS005G004082E0AtanDown ^ 2) = N3.frac (219412514435961319201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082E0AtanDown ^ 2)) = N3.frac (-219412514435961319201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (219412514435961319201) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082E0AtanH4 = N3.frac (829161788355133905737687) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_2728d18a10f1b181
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G004082E0AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G004082E0AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-219412514435961319201 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-219412514435961319201 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G004082E0AtanDown ^ 2)) * q11EdgeS005G004082E0AtanH5) = N3.frac (-219412514435961319201) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-219412514435961319201 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (829161788355133905737687 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G004082E0AtanDown ^ 2)) * q11EdgeS005G004082E0AtanH5)) = N3.frac (829161788355133905737687) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (829161788355133905737687 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (829161788355133905737687 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G004082E0AtanDown ^ 2)) * q11EdgeS005G004082E0AtanH5)) = q11EdgeS005G004082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G004082E0AtanDown ^ 2) 4 1 q11EdgeS005G004082E0AtanH5 q11EdgeS005G004082E0AtanH4 q11EdgeS005G004082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_45b9f3997948e23d : q11EdgeS005G004082E0AtanH3 = N3.frac (563916587001559584644052877635509408754490666495) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G004082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082E0AtanH3_exact : hsum (-q11EdgeS005G004082E0AtanDown ^ 2) 3 3 = q11EdgeS005G004082E0AtanH3 := by
  have hBridge1 : q11EdgeS005G004082E0AtanDown = N3.frac (14812579601) (274877906944) := by simp only [q11EdgeS005G004082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14812579601 : Int) * (14812579601 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (219412514435961319201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G004082E0AtanDown * q11EdgeS005G004082E0AtanDown) = N3.frac (219412514435961319201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082E0AtanDown ^ 2) = (q11EdgeS005G004082E0AtanDown * q11EdgeS005G004082E0AtanDown) := pow_two q11EdgeS005G004082E0AtanDown
  have hBridge8 : (q11EdgeS005G004082E0AtanDown ^ 2) = N3.frac (219412514435961319201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082E0AtanDown ^ 2)) = N3.frac (-219412514435961319201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (219412514435961319201) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082E0AtanH3 = N3.frac (563916587001559584644052877635509408754490666495) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_45b9f3997948e23d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G004082E0AtanH4 = N3.frac (829161788355133905737687) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_2728d18a10f1b181
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-219412514435961319201 : Int) * (829161788355133905737687 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-181928472857218322146909466641523607582428087 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G004082E0AtanDown ^ 2)) * q11EdgeS005G004082E0AtanH4) = N3.frac (-181928472857218322146909466641523607582428087) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-181928472857218322146909466641523607582428087 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (563916587001559584644052877635509408754490666495 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G004082E0AtanDown ^ 2)) * q11EdgeS005G004082E0AtanH4)) = N3.frac (563916587001559584644052877635509408754490666495) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (563916587001559584644052877635509408754490666495 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (563916587001559584644052877635509408754490666495 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G004082E0AtanDown ^ 2)) * q11EdgeS005G004082E0AtanH4)) = q11EdgeS005G004082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G004082E0AtanDown ^ 2) 3 2 q11EdgeS005G004082E0AtanH4 q11EdgeS005G004082E0AtanH3 q11EdgeS005G004082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d5d860e98ad3bdcb : q11EdgeS005G004082E0AtanH2 = N3.frac (298313236863935505395387499071889822861295390770092573631836820788954533) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G004082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082E0AtanH2_exact : hsum (-q11EdgeS005G004082E0AtanDown ^ 2) 2 4 = q11EdgeS005G004082E0AtanH2 := by
  have hBridge1 : q11EdgeS005G004082E0AtanDown = N3.frac (14812579601) (274877906944) := by simp only [q11EdgeS005G004082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14812579601 : Int) * (14812579601 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (219412514435961319201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G004082E0AtanDown * q11EdgeS005G004082E0AtanDown) = N3.frac (219412514435961319201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082E0AtanDown ^ 2) = (q11EdgeS005G004082E0AtanDown * q11EdgeS005G004082E0AtanDown) := pow_two q11EdgeS005G004082E0AtanDown
  have hBridge8 : (q11EdgeS005G004082E0AtanDown ^ 2) = N3.frac (219412514435961319201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082E0AtanDown ^ 2)) = N3.frac (-219412514435961319201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (219412514435961319201) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082E0AtanH2 = N3.frac (298313236863935505395387499071889822861295390770092573631836820788954533) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_d5d860e98ad3bdcb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G004082E0AtanH3 = N3.frac (563916587001559584644052877635509408754490666495) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_45b9f3997948e23d
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-219412514435961319201 : Int) * (563916587001559584644052877635509408754490666495 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-123730356286157729576072842596768409598653317407458807728001930870495 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G004082E0AtanDown ^ 2)) * q11EdgeS005G004082E0AtanH3) = N3.frac (-123730356286157729576072842596768409598653317407458807728001930870495) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-123730356286157729576072842596768409598653317407458807728001930870495 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298313236863935505395387499071889822861295390770092573631836820788954533 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G004082E0AtanDown ^ 2)) * q11EdgeS005G004082E0AtanH3)) = N3.frac (298313236863935505395387499071889822861295390770092573631836820788954533) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298313236863935505395387499071889822861295390770092573631836820788954533 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298313236863935505395387499071889822861295390770092573631836820788954533 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G004082E0AtanDown ^ 2)) * q11EdgeS005G004082E0AtanH3)) = q11EdgeS005G004082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G004082E0AtanDown ^ 2) 2 3 q11EdgeS005G004082E0AtanH3 q11EdgeS005G004082E0AtanH2 q11EdgeS005G004082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a16f59078c40d501 : q11EdgeS005G004082E0AtanH1 = N3.frac (37578971185271456276789892079557016616270159169650286957158713719084465634025317928452894620347) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G004082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082E0AtanH1_exact : hsum (-q11EdgeS005G004082E0AtanDown ^ 2) 1 5 = q11EdgeS005G004082E0AtanH1 := by
  have hBridge1 : q11EdgeS005G004082E0AtanDown = N3.frac (14812579601) (274877906944) := by simp only [q11EdgeS005G004082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14812579601 : Int) * (14812579601 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (219412514435961319201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G004082E0AtanDown * q11EdgeS005G004082E0AtanDown) = N3.frac (219412514435961319201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082E0AtanDown ^ 2) = (q11EdgeS005G004082E0AtanDown * q11EdgeS005G004082E0AtanDown) := pow_two q11EdgeS005G004082E0AtanDown
  have hBridge8 : (q11EdgeS005G004082E0AtanDown ^ 2) = N3.frac (219412514435961319201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082E0AtanDown ^ 2)) = N3.frac (-219412514435961319201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (219412514435961319201) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082E0AtanH1 = N3.frac (37578971185271456276789892079557016616270159169650286957158713719084465634025317928452894620347) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_a16f59078c40d501
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G004082E0AtanH2 = N3.frac (298313236863935505395387499071889822861295390770092573631836820788954533) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_d5d860e98ad3bdcb
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-219412514435961319201 : Int) * (298313236863935505395387499071889822861295390770092573631836820788954533 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-65453657389846597450984242248291799960976745296214954597161784984500785601144401816288888133 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G004082E0AtanDown ^ 2)) * q11EdgeS005G004082E0AtanH2) = N3.frac (-65453657389846597450984242248291799960976745296214954597161784984500785601144401816288888133) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-65453657389846597450984242248291799960976745296214954597161784984500785601144401816288888133 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37578971185271456276789892079557016616270159169650286957158713719084465634025317928452894620347 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G004082E0AtanDown ^ 2)) * q11EdgeS005G004082E0AtanH2)) = N3.frac (37578971185271456276789892079557016616270159169650286957158713719084465634025317928452894620347) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37578971185271456276789892079557016616270159169650286957158713719084465634025317928452894620347 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37578971185271456276789892079557016616270159169650286957158713719084465634025317928452894620347 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G004082E0AtanDown ^ 2)) * q11EdgeS005G004082E0AtanH2)) = q11EdgeS005G004082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G004082E0AtanDown ^ 2) 1 4 q11EdgeS005G004082E0AtanH2 q11EdgeS005G004082E0AtanH1 q11EdgeS005G004082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8f03b393399eeb79 : q11EdgeS005G004082E0AtanH0 = N3.frac (8524751670349002456562900760956667358491959328625855156273649700819182391753052213520315087608365372168153859974437093) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G004082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082E0AtanH0_exact : hsum (-q11EdgeS005G004082E0AtanDown ^ 2) 0 6 = q11EdgeS005G004082E0AtanH0 := by
  have hBridge1 : q11EdgeS005G004082E0AtanDown = N3.frac (14812579601) (274877906944) := by simp only [q11EdgeS005G004082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14812579601 : Int) * (14812579601 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (219412514435961319201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G004082E0AtanDown * q11EdgeS005G004082E0AtanDown) = N3.frac (219412514435961319201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082E0AtanDown ^ 2) = (q11EdgeS005G004082E0AtanDown * q11EdgeS005G004082E0AtanDown) := pow_two q11EdgeS005G004082E0AtanDown
  have hBridge8 : (q11EdgeS005G004082E0AtanDown ^ 2) = N3.frac (219412514435961319201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082E0AtanDown ^ 2)) = N3.frac (-219412514435961319201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (219412514435961319201) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082E0AtanH0 = N3.frac (8524751670349002456562900760956667358491959328625855156273649700819182391753052213520315087608365372168153859974437093) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_8f03b393399eeb79
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G004082E0AtanH1 = N3.frac (37578971185271456276789892079557016616270159169650286957158713719084465634025317928452894620347) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_a16f59078c40d501
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-219412514435961319201 : Int) * (37578971185271456276789892079557016616270159169650286957158713719084465634025317928452894620347 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-8245296557676947846278860730684006170621707134318137753902589537781729386812459514086948215149171294031514176382747 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G004082E0AtanDown ^ 2)) * q11EdgeS005G004082E0AtanH1) = N3.frac (-8245296557676947846278860730684006170621707134318137753902589537781729386812459514086948215149171294031514176382747) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-8245296557676947846278860730684006170621707134318137753902589537781729386812459514086948215149171294031514176382747 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8524751670349002456562900760956667358491959328625855156273649700819182391753052213520315087608365372168153859974437093 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G004082E0AtanDown ^ 2)) * q11EdgeS005G004082E0AtanH1)) = N3.frac (8524751670349002456562900760956667358491959328625855156273649700819182391753052213520315087608365372168153859974437093) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8524751670349002456562900760956667358491959328625855156273649700819182391753052213520315087608365372168153859974437093 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8524751670349002456562900760956667358491959328625855156273649700819182391753052213520315087608365372168153859974437093 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G004082E0AtanDown ^ 2)) * q11EdgeS005G004082E0AtanH1)) = q11EdgeS005G004082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G004082E0AtanDown ^ 2) 0 5 q11EdgeS005G004082E0AtanH1 q11EdgeS005G004082E0AtanH0 q11EdgeS005G004082E0AtanH1_exact hBridge33
theorem q11EdgeS005G004082E0AtanP0_exact : (q11EdgeS005G004082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G004082E0AtanP0 := by
  have hBridge1 : q11EdgeS005G004082E0AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G004082E0AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G004082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_381e7a127b1ca480 : q11EdgeS005G004082E0AtanP1 = N3.frac (219412514435961319201) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G004082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082E0AtanP1_exact : (q11EdgeS005G004082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G004082E0AtanP1 := by
  have hBridge1 : q11EdgeS005G004082E0AtanP1 = N3.frac (219412514435961319201) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_381e7a127b1ca480
  have hBridge2 : q11EdgeS005G004082E0AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G004082E0AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082E0AtanDown = N3.frac (14812579601) (274877906944) := by simp only [q11EdgeS005G004082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14812579601 : Int) * (14812579601 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (219412514435961319201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G004082E0AtanDown * q11EdgeS005G004082E0AtanDown) = N3.frac (219412514435961319201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082E0AtanDown ^ 2) = (q11EdgeS005G004082E0AtanDown * q11EdgeS005G004082E0AtanDown) := pow_two q11EdgeS005G004082E0AtanDown
  have hBridge10 : (q11EdgeS005G004082E0AtanDown ^ 2) = N3.frac (219412514435961319201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (219412514435961319201 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (219412514435961319201 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G004082E0AtanP0 * (q11EdgeS005G004082E0AtanDown ^ 2)) = N3.frac (219412514435961319201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (219412514435961319201 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (219412514435961319201 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G004082E0AtanP0 * (q11EdgeS005G004082E0AtanDown ^ 2)) = q11EdgeS005G004082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082E0AtanDown ^ 2) 0 q11EdgeS005G004082E0AtanP0 q11EdgeS005G004082E0AtanP1 q11EdgeS005G004082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9a4e5607439c9e53 : q11EdgeS005G004082E0AtanP2 = N3.frac (48141851491110934295358034467476211278401) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G004082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082E0AtanP2_exact : (q11EdgeS005G004082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G004082E0AtanP2 := by
  have hBridge1 : q11EdgeS005G004082E0AtanP2 = N3.frac (48141851491110934295358034467476211278401) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_9a4e5607439c9e53
  have hBridge2 : q11EdgeS005G004082E0AtanP1 = N3.frac (219412514435961319201) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_381e7a127b1ca480
  have hBridge3 : q11EdgeS005G004082E0AtanDown = N3.frac (14812579601) (274877906944) := by simp only [q11EdgeS005G004082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14812579601 : Int) * (14812579601 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (219412514435961319201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G004082E0AtanDown * q11EdgeS005G004082E0AtanDown) = N3.frac (219412514435961319201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082E0AtanDown ^ 2) = (q11EdgeS005G004082E0AtanDown * q11EdgeS005G004082E0AtanDown) := pow_two q11EdgeS005G004082E0AtanDown
  have hBridge10 : (q11EdgeS005G004082E0AtanDown ^ 2) = N3.frac (219412514435961319201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (219412514435961319201 : Int) * (219412514435961319201 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (48141851491110934295358034467476211278401 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G004082E0AtanP1 * (q11EdgeS005G004082E0AtanDown ^ 2)) = N3.frac (48141851491110934295358034467476211278401) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (48141851491110934295358034467476211278401 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (48141851491110934295358034467476211278401 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G004082E0AtanP1 * (q11EdgeS005G004082E0AtanDown ^ 2)) = q11EdgeS005G004082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082E0AtanDown ^ 2) 1 q11EdgeS005G004082E0AtanP1 q11EdgeS005G004082E0AtanP2 q11EdgeS005G004082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7094b471f588302d : q11EdgeS005G004082E0AtanP3 = N3.frac (10562924685267283831476676713047528828844473908131094637877601) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G004082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082E0AtanP3_exact : (q11EdgeS005G004082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G004082E0AtanP3 := by
  have hBridge1 : q11EdgeS005G004082E0AtanP3 = N3.frac (10562924685267283831476676713047528828844473908131094637877601) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_7094b471f588302d
  have hBridge2 : q11EdgeS005G004082E0AtanP2 = N3.frac (48141851491110934295358034467476211278401) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_9a4e5607439c9e53
  have hBridge3 : q11EdgeS005G004082E0AtanDown = N3.frac (14812579601) (274877906944) := by simp only [q11EdgeS005G004082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14812579601 : Int) * (14812579601 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (219412514435961319201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G004082E0AtanDown * q11EdgeS005G004082E0AtanDown) = N3.frac (219412514435961319201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082E0AtanDown ^ 2) = (q11EdgeS005G004082E0AtanDown * q11EdgeS005G004082E0AtanDown) := pow_two q11EdgeS005G004082E0AtanDown
  have hBridge10 : (q11EdgeS005G004082E0AtanDown ^ 2) = N3.frac (219412514435961319201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (48141851491110934295358034467476211278401 : Int) * (219412514435961319201 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (10562924685267283831476676713047528828844473908131094637877601 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G004082E0AtanP2 * (q11EdgeS005G004082E0AtanDown ^ 2)) = N3.frac (10562924685267283831476676713047528828844473908131094637877601) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10562924685267283831476676713047528828844473908131094637877601 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (10562924685267283831476676713047528828844473908131094637877601 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G004082E0AtanP2 * (q11EdgeS005G004082E0AtanDown ^ 2)) = q11EdgeS005G004082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082E0AtanDown ^ 2) 2 q11EdgeS005G004082E0AtanP2 q11EdgeS005G004082E0AtanP3 q11EdgeS005G004082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e8a879752e28f9af : q11EdgeS005G004082E0AtanP4 = N3.frac (2317637864992180087825782758431684649507838932426563901516300158476210314729116801) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G004082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082E0AtanP4_exact : (q11EdgeS005G004082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G004082E0AtanP4 := by
  have hBridge1 : q11EdgeS005G004082E0AtanP4 = N3.frac (2317637864992180087825782758431684649507838932426563901516300158476210314729116801) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_e8a879752e28f9af
  have hBridge2 : q11EdgeS005G004082E0AtanP3 = N3.frac (10562924685267283831476676713047528828844473908131094637877601) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_7094b471f588302d
  have hBridge3 : q11EdgeS005G004082E0AtanDown = N3.frac (14812579601) (274877906944) := by simp only [q11EdgeS005G004082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14812579601 : Int) * (14812579601 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (219412514435961319201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G004082E0AtanDown * q11EdgeS005G004082E0AtanDown) = N3.frac (219412514435961319201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082E0AtanDown ^ 2) = (q11EdgeS005G004082E0AtanDown * q11EdgeS005G004082E0AtanDown) := pow_two q11EdgeS005G004082E0AtanDown
  have hBridge10 : (q11EdgeS005G004082E0AtanDown ^ 2) = N3.frac (219412514435961319201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10562924685267283831476676713047528828844473908131094637877601 : Int) * (219412514435961319201 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (2317637864992180087825782758431684649507838932426563901516300158476210314729116801 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G004082E0AtanP3 * (q11EdgeS005G004082E0AtanDown ^ 2)) = N3.frac (2317637864992180087825782758431684649507838932426563901516300158476210314729116801) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2317637864992180087825782758431684649507838932426563901516300158476210314729116801 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (2317637864992180087825782758431684649507838932426563901516300158476210314729116801 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G004082E0AtanP3 * (q11EdgeS005G004082E0AtanDown ^ 2)) = q11EdgeS005G004082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082E0AtanDown ^ 2) 3 q11EdgeS005G004082E0AtanP3 q11EdgeS005G004082E0AtanP4 q11EdgeS005G004082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_cfe41607e4b8b42b : q11EdgeS005G004082E0AtanP5 = N3.frac (508518751509927284462775755682842917430041748507047282384652124310435375641420757091476875529572996001) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G004082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082E0AtanP5_exact : (q11EdgeS005G004082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G004082E0AtanP5 := by
  have hBridge1 : q11EdgeS005G004082E0AtanP5 = N3.frac (508518751509927284462775755682842917430041748507047282384652124310435375641420757091476875529572996001) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_cfe41607e4b8b42b
  have hBridge2 : q11EdgeS005G004082E0AtanP4 = N3.frac (2317637864992180087825782758431684649507838932426563901516300158476210314729116801) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_e8a879752e28f9af
  have hBridge3 : q11EdgeS005G004082E0AtanDown = N3.frac (14812579601) (274877906944) := by simp only [q11EdgeS005G004082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14812579601 : Int) * (14812579601 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (219412514435961319201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G004082E0AtanDown * q11EdgeS005G004082E0AtanDown) = N3.frac (219412514435961319201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082E0AtanDown ^ 2) = (q11EdgeS005G004082E0AtanDown * q11EdgeS005G004082E0AtanDown) := pow_two q11EdgeS005G004082E0AtanDown
  have hBridge10 : (q11EdgeS005G004082E0AtanDown ^ 2) = N3.frac (219412514435961319201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2317637864992180087825782758431684649507838932426563901516300158476210314729116801 : Int) * (219412514435961319201 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (508518751509927284462775755682842917430041748507047282384652124310435375641420757091476875529572996001 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G004082E0AtanP4 * (q11EdgeS005G004082E0AtanDown ^ 2)) = N3.frac (508518751509927284462775755682842917430041748507047282384652124310435375641420757091476875529572996001) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (508518751509927284462775755682842917430041748507047282384652124310435375641420757091476875529572996001 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (508518751509927284462775755682842917430041748507047282384652124310435375641420757091476875529572996001 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G004082E0AtanP4 * (q11EdgeS005G004082E0AtanDown ^ 2)) = q11EdgeS005G004082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082E0AtanDown ^ 2) 4 q11EdgeS005G004082E0AtanP4 q11EdgeS005G004082E0AtanP5 q11EdgeS005G004082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c6de9c58ff0dd1b8 : q11EdgeS005G004082E0AtanP6 = N3.frac (111575377906628947187884177554597660206151750009747508252521443084088051433862939660516044032313126888349675338821857515201) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS005G004082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082E0AtanP6_exact : (q11EdgeS005G004082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G004082E0AtanP6 := by
  have hBridge1 : q11EdgeS005G004082E0AtanP6 = N3.frac (111575377906628947187884177554597660206151750009747508252521443084088051433862939660516044032313126888349675338821857515201) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_c6de9c58ff0dd1b8
  have hBridge2 : q11EdgeS005G004082E0AtanP5 = N3.frac (508518751509927284462775755682842917430041748507047282384652124310435375641420757091476875529572996001) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_cfe41607e4b8b42b
  have hBridge3 : q11EdgeS005G004082E0AtanDown = N3.frac (14812579601) (274877906944) := by simp only [q11EdgeS005G004082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14812579601 : Int) * (14812579601 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (219412514435961319201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G004082E0AtanDown * q11EdgeS005G004082E0AtanDown) = N3.frac (219412514435961319201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082E0AtanDown ^ 2) = (q11EdgeS005G004082E0AtanDown * q11EdgeS005G004082E0AtanDown) := pow_two q11EdgeS005G004082E0AtanDown
  have hBridge10 : (q11EdgeS005G004082E0AtanDown ^ 2) = N3.frac (219412514435961319201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (508518751509927284462775755682842917430041748507047282384652124310435375641420757091476875529572996001 : Int) * (219412514435961319201 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (111575377906628947187884177554597660206151750009747508252521443084088051433862939660516044032313126888349675338821857515201 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G004082E0AtanP5 * (q11EdgeS005G004082E0AtanDown ^ 2)) = N3.frac (111575377906628947187884177554597660206151750009747508252521443084088051433862939660516044032313126888349675338821857515201) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (111575377906628947187884177554597660206151750009747508252521443084088051433862939660516044032313126888349675338821857515201 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (111575377906628947187884177554597660206151750009747508252521443084088051433862939660516044032313126888349675338821857515201 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G004082E0AtanP5 * (q11EdgeS005G004082E0AtanDown ^ 2)) = q11EdgeS005G004082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082E0AtanDown ^ 2) 5 q11EdgeS005G004082E0AtanP5 q11EdgeS005G004082E0AtanP6 q11EdgeS005G004082E0AtanP5_exact hBridge19
def q11EdgeS005G004082E0AtanSeries : QI := ⟨((124032488350616677379537257078728869474883604281397868393229855867719043500960958779637384026208672327332637307251500889532534473750018701930607079416359 : Rat) / (45045 * 2 ^ 494)), ((124032488352712077654378401873790022828288990568950175749700079007867164846391352742698961245950757855223297451311624710709335080912538252256226201476569 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS005G004082E0AtanShifted : QI := ⟨((153217077974314691244303346152693954118619831332688691351800131435029028112132613726904878355541511284173650049399951953397323778535327632654284565221891689079245267831 : Rat) / (4295825958251953125 * 2 ^ 494)), ((153217077974514524186993723308857103483139977065295559610851115999353481018308793483593698611718909904883008429432533457554772978606613587695111683280339001687736425609 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS005G004082E0AtanPositive : QI := ⟨((191914274248352740113188270948494629619202998281924243690956858677026336023217965971142503564194652742916793784442716977473142491095452824978835114248746636589271507831 : Rat) / (4295825958251953125 * 2 ^ 494)), ((191914274248552573056977235319102965468587081883406371139401949517415973503538292018818236867052804038300520823947915636637579223294580665397204842185893486788558298249 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS005G004082E0AtanValue : QI := ⟨((480189404395 : Rat) / 549755813888), ((120047351099 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_e587bcabd1e81fb4 : q11EdgeS005G004082E0AtanSeries.lo = N3.frac (124032488350616677379537257078728869474883604281397868393229855867719043500960958779637384026208672327332637307251500889532534473750018701930607079416359) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G004082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_027d013450a98911 : q11EdgeS005G004082E0AtanSeries.hi = N3.frac (124032488352712077654378401873790022828288990568950175749700079007867164846391352742698961245950757855223297451311624710709335080912538252256226201476569) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G004082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082E0AtanSeries_exact : atser q11EdgeS005G004082E0AtanRatio = q11EdgeS005G004082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G004082E0AtanRatio q11EdgeS005G004082E0AtanDown q11EdgeS005G004082E0AtanUp q11EdgeS005G004082E0AtanH0 q11EdgeS005G004082E0AtanP6 q11EdgeS005G004082E0AtanSeries
    q11EdgeS005G004082E0AtanDown_exact q11EdgeS005G004082E0AtanUp_exact q11EdgeS005G004082E0AtanH0_exact q11EdgeS005G004082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G004082E0AtanDown = N3.frac (14812579601) (274877906944) := by simp only [q11EdgeS005G004082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G004082E0AtanUp = N3.frac (59250318405) (1099511627776) := by simp only [q11EdgeS005G004082E0AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G004082E0AtanH0 = N3.frac (8524751670349002456562900760956667358491959328625855156273649700819182391753052213520315087608365372168153859974437093) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_8f03b393399eeb79
  have hBridge7 : q11EdgeS005G004082E0AtanP6 = N3.frac (111575377906628947187884177554597660206151750009747508252521443084088051433862939660516044032313126888349675338821857515201) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_c6de9c58ff0dd1b8
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 274877906944 ≤ (14812579601 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G004082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (14812579601 : Int) * (8524751670349002456562900760956667358491959328625855156273649700819182391753052213520315087608365372168153859974437093 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (126273562695802310338782512385134108159340550873724997448999730732173974085579651847478915665800200788732769008086757265229539893 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G004082E0AtanDown * q11EdgeS005G004082E0AtanH0) = N3.frac (126273562695802310338782512385134108159340550873724997448999730732173974085579651847478915665800200788732769008086757265229539893) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (14812579601 : Int) * (111575377906628947187884177554597660206151750009747508252521443084088051433862939660516044032313126888349675338821857515201 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (1652719166753598025791359482795895365331972866904837491901878284642445198357076980645253818966259208190893005478805410002594880014801 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G004082E0AtanDown * q11EdgeS005G004082E0AtanP6) = N3.frac (1652719166753598025791359482795895365331972866904837491901878284642445198357076980645253818966259208190893005478805410002594880014801) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1652719166753598025791359482795895365331972866904837491901878284642445198357076980645253818966259208190893005478805410002594880014801 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (1652719166753598025791359482795895365331972866904837491901878284642445198357076980645253818966259208190893005478805410002594880014801 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G004082E0AtanDown * q11EdgeS005G004082E0AtanP6) / (13 : Rat)) = N3.frac (1652719166753598025791359482795895365331972866904837491901878284642445198357076980645253818966259208190893005478805410002594880014801) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((126273562695802310338782512385134108159340550873724997448999730732173974085579651847478915665800200788732769008086757265229539893 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (1652719166753598025791359482795895365331972866904837491901878284642445198357076980645253818966259208190893005478805410002594880014801 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (124032488350616677379537257078728869474883604281397868393229855867719043500960958779637384026208672327332637307251500889532534473750018701930607079416359 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G004082E0AtanDown * q11EdgeS005G004082E0AtanH0) - ((q11EdgeS005G004082E0AtanDown * q11EdgeS005G004082E0AtanP6) / (13 : Rat))) = N3.frac (124032488350616677379537257078728869474883604281397868393229855867719043500960958779637384026208672327332637307251500889532534473750018701930607079416359) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((126273562695802310338782512385134108159340550873724997448999730732173974085579651847478915665800200788732769008086757265229539893 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (1652719166753598025791359482795895365331972866904837491901878284642445198357076980645253818966259208190893005478805410002594880014801 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (124032488350616688832881082681163188209004820056952750143801823518242862380977471351782608640752148198941602743427813652421062441871510019913125581987289 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G004082E0AtanDown * q11EdgeS005G004082E0AtanH0) + ((q11EdgeS005G004082E0AtanDown * q11EdgeS005G004082E0AtanP6) / (13 : Rat))) = N3.frac (124032488350616688832881082681163188209004820056952750143801823518242862380977471351782608640752148198941602743427813652421062441871510019913125581987289) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((59250318405 : Int) * 274877906944 - (14812579601 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge43 : (q11EdgeS005G004082E0AtanUp - q11EdgeS005G004082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((124032488350616688832881082681163188209004820056952750143801823518242862380977471351782608640752148198941602743427813652421062441871510019913125581987289 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (124032488352712077654378401873790022828288990568950175749700079007867164846391352742698961245950757855223297451311624710709335080912538252256226201476569 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G004082E0AtanDown * q11EdgeS005G004082E0AtanH0) + ((q11EdgeS005G004082E0AtanDown * q11EdgeS005G004082E0AtanP6) / (13 : Rat))) + (q11EdgeS005G004082E0AtanUp - q11EdgeS005G004082E0AtanDown)) = N3.frac (124032488352712077654378401873790022828288990568950175749700079007867164846391352742698961245950757855223297451311624710709335080912538252256226201476569) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G004082E0AtanSeries.lo = N3.frac (124032488350616677379537257078728869474883604281397868393229855867719043500960958779637384026208672327332637307251500889532534473750018701930607079416359) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e587bcabd1e81fb4
  have hBridge52 : q11EdgeS005G004082E0AtanSeries.hi = N3.frac (124032488352712077654378401873790022828288990568950175749700079007867164846391352742698961245950757855223297451311624710709335080912538252256226201476569) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_027d013450a98911
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (124032488350616677379537257078728869474883604281397868393229855867719043500960958779637384026208672327332637307251500889532534473750018701930607079416359 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (124032488350616677379537257078728869474883604281397868393229855867719043500960958779637384026208672327332637307251500889532534473750018701930607079416359 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G004082E0AtanDown * q11EdgeS005G004082E0AtanH0) - ((q11EdgeS005G004082E0AtanDown * q11EdgeS005G004082E0AtanP6) / (13 : Rat))) = q11EdgeS005G004082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (124032488352712077654378401873790022828288990568950175749700079007867164846391352742698961245950757855223297451311624710709335080912538252256226201476569 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (124032488352712077654378401873790022828288990568950175749700079007867164846391352742698961245950757855223297451311624710709335080912538252256226201476569 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G004082E0AtanDown * q11EdgeS005G004082E0AtanH0) + ((q11EdgeS005G004082E0AtanDown * q11EdgeS005G004082E0AtanP6) / (13 : Rat))) + (q11EdgeS005G004082E0AtanUp - q11EdgeS005G004082E0AtanDown)) = q11EdgeS005G004082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_2687c80274f13d88 : q11EdgeS005G004082E0AtanShifted.lo = N3.frac (153217077974314691244303346152693954118619831332688691351800131435029028112132613726904878355541511284173650049399951953397323778535327632654284565221891689079245267831) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G004082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6c3ba636613a9de7 : q11EdgeS005G004082E0AtanShifted.hi = N3.frac (153217077974514524186993723308857103483139977065295559610851115999353481018308793483593698611718909904883008429432533457554772978606613587695111683280339001687736425609) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G004082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082E0AtanShifted_exact : atanS q11EdgeS005G004082E0AtanReduced = q11EdgeS005G004082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G004082E0AtanReduced q11EdgeS005G004082E0AtanRatio q11EdgeS005G004082E0AtanIndex q11EdgeS005G004082E0AtanSeries q11EdgeS005G004082E0AtanShifted
    q11EdgeS005G004082E0AtanIndex_exact q11EdgeS005G004082E0AtanRatio_exact q11EdgeS005G004082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G004082E0AtanSeries.lo = N3.frac (124032488350616677379537257078728869474883604281397868393229855867719043500960958779637384026208672327332637307251500889532534473750018701930607079416359) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e587bcabd1e81fb4
  have hBridge9 : q11EdgeS005G004082E0AtanSeries.hi = N3.frac (124032488352712077654378401873790022828288990568950175749700079007867164846391352742698961245950757855223297451311624710709335080912538252256226201476569) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_027d013450a98911
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (124032488350616677379537257078728869474883604281397868393229855867719043500960958779637384026208672327332637307251500889532534473750018701930607079416359 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (153217077974314691244303346152693954118619831332688691351800131435029028112132613726904878355541511284173650049399951953397323778535327632654284565221891689079245267831 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G004082E0AtanSeries.lo) = N3.frac (153217077974314691244303346152693954118619831332688691351800131435029028112132613726904878355541511284173650049399951953397323778535327632654284565221891689079245267831) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (124032488352712077654378401873790022828288990568950175749700079007867164846391352742698961245950757855223297451311624710709335080912538252256226201476569 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (153217077974514524186993723308857103483139977065295559610851115999353481018308793483593698611718909904883008429432533457554772978606613587695111683280339001687736425609 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G004082E0AtanSeries.hi) = N3.frac (153217077974514524186993723308857103483139977065295559610851115999353481018308793483593698611718909904883008429432533457554772978606613587695111683280339001687736425609) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G004082E0AtanShifted.lo = N3.frac (153217077974314691244303346152693954118619831332688691351800131435029028112132613726904878355541511284173650049399951953397323778535327632654284565221891689079245267831) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2687c80274f13d88
  have hBridge21 : q11EdgeS005G004082E0AtanShifted.hi = N3.frac (153217077974514524186993723308857103483139977065295559610851115999353481018308793483593698611718909904883008429432533457554772978606613587695111683280339001687736425609) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6c3ba636613a9de7
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (153217077974314691244303346152693954118619831332688691351800131435029028112132613726904878355541511284173650049399951953397323778535327632654284565221891689079245267831 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (153217077974314691244303346152693954118619831332688691351800131435029028112132613726904878355541511284173650049399951953397323778535327632654284565221891689079245267831 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G004082E0AtanSeries.lo) = q11EdgeS005G004082E0AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (153217077974514524186993723308857103483139977065295559610851115999353481018308793483593698611718909904883008429432533457554772978606613587695111683280339001687736425609 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (153217077974514524186993723308857103483139977065295559610851115999353481018308793483593698611718909904883008429432533457554772978606613587695111683280339001687736425609 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G004082E0AtanSeries.hi) = q11EdgeS005G004082E0AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G004082E0AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_0d774fd6c8858a90 : q11EdgeS005G004082E0AtanPositive.lo = N3.frac (191914274248352740113188270948494629619202998281924243690956858677026336023217965971142503564194652742916793784442716977473142491095452824978835114248746636589271507831) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G004082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f37337b83d7b505d : q11EdgeS005G004082E0AtanPositive.hi = N3.frac (191914274248552573056977235319102965468587081883406371139401949517415973503538292018818236867052804038300520823947915636637579223294580665397204842185893486788558298249) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G004082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082E0AtanPositive_exact : atanP q11EdgeS005G004082E0AtanMagnitude = q11EdgeS005G004082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G004082E0AtanMagnitude q11EdgeS005G004082E0AtanReduced q11EdgeS005G004082E0AtanShifted q11EdgeS005G004082E0AtanPositive
    q11EdgeS005G004082E0AtanReduced_exact q11EdgeS005G004082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G004082E0AtanMagnitude = N3.frac (718768366486428045409) (602145398237500000000) := by simp only [q11EdgeS005G004082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (602145398237500000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 602145398237500000000 < (718768366486428045409 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G004082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G004082E0AtanShifted.lo = N3.frac (153217077974314691244303346152693954118619831332688691351800131435029028112132613726904878355541511284173650049399951953397323778535327632654284565221891689079245267831) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2687c80274f13d88
  have hBridge24 : q11EdgeS005G004082E0AtanShifted.hi = N3.frac (153217077974514524186993723308857103483139977065295559610851115999353481018308793483593698611718909904883008429432533457554772978606613587695111683280339001687736425609) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6c3ba636613a9de7
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (153217077974514524186993723308857103483139977065295559610851115999353481018308793483593698611718909904883008429432533457554772978606613587695111683280339001687736425609 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (191914274248352740113188270948494629619202998281924243690956858677026336023217965971142503564194652742916793784442716977473142491095452824978835114248746636589271507831 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G004082E0AtanShifted.hi) = N3.frac (191914274248352740113188270948494629619202998281924243690956858677026336023217965971142503564194652742916793784442716977473142491095452824978835114248746636589271507831) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (153217077974314691244303346152693954118619831332688691351800131435029028112132613726904878355541511284173650049399951953397323778535327632654284565221891689079245267831 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (191914274248552573056977235319102965468587081883406371139401949517415973503538292018818236867052804038300520823947915636637579223294580665397204842185893486788558298249 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G004082E0AtanShifted.lo) = N3.frac (191914274248552573056977235319102965468587081883406371139401949517415973503538292018818236867052804038300520823947915636637579223294580665397204842185893486788558298249) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G004082E0AtanPositive.lo = N3.frac (191914274248352740113188270948494629619202998281924243690956858677026336023217965971142503564194652742916793784442716977473142491095452824978835114248746636589271507831) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0d774fd6c8858a90
  have hBridge46 : q11EdgeS005G004082E0AtanPositive.hi = N3.frac (191914274248552573056977235319102965468587081883406371139401949517415973503538292018818236867052804038300520823947915636637579223294580665397204842185893486788558298249) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f37337b83d7b505d
  have hInt47 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (191914274248352740113188270948494629619202998281924243690956858677026336023217965971142503564194652742916793784442716977473142491095452824978835114248746636589271507831 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (191914274248352740113188270948494629619202998281924243690956858677026336023217965971142503564194652742916793784442716977473142491095452824978835114248746636589271507831 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G004082E0AtanShifted.hi) = q11EdgeS005G004082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (191914274248552573056977235319102965468587081883406371139401949517415973503538292018818236867052804038300520823947915636637579223294580665397204842185893486788558298249 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (191914274248552573056977235319102965468587081883406371139401949517415973503538292018818236867052804038300520823947915636637579223294580665397204842185893486788558298249 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G004082E0AtanShifted.lo) = q11EdgeS005G004082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G004082E0AtanValue_exact : atanI q11EdgeS005G004082E0AtanArgument = q11EdgeS005G004082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G004082E0AtanArgument q11EdgeS005G004082E0AtanMagnitude q11EdgeS005G004082E0AtanPositive q11EdgeS005G004082E0AtanValue
    q11EdgeS005G004082E0AtanMagnitude_exact q11EdgeS005G004082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G004082E0AtanArgument = N3.frac (718768366486428045409) (602145398237500000000) := by simp only [q11EdgeS005G004082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (602145398237500000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 602145398237500000000 ≤ (718768366486428045409 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G004082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G004082E0AtanPositive.lo = N3.frac (191914274248352740113188270948494629619202998281924243690956858677026336023217965971142503564194652742916793784442716977473142491095452824978835114248746636589271507831) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0d774fd6c8858a90
  have hBridge10 : q11EdgeS005G004082E0AtanPositive.hi = N3.frac (191914274248552573056977235319102965468587081883406371139401949517415973503538292018818236867052804038300520823947915636637579223294580665397204842185893486788558298249) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f37337b83d7b505d
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (960378808790 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) ≤ (191914274248352740113188270948494629619202998281924243690956858677026336023217965971142503564194652742916793784442716977473142491095452824978835114248746636589271507831 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 97504751874323127931734186841554217909286596553944237067163525995348869703355870403301758013613141795802234459147405151723259829869400588417764644075036313280741113856 rfl
  have hInt13 : (191914274248352740113188270948494629619202998281924243690956858677026336023217965971142503564194652742916793784442716977473142491095452824978835114248746636589271507831 : Int) * 1099511627776 < ((960378808790 : Int)+1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 122212691014714169041053386933497619969534658659092677761665732202033739632794664531571973880910289205595271966420971923785262145870506929741361883924963686719258886143 rfl
  have hBridge14 : (rdn q11EdgeS005G004082E0AtanPositive.lo) = N3.frac (960378808790) 1099511627776 := root129_rdn_cert (960378808790 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((960378808792 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (191914274248552573056977235319102965468587081883406371139401949517415973503538292018818236867052804038300520823947915636637579223294580665397204842185893486788558298249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 97505954293959955111785294177291707722147778352258672311332379867507118946203440708446750136534422542431163385721479546643981840050757486633233995844085240030480564223 rfl
  have hInt17 : (191914274248552573056977235319102965468587081883406371139401949517415973503538292018818236867052804038300520823947915636637579223294580665397204842185893486788558298249 : Int) * 1099511627776 ≤ (960378808792 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 122211488595077341861002279597760130156673476860778242517496878329875490389947094226426981757989008458966343039846897528864540135689150031525892532155914759969519435776 rfl
  have hBridge18 : (rup q11EdgeS005G004082E0AtanPositive.hi) = N3.frac (960378808792) 1099511627776 := root129_rup_cert (960378808792 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G004082E0AtanValue.lo = N3.frac (480189404395) (549755813888) := by simp only [q11EdgeS005G004082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G004082E0AtanValue.hi = N3.frac (120047351099) (137438953472) := by simp only [q11EdgeS005G004082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (960378808790 : Int) * 549755813888 = (480189404395 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G004082E0AtanPositive.lo) = q11EdgeS005G004082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (960378808792 : Int) * 137438953472 = (120047351099 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G004082E0AtanPositive.hi) = q11EdgeS005G004082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G004082E0 : EV := ⟨⟨((109271368355 : Rat) / 274877906944), ((218542736717 : Rat) / 549755813888)⟩, ⟨((1239065461349 : Rat) / 2199023255552), ((309766365341 : Rat) / 549755813888)⟩, ⟨((480189404395 : Rat) / 549755813888), ((120047351099 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS005G004082E0AtU_exact : edge q11EdgeS005G004082E0U q11EdgeS005G004082Y = q11EdgeS005G004082E0 := by
  refine q11Edge082_exact q11EdgeS005G004082E0U q11EdgeS005G004082Y q11EdgeS005G004082E0LogArgument q11EdgeS005G004082E0AtanArgument q11EdgeS005G004082E0LogValue q11EdgeS005G004082E0AtanValue q11EdgeS005G004082E0
    q11EdgeS005G004082E0LogArgument_exact q11EdgeS005G004082E0AtanArgument_exact q11EdgeS005G004082E0LogValue_exact q11EdgeS005G004082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G004082E0U = N3.frac (718768366486428045409) (533749224457869205000) := by simp only [q11EdgeS005G004082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 533749224457869205000 ≤ (718768366486428045409 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G004082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (106749844891573841 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 106749844891573841 ≤ (120429079647500000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G004082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G004082E0LogValue.lo = N3.frac (1239065461349) (1099511627776) := by simp only [q11EdgeS005G004082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G004082E0LogValue.hi = N3.frac (309766365341) (274877906944) := by simp only [q11EdgeS005G004082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (1239065461349 : Int) * (2199023255552 : Int) = (1239065461349 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082E0LogValue.lo) = N3.frac (1239065461349) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (309766365341 : Int) * (549755813888 : Int) = (309766365341 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082E0LogValue.hi) = N3.frac (309766365341) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G004082E0AtanValue.lo = N3.frac (480189404395) (549755813888) := by simp only [q11EdgeS005G004082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G004082E0AtanValue.hi = N3.frac (120047351099) (137438953472) := by simp only [q11EdgeS005G004082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((1239065461349 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-959957794203 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082E0LogValue.lo) - (1 : Rat)) = N3.frac (-959957794203) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1173726957215698721444106076160000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (718768366486428045409 : Int) * (-959957794203 : Int) * (1173726957215698721444106076160000 : Int) = (-689987295635204975807300360964027 : Int) * 533749224457869205000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G004082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082E0LogValue.lo) - (1 : Rat))) = N3.frac (-689987295635204975807300360964027) (1173726957215698721444106076160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (1833948370649529252256415744 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (120429079647500000 : Int) * (480189404395 : Int) * (1833948370649529252256415744 : Int) = (1807149000867845048461328125 : Int) * 106749844891573841 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G004082Y * q11EdgeS005G004082E0AtanValue.lo) = N3.frac (1807149000867845048461328125) (1833948370649529252256415744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1173726957215698721444106076160000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1833948370649529252256415744 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (1173726957215698721444106076160000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-689987295635204975807300360964027 : Int) * 1833948370649529252256415744 + (1807149000867845048461328125 : Int) * 1173726957215698721444106076160000) * (1173726957215698721444106076160000 : Int) = (466588064920215855207949639035973 : Int) * 1173726957215698721444106076160000 * 1833948370649529252256415744 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G004082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G004082Y * q11EdgeS005G004082E0AtanValue.lo)) = N3.frac (466588064920215855207949639035973) (1173726957215698721444106076160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((309766365341 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-239989448547 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082E0LogValue.hi) - (1 : Rat)) = N3.frac (-239989448547) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (293431739303924680361026519040000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (718768366486428045409 : Int) * (-239989448547 : Int) * (293431739303924680361026519040000 : Int) = (-172496823906105862577500985070723 : Int) * 533749224457869205000 * 549755813888 := by decide +kernel
  have hBridge67 : (q11EdgeS005G004082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082E0LogValue.hi) - (1 : Rat))) = N3.frac (-172496823906105862577500985070723) (293431739303924680361026519040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (458487092662382313064103936 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (120429079647500000 : Int) * (120047351099 : Int) * (458487092662382313064103936 : Int) = (451787250217902114300078125 : Int) * 106749844891573841 * 137438953472 := by decide +kernel
  have hBridge72 : (q11EdgeS005G004082Y * q11EdgeS005G004082E0AtanValue.hi) = N3.frac (451787250217902114300078125) (458487092662382313064103936) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (293431739303924680361026519040000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (458487092662382313064103936 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (293431739303924680361026519040000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-172496823906105862577500985070723 : Int) * 458487092662382313064103936 + (451787250217902114300078125 : Int) * 293431739303924680361026519040000) * (293431739303924680361026519040000 : Int) = (116647016233351490574549014929277 : Int) * 293431739303924680361026519040000 * 458487092662382313064103936 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G004082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G004082Y * q11EdgeS005G004082E0AtanValue.hi)) = N3.frac (116647016233351490574549014929277) (293431739303924680361026519040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1173726957215698721444106076160000 : Nat) := by decide +kernel
  have hInt79 : (437085473420 : Int) * 1173726957215698721444106076160000 ≤ (466588064920215855207949639035973 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (466588064920215855207949639035973 : Int) * 1099511627776 < ((437085473420 : Int)+1) * 1173726957215698721444106076160000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G004082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G004082Y * q11EdgeS005G004082E0AtanValue.lo))) = N3.frac (437085473420) 1099511627776 := root129_rdn_cert (437085473420 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (293431739303924680361026519040000 : Nat) := by decide +kernel
  have hInt83 : ((437085473434 : Int)-1) * 293431739303924680361026519040000 < (116647016233351490574549014929277 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (116647016233351490574549014929277 : Int) * 1099511627776 ≤ (437085473434 : Int) * 293431739303924680361026519040000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G004082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G004082Y * q11EdgeS005G004082E0AtanValue.hi))) = N3.frac (437085473434) 1099511627776 := root129_rup_cert (437085473434 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G004082E0.g.lo = N3.frac (109271368355) (274877906944) := by simp only [q11EdgeS005G004082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (437085473420 : Int) * 274877906944 = (109271368355 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G004082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G004082Y * q11EdgeS005G004082E0AtanValue.lo))) = q11EdgeS005G004082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G004082E0.g.hi = N3.frac (218542736717) (549755813888) := by simp only [q11EdgeS005G004082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (437085473434 : Int) * 549755813888 = (218542736717 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G004082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G004082Y * q11EdgeS005G004082E0AtanValue.hi))) = q11EdgeS005G004082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G004082E0.l.lo = N3.frac (1239065461349) (2199023255552) := by simp only [q11EdgeS005G004082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1239065461349 : Int) * 2199023255552 = (1239065461349 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082E0LogValue.lo) = q11EdgeS005G004082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G004082E0.l.hi = N3.frac (309766365341) (549755813888) := by simp only [q11EdgeS005G004082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (309766365341 : Int) * 549755813888 = (309766365341 : Int) * 549755813888 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082E0LogValue.hi) = q11EdgeS005G004082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G004082E0.a.lo = N3.frac (480189404395) (549755813888) := by simp only [q11EdgeS005G004082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (480189404395 : Int) * 549755813888 = (480189404395 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G004082E0AtanValue.lo = q11EdgeS005G004082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G004082E0.a.hi = N3.frac (120047351099) (137438953472) := by simp only [q11EdgeS005G004082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (120047351099 : Int) * 137438953472 = (120047351099 : Int) * 137438953472 := by decide +kernel
  have hBridge115 : q11EdgeS005G004082E0AtanValue.hi = q11EdgeS005G004082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G004082E0_exact : edge (q11EdgeS005G004082X) q11EdgeS005G004082Y = q11EdgeS005G004082E0 := by
  rw [q11EdgeS005G004082E0U_exact]
  exact q11EdgeS005G004082E0AtU_exact

end Li2Lean.P0.Q11Data
end
