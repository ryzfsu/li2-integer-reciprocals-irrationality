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

def q11EdgeS005G004082P08U : Rat := ((51581835914091539159 : Rat) / 533749224457869205000)
def q11EdgeS005G004082P08LogArgument : Rat := ((365239766414865731837560745492069630427281 : Rat) / 284888234609376841934138048887332025000000)
def q11EdgeS005G004082P08AtanArgument : Rat := ((51581835914091539159 : Rat) / 602145398237500000000)
theorem q11EdgeS005G004082P08U_exact : q11EdgeS005G004082X - pinnedEdge 8 = q11EdgeS005G004082P08U := by
  have hBridge1 : q11EdgeS005G004082X = N3.frac (718768366486428045409) (533749224457869205000) := by simp only [q11EdgeS005G004082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((718768366486428045409 : Int) * 32 - (40 : Int) * 533749224457869205000) * (533749224457869205000 : Int) = (51581835914091539159 : Int) * 533749224457869205000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G004082X - pinnedEdge 8) = N3.frac (51581835914091539159) (533749224457869205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G004082P08U = N3.frac (51581835914091539159) (533749224457869205000) := by simp only [q11EdgeS005G004082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (51581835914091539159 : Int) * 533749224457869205000 = (51581835914091539159 : Int) * 533749224457869205000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G004082X - pinnedEdge 8) = q11EdgeS005G004082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G004082P08LogArgument_exact : q11EdgeS005G004082P08U ^ 2 + q11EdgeS005G004082Y ^ 2 = q11EdgeS005G004082P08LogArgument := by
  have hBridge1 : q11EdgeS005G004082P08U = N3.frac (51581835914091539159) (533749224457869205000) := by simp only [q11EdgeS005G004082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (284888234609376841934138048887332025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (51581835914091539159 : Int) * (51581835914091539159 : Int) * (284888234609376841934138048887332025000000 : Int) = (2660685796268263731154495492069630427281 : Int) * 533749224457869205000 * 533749224457869205000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082P08U * q11EdgeS005G004082P08U) = N3.frac (2660685796268263731154495492069630427281) (284888234609376841934138048887332025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P08U ^ 2) = (q11EdgeS005G004082P08U * q11EdgeS005G004082P08U) := pow_two q11EdgeS005G004082P08U
  have hBridge8 : (q11EdgeS005G004082P08U ^ 2) = N3.frac (2660685796268263731154495492069630427281) (284888234609376841934138048887332025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((2660685796268263731154495492069630427281 : Int) * 11395529384375073677365521955493281 + (14503163224743898724256250000000000 : Int) * 284888234609376841934138048887332025000000) * (284888234609376841934138048887332025000000 : Int) = (365239766414865731837560745492069630427281 : Int) * 284888234609376841934138048887332025000000 * 11395529384375073677365521955493281 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G004082P08U ^ 2) + (q11EdgeS005G004082Y ^ 2)) = N3.frac (365239766414865731837560745492069630427281) (284888234609376841934138048887332025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G004082P08LogArgument = N3.frac (365239766414865731837560745492069630427281) (284888234609376841934138048887332025000000) := by simp only [q11EdgeS005G004082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (284888234609376841934138048887332025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (284888234609376841934138048887332025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (365239766414865731837560745492069630427281 : Int) * 284888234609376841934138048887332025000000 = (365239766414865731837560745492069630427281 : Int) * 284888234609376841934138048887332025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G004082P08U ^ 2) + (q11EdgeS005G004082Y ^ 2)) = q11EdgeS005G004082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G004082P08AtanArgument_exact : q11EdgeS005G004082P08U / q11EdgeS005G004082Y = q11EdgeS005G004082P08AtanArgument := by
  have hBridge1 : q11EdgeS005G004082P08U = N3.frac (51581835914091539159) (533749224457869205000) := by simp only [q11EdgeS005G004082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082Y = N3.frac (120429079647500000) (106749844891573841) := by simp only [q11EdgeS005G004082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (120429079647500000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (51581835914091539159 : Int) * 106749844891573841 * (602145398237500000000 : Int) = (51581835914091539159 : Int) * 533749224457869205000 * (120429079647500000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082P08U / q11EdgeS005G004082Y) = N3.frac (51581835914091539159) (602145398237500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G004082P08AtanArgument = N3.frac (51581835914091539159) (602145398237500000000) := by simp only [q11EdgeS005G004082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (51581835914091539159 : Int) * 602145398237500000000 = (51581835914091539159 : Int) * 602145398237500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G004082P08U / q11EdgeS005G004082Y) = q11EdgeS005G004082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G004082P08LogK : Int := 0
def q11EdgeS005G004082P08LogDown : Rat := ((1409624271251 : Rat) / 1099511627776)
def q11EdgeS005G004082P08LogUp : Rat := ((352406067813 : Rat) / 274877906944)
def q11EdgeS005G004082P08LogY : Rat := ((310112643475 : Rat) / 2509135899027)
theorem q11EdgeS005G004082P08LogK_exact : logRed q11EdgeS005G004082P08LogArgument = q11EdgeS005G004082P08LogK := by
  have hBridge1 : q11EdgeS005G004082P08LogArgument = N3.frac (365239766414865731837560745492069630427281) (284888234609376841934138048887332025000000) := by simp only [q11EdgeS005G004082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (284888234609376841934138048887332025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (13063554723479743902396060079672685179121 : Int) * 365239766414865731837560745492069630427281 + (-16748075547218521400814074165452365799650 : Int) * 284888234609376841934138048887332025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G004082P08LogArgument.num = (365239766414865731837560745492069630427281 : Int) ∧ q11EdgeS005G004082P08LogArgument.den = (284888234609376841934138048887332025000000 : Nat) := N3.canonical hInt2 (13063554723479743902396060079672685179121) (-16748075547218521400814074165452365799650) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 365239766414865731837560745492069630427281 := by decide +kernel
  have hInt6 : (365239766414865731837560745492069630427281 : Nat) < 2 ^ (138 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 365239766414865731837560745492069630427281 = 138 := N3.log2 hInt5 hInt6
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
  have hInt21 : (365239766414865731837560745492069630427281 : Int) * 1 * (569776469218753683868276097774664050000000 : Int) = (365239766414865731837560745492069630427281 : Int) * 284888234609376841934138048887332025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G004082P08LogArgument / pow2z (1 : Int)) = N3.frac (365239766414865731837560745492069630427281) (569776469218753683868276097774664050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (365239766414865731837560745492069630427281 : Int) * 3 ≤ (4 : Int) * 569776469218753683868276097774664050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G004082P08LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (569776469218753683868276097774664050000000 : Int) := by decide +kernel
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : (365239766414865731837560745492069630427281 : Int) * 3 < (2 : Int) * 569776469218753683868276097774664050000000 := by decide +kernel
  have hBridge46 : (q11EdgeS005G004082P08LogArgument / pow2z (1 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (138 : Int) - 137 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G004082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G004082P08LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 365239766414865731837560745492069630427281 : Int) - (Nat.log2 284888234609376841934138048887332025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS005G004082P08LogArgument 1 he hBridge42 hBridge46
theorem q11EdgeS005G004082P08LogDown_exact : rdn (q11EdgeS005G004082P08LogArgument / pow2z q11EdgeS005G004082P08LogK) = q11EdgeS005G004082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G004082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G004082P08LogK]
  have hBridge8 : pow2z q11EdgeS005G004082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082P08LogArgument = N3.frac (365239766414865731837560745492069630427281) (284888234609376841934138048887332025000000) := by simp only [q11EdgeS005G004082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (284888234609376841934138048887332025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (284888234609376841934138048887332025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (365239766414865731837560745492069630427281 : Int) * 1 * (284888234609376841934138048887332025000000 : Int) = (365239766414865731837560745492069630427281 : Int) * 284888234609376841934138048887332025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082P08LogArgument / pow2z q11EdgeS005G004082P08LogK) = N3.frac (365239766414865731837560745492069630427281) (284888234609376841934138048887332025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (284888234609376841934138048887332025000000 : Nat) := by decide +kernel
  have hInt17 : (1409624271251 : Int) * 284888234609376841934138048887332025000000 ≤ (365239766414865731837560745492069630427281 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (365239766414865731837560745492069630427281 : Int) * 1099511627776 < ((1409624271251 : Int)+1) * 284888234609376841934138048887332025000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G004082P08LogArgument / pow2z q11EdgeS005G004082P08LogK)) = N3.frac (1409624271251) 1099511627776 := root129_rdn_cert (1409624271251 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G004082P08LogDown = N3.frac (1409624271251) (1099511627776) := by simp only [q11EdgeS005G004082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1409624271251 : Int) * 1099511627776 = (1409624271251 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G004082P08LogArgument / pow2z q11EdgeS005G004082P08LogK)) = q11EdgeS005G004082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G004082P08LogUp_exact : rup (q11EdgeS005G004082P08LogArgument / pow2z q11EdgeS005G004082P08LogK) = q11EdgeS005G004082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G004082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G004082P08LogK]
  have hBridge8 : pow2z q11EdgeS005G004082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082P08LogArgument = N3.frac (365239766414865731837560745492069630427281) (284888234609376841934138048887332025000000) := by simp only [q11EdgeS005G004082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (284888234609376841934138048887332025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (284888234609376841934138048887332025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (365239766414865731837560745492069630427281 : Int) * 1 * (284888234609376841934138048887332025000000 : Int) = (365239766414865731837560745492069630427281 : Int) * 284888234609376841934138048887332025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082P08LogArgument / pow2z q11EdgeS005G004082P08LogK) = N3.frac (365239766414865731837560745492069630427281) (284888234609376841934138048887332025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (284888234609376841934138048887332025000000 : Nat) := by decide +kernel
  have hInt17 : ((1409624271252 : Int)-1) * 284888234609376841934138048887332025000000 < (365239766414865731837560745492069630427281 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (365239766414865731837560745492069630427281 : Int) * 1099511627776 ≤ (1409624271252 : Int) * 284888234609376841934138048887332025000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G004082P08LogArgument / pow2z q11EdgeS005G004082P08LogK)) = N3.frac (1409624271252) 1099511627776 := root129_rup_cert (1409624271252 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G004082P08LogUp = N3.frac (352406067813) (274877906944) := by simp only [q11EdgeS005G004082P08LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1409624271252 : Int) * 274877906944 = (352406067813 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G004082P08LogArgument / pow2z q11EdgeS005G004082P08LogK)) = q11EdgeS005G004082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G004082P08LogY_exact : logCoordinate q11EdgeS005G004082P08LogDown = q11EdgeS005G004082P08LogY := by
  have hBridge1 : q11EdgeS005G004082P08LogDown = N3.frac (1409624271251) (1099511627776) := by simp only [q11EdgeS005G004082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1409624271251 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (310112643475 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G004082P08LogDown - (1 : Rat)) = N3.frac (310112643475) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1409624271251 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2509135899027 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G004082P08LogDown + (1 : Rat)) = N3.frac (2509135899027) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2509135899027 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2509135899027 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (310112643475 : Int) * 1099511627776 * (2509135899027 : Int) = (310112643475 : Int) * 1099511627776 * (2509135899027 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G004082P08LogDown - (1 : Rat)) / (q11EdgeS005G004082P08LogDown + (1 : Rat))) = N3.frac (310112643475) (2509135899027) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G004082P08LogDown = ((q11EdgeS005G004082P08LogDown - (1 : Rat)) / (q11EdgeS005G004082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G004082P08LogDown = N3.frac (310112643475) (2509135899027) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G004082P08LogY = N3.frac (310112643475) (2509135899027) := by simp only [q11EdgeS005G004082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2509135899027 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2509135899027 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (310112643475 : Int) * 2509135899027 = (310112643475 : Int) * 2509135899027 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G004082P08LogDown = q11EdgeS005G004082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G004082P08LogH0 : Rat := ((28352731696686003376524587485580417677062730857254343680358375459830504901946779921551440840042467018726861846771208716547124 : Rat) / 28207773111777032931603757001768168904629103009678199720089299285072053272378730059124752162150690481740889446364416593973999)
def q11EdgeS005G004082P08LogH1 : Rat := ((1507318379225581341938613947936628447501278966229844128035861893841383910747423671212538212272458877 : Rat) / 4480437604139992155600237716221160036934417396182254225538524151904211862337738446188365400659572631)
def q11EdgeS005G004082P08LogH2 : Rat := ((719517479186198371406194399084653081229145372011702016439729122068133714464 : Rat) / 3558295978389460185510899068800304797273598905910634577006534182993909619195)
def q11EdgeS005G004082P08LogH3 : Rat := ((16342509370760863569666853321380134390105235463013 : Rat) / 113037800219542979932678380861940761877112949783591)
def q11EdgeS005G004082P08LogH4 : Rat := ((865665694104121223156724 : Rat) / 7694821395294038548334891)
def q11EdgeS005G004082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G004082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G004082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G004082P08LogP1 : Rat := ((96169851643052460075625 : Rat) / 6295762959786031539546729)
def q11EdgeS005G004082P08LogP2 : Rat := ((9248640365046719954829076373063284580719140625 : Rat) / 39636631245813772184185925756784422995870774599441)
def q11EdgeS005G004082P08LogP3 : Rat := ((889440371806489605192658714755701129508529012778719719409072509765625 : Rat) / 249542834848092013009855259370410985782823819375550996309549150495676778489)
def q11EdgeS005G004082P08LogP4 : Rat := ((85537348601971525345168527593341015882153664046744641954141969120260703675345288238525390625 : Rat) / 1571062536516620625989693744648978194769211294765206027136885092226152211469077117494621633997512481)
def q11EdgeS005G004082P08LogP5 : Rat := ((8226114124991662345531693079728061477279541211643887341138749847107336933422776497932583942763853511905670166015625 : Rat) / 9891037324908829729263655052568059226298516639757290810940403645414875822782152098654133875039852506584467727945964260224649)
def q11EdgeS005G004082P08LogP6 : Rat := ((791104174999266468950829270741198500553753716822429843696347445935286644574680192086343408436422811632741886502964829964697360992431640625 : Rat) / 62271626424022125557748365237303328790234186096355152998210158813843452755117822590140185722254089973032480437783351265825801245711937433233173123121)
theorem q11EdgeS005G004082P08LogH6_exact : hsum (q11EdgeS005G004082P08LogY ^ 2) 6 0 = q11EdgeS005G004082P08LogH6 := by
  have hBridge1 : q11EdgeS005G004082P08LogY = N3.frac (310112643475) (2509135899027) := by simp only [q11EdgeS005G004082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2509135899027 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2509135899027 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6295762959786031539546729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (310112643475 : Int) * (310112643475 : Int) * (6295762959786031539546729 : Int) = (96169851643052460075625 : Int) * 2509135899027 * 2509135899027 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082P08LogY * q11EdgeS005G004082P08LogY) = N3.frac (96169851643052460075625) (6295762959786031539546729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P08LogY ^ 2) = (q11EdgeS005G004082P08LogY * q11EdgeS005G004082P08LogY) := pow_two q11EdgeS005G004082P08LogY
  have hBridge8 : (q11EdgeS005G004082P08LogY ^ 2) = N3.frac (96169851643052460075625) (6295762959786031539546729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082P08LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G004082P08LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G004082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G004082P08LogH5_exact : hsum (q11EdgeS005G004082P08LogY ^ 2) 5 1 = q11EdgeS005G004082P08LogH5 := by
  have hBridge1 : q11EdgeS005G004082P08LogY = N3.frac (310112643475) (2509135899027) := by simp only [q11EdgeS005G004082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2509135899027 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2509135899027 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6295762959786031539546729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (310112643475 : Int) * (310112643475 : Int) * (6295762959786031539546729 : Int) = (96169851643052460075625 : Int) * 2509135899027 * 2509135899027 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082P08LogY * q11EdgeS005G004082P08LogY) = N3.frac (96169851643052460075625) (6295762959786031539546729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P08LogY ^ 2) = (q11EdgeS005G004082P08LogY * q11EdgeS005G004082P08LogY) := pow_two q11EdgeS005G004082P08LogY
  have hBridge8 : (q11EdgeS005G004082P08LogY ^ 2) = N3.frac (96169851643052460075625) (6295762959786031539546729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082P08LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G004082P08LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G004082P08LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G004082P08LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6295762959786031539546729 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (96169851643052460075625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6295762959786031539546729 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G004082P08LogY ^ 2) * q11EdgeS005G004082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G004082P08LogY ^ 2) * q11EdgeS005G004082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G004082P08LogY ^ 2) * q11EdgeS005G004082P08LogH6)) = q11EdgeS005G004082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G004082P08LogY ^ 2) 5 0 q11EdgeS005G004082P08LogH6 q11EdgeS005G004082P08LogH5 q11EdgeS005G004082P08LogH6_exact hBridge32
theorem q11EdgeS005G004082P08LogH4_exact : hsum (q11EdgeS005G004082P08LogY ^ 2) 4 2 = q11EdgeS005G004082P08LogH4 := by
  have hBridge1 : q11EdgeS005G004082P08LogY = N3.frac (310112643475) (2509135899027) := by simp only [q11EdgeS005G004082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2509135899027 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2509135899027 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6295762959786031539546729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (310112643475 : Int) * (310112643475 : Int) * (6295762959786031539546729 : Int) = (96169851643052460075625 : Int) * 2509135899027 * 2509135899027 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082P08LogY * q11EdgeS005G004082P08LogY) = N3.frac (96169851643052460075625) (6295762959786031539546729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P08LogY ^ 2) = (q11EdgeS005G004082P08LogY * q11EdgeS005G004082P08LogY) := pow_two q11EdgeS005G004082P08LogY
  have hBridge8 : (q11EdgeS005G004082P08LogY ^ 2) = N3.frac (96169851643052460075625) (6295762959786031539546729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082P08LogH4 = N3.frac (865665694104121223156724) (7694821395294038548334891) := by simp only [q11EdgeS005G004082P08LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G004082P08LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G004082P08LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6295762959786031539546729 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (69253392557646346935014019 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (96169851643052460075625 : Int) * (1 : Int) * (69253392557646346935014019 : Int) = (96169851643052460075625 : Int) * 6295762959786031539546729 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G004082P08LogY ^ 2) * q11EdgeS005G004082P08LogH5) = N3.frac (96169851643052460075625) (69253392557646346935014019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (69253392557646346935014019 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (7694821395294038548334891 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 69253392557646346935014019 + (96169851643052460075625 : Int) * 9) * (7694821395294038548334891 : Int) = (865665694104121223156724 : Int) * 9 * 69253392557646346935014019 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G004082P08LogY ^ 2) * q11EdgeS005G004082P08LogH5)) = N3.frac (865665694104121223156724) (7694821395294038548334891) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7694821395294038548334891 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (7694821395294038548334891 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (865665694104121223156724 : Int) * 7694821395294038548334891 = (865665694104121223156724 : Int) * 7694821395294038548334891 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G004082P08LogY ^ 2) * q11EdgeS005G004082P08LogH5)) = q11EdgeS005G004082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G004082P08LogY ^ 2) 4 1 q11EdgeS005G004082P08LogH5 q11EdgeS005G004082P08LogH4 q11EdgeS005G004082P08LogH5_exact hBridge32
theorem q11EdgeS005G004082P08LogH3_exact : hsum (q11EdgeS005G004082P08LogY ^ 2) 3 3 = q11EdgeS005G004082P08LogH3 := by
  have hBridge1 : q11EdgeS005G004082P08LogY = N3.frac (310112643475) (2509135899027) := by simp only [q11EdgeS005G004082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2509135899027 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2509135899027 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6295762959786031539546729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (310112643475 : Int) * (310112643475 : Int) * (6295762959786031539546729 : Int) = (96169851643052460075625 : Int) * 2509135899027 * 2509135899027 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082P08LogY * q11EdgeS005G004082P08LogY) = N3.frac (96169851643052460075625) (6295762959786031539546729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P08LogY ^ 2) = (q11EdgeS005G004082P08LogY * q11EdgeS005G004082P08LogY) := pow_two q11EdgeS005G004082P08LogY
  have hBridge8 : (q11EdgeS005G004082P08LogY ^ 2) = N3.frac (96169851643052460075625) (6295762959786031539546729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082P08LogH3 = N3.frac (16342509370760863569666853321380134390105235463013) (113037800219542979932678380861940761877112949783591) := by simp only [q11EdgeS005G004082P08LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G004082P08LogH4 = N3.frac (865665694104121223156724) (7694821395294038548334891) := by simp only [q11EdgeS005G004082P08LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6295762959786031539546729 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (7694821395294038548334891 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (16148257174220425704668340123134394553873278540513 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (96169851643052460075625 : Int) * (865665694104121223156724 : Int) * (16148257174220425704668340123134394553873278540513 : Int) = (27750313791491123571216171177962833747422417500 : Int) * 6295762959786031539546729 * 7694821395294038548334891 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G004082P08LogY ^ 2) * q11EdgeS005G004082P08LogH4) = N3.frac (27750313791491123571216171177962833747422417500) (16148257174220425704668340123134394553873278540513) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (16148257174220425704668340123134394553873278540513 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (113037800219542979932678380861940761877112949783591 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 16148257174220425704668340123134394553873278540513 + (27750313791491123571216171177962833747422417500 : Int) * 7) * (113037800219542979932678380861940761877112949783591 : Int) = (16342509370760863569666853321380134390105235463013 : Int) * 7 * 16148257174220425704668340123134394553873278540513 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G004082P08LogY ^ 2) * q11EdgeS005G004082P08LogH4)) = N3.frac (16342509370760863569666853321380134390105235463013) (113037800219542979932678380861940761877112949783591) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (113037800219542979932678380861940761877112949783591 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (113037800219542979932678380861940761877112949783591 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (16342509370760863569666853321380134390105235463013 : Int) * 113037800219542979932678380861940761877112949783591 = (16342509370760863569666853321380134390105235463013 : Int) * 113037800219542979932678380861940761877112949783591 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G004082P08LogY ^ 2) * q11EdgeS005G004082P08LogH4)) = q11EdgeS005G004082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G004082P08LogY ^ 2) 3 2 q11EdgeS005G004082P08LogH4 q11EdgeS005G004082P08LogH3 q11EdgeS005G004082P08LogH4_exact hBridge32
theorem q11EdgeS005G004082P08LogH2_exact : hsum (q11EdgeS005G004082P08LogY ^ 2) 2 4 = q11EdgeS005G004082P08LogH2 := by
  have hBridge1 : q11EdgeS005G004082P08LogY = N3.frac (310112643475) (2509135899027) := by simp only [q11EdgeS005G004082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2509135899027 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2509135899027 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6295762959786031539546729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (310112643475 : Int) * (310112643475 : Int) * (6295762959786031539546729 : Int) = (96169851643052460075625 : Int) * 2509135899027 * 2509135899027 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082P08LogY * q11EdgeS005G004082P08LogY) = N3.frac (96169851643052460075625) (6295762959786031539546729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P08LogY ^ 2) = (q11EdgeS005G004082P08LogY * q11EdgeS005G004082P08LogY) := pow_two q11EdgeS005G004082P08LogY
  have hBridge8 : (q11EdgeS005G004082P08LogY ^ 2) = N3.frac (96169851643052460075625) (6295762959786031539546729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082P08LogH2 = N3.frac (719517479186198371406194399084653081229145372011702016439729122068133714464) (3558295978389460185510899068800304797273598905910634577006534182993909619195) := by simp only [q11EdgeS005G004082P08LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G004082P08LogH3 = N3.frac (16342509370760863569666853321380134390105235463013) (113037800219542979932678380861940761877112949783591) := by simp only [q11EdgeS005G004082P08LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6295762959786031539546729 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (113037800219542979932678380861940761877112949783591 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (711659195677892037102179813760060959454719781182126915401306836598781923839 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (96169851643052460075625 : Int) * (16342509370760863569666853321380134390105235463013 : Int) * (711659195677892037102179813760060959454719781182126915401306836598781923839 : Int) = (1571656701661266860802917064918424354885118165915020207684457093870358125 : Int) * 6295762959786031539546729 * 113037800219542979932678380861940761877112949783591 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G004082P08LogY ^ 2) * q11EdgeS005G004082P08LogH3) = N3.frac (1571656701661266860802917064918424354885118165915020207684457093870358125) (711659195677892037102179813760060959454719781182126915401306836598781923839) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (711659195677892037102179813760060959454719781182126915401306836598781923839 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3558295978389460185510899068800304797273598905910634577006534182993909619195 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 711659195677892037102179813760060959454719781182126915401306836598781923839 + (1571656701661266860802917064918424354885118165915020207684457093870358125 : Int) * 5) * (3558295978389460185510899068800304797273598905910634577006534182993909619195 : Int) = (719517479186198371406194399084653081229145372011702016439729122068133714464 : Int) * 5 * 711659195677892037102179813760060959454719781182126915401306836598781923839 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G004082P08LogY ^ 2) * q11EdgeS005G004082P08LogH3)) = N3.frac (719517479186198371406194399084653081229145372011702016439729122068133714464) (3558295978389460185510899068800304797273598905910634577006534182993909619195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3558295978389460185510899068800304797273598905910634577006534182993909619195 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3558295978389460185510899068800304797273598905910634577006534182993909619195 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (719517479186198371406194399084653081229145372011702016439729122068133714464 : Int) * 3558295978389460185510899068800304797273598905910634577006534182993909619195 = (719517479186198371406194399084653081229145372011702016439729122068133714464 : Int) * 3558295978389460185510899068800304797273598905910634577006534182993909619195 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G004082P08LogY ^ 2) * q11EdgeS005G004082P08LogH3)) = q11EdgeS005G004082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G004082P08LogY ^ 2) 2 3 q11EdgeS005G004082P08LogH3 q11EdgeS005G004082P08LogH2 q11EdgeS005G004082P08LogH3_exact hBridge32
theorem q11EdgeS005G004082P08LogH1_exact : hsum (q11EdgeS005G004082P08LogY ^ 2) 1 5 = q11EdgeS005G004082P08LogH1 := by
  have hBridge1 : q11EdgeS005G004082P08LogY = N3.frac (310112643475) (2509135899027) := by simp only [q11EdgeS005G004082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2509135899027 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2509135899027 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6295762959786031539546729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (310112643475 : Int) * (310112643475 : Int) * (6295762959786031539546729 : Int) = (96169851643052460075625 : Int) * 2509135899027 * 2509135899027 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082P08LogY * q11EdgeS005G004082P08LogY) = N3.frac (96169851643052460075625) (6295762959786031539546729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P08LogY ^ 2) = (q11EdgeS005G004082P08LogY * q11EdgeS005G004082P08LogY) := pow_two q11EdgeS005G004082P08LogY
  have hBridge8 : (q11EdgeS005G004082P08LogY ^ 2) = N3.frac (96169851643052460075625) (6295762959786031539546729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082P08LogH1 = N3.frac (1507318379225581341938613947936628447501278966229844128035861893841383910747423671212538212272458877) (4480437604139992155600237716221160036934417396182254225538524151904211862337738446188365400659572631) := by simp only [q11EdgeS005G004082P08LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G004082P08LogH2 = N3.frac (719517479186198371406194399084653081229145372011702016439729122068133714464) (3558295978389460185510899068800304797273598905910634577006534182993909619195) := by simp only [q11EdgeS005G004082P08LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6295762959786031539546729 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3558295978389460185510899068800304797273598905910634577006534182993909619195 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4480437604139992155600237716221160036934417396182254225538524151904211862337738446188365400659572631 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (96169851643052460075625 : Int) * (719517479186198371406194399084653081229145372011702016439729122068133714464 : Int) * (4480437604139992155600237716221160036934417396182254225538524151904211862337738446188365400659572631 : Int) = (13839177845583956738534709196241768523139834169092719523020509873313289968177522483083078719268000 : Int) * 6295762959786031539546729 * 3558295978389460185510899068800304797273598905910634577006534182993909619195 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G004082P08LogY ^ 2) * q11EdgeS005G004082P08LogH2) = N3.frac (13839177845583956738534709196241768523139834169092719523020509873313289968177522483083078719268000) (4480437604139992155600237716221160036934417396182254225538524151904211862337738446188365400659572631) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4480437604139992155600237716221160036934417396182254225538524151904211862337738446188365400659572631 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (4480437604139992155600237716221160036934417396182254225538524151904211862337738446188365400659572631 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4480437604139992155600237716221160036934417396182254225538524151904211862337738446188365400659572631 + (13839177845583956738534709196241768523139834169092719523020509873313289968177522483083078719268000 : Int) * 3) * (4480437604139992155600237716221160036934417396182254225538524151904211862337738446188365400659572631 : Int) = (1507318379225581341938613947936628447501278966229844128035861893841383910747423671212538212272458877 : Int) * 3 * 4480437604139992155600237716221160036934417396182254225538524151904211862337738446188365400659572631 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G004082P08LogY ^ 2) * q11EdgeS005G004082P08LogH2)) = N3.frac (1507318379225581341938613947936628447501278966229844128035861893841383910747423671212538212272458877) (4480437604139992155600237716221160036934417396182254225538524151904211862337738446188365400659572631) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4480437604139992155600237716221160036934417396182254225538524151904211862337738446188365400659572631 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4480437604139992155600237716221160036934417396182254225538524151904211862337738446188365400659572631 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1507318379225581341938613947936628447501278966229844128035861893841383910747423671212538212272458877 : Int) * 4480437604139992155600237716221160036934417396182254225538524151904211862337738446188365400659572631 = (1507318379225581341938613947936628447501278966229844128035861893841383910747423671212538212272458877 : Int) * 4480437604139992155600237716221160036934417396182254225538524151904211862337738446188365400659572631 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G004082P08LogY ^ 2) * q11EdgeS005G004082P08LogH2)) = q11EdgeS005G004082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G004082P08LogY ^ 2) 1 4 q11EdgeS005G004082P08LogH2 q11EdgeS005G004082P08LogH1 q11EdgeS005G004082P08LogH2_exact hBridge32
theorem q11EdgeS005G004082P08LogH0_exact : hsum (q11EdgeS005G004082P08LogY ^ 2) 0 6 = q11EdgeS005G004082P08LogH0 := by
  have hBridge1 : q11EdgeS005G004082P08LogY = N3.frac (310112643475) (2509135899027) := by simp only [q11EdgeS005G004082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2509135899027 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2509135899027 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6295762959786031539546729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (310112643475 : Int) * (310112643475 : Int) * (6295762959786031539546729 : Int) = (96169851643052460075625 : Int) * 2509135899027 * 2509135899027 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082P08LogY * q11EdgeS005G004082P08LogY) = N3.frac (96169851643052460075625) (6295762959786031539546729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P08LogY ^ 2) = (q11EdgeS005G004082P08LogY * q11EdgeS005G004082P08LogY) := pow_two q11EdgeS005G004082P08LogY
  have hBridge8 : (q11EdgeS005G004082P08LogY ^ 2) = N3.frac (96169851643052460075625) (6295762959786031539546729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082P08LogH0 = N3.frac (28352731696686003376524587485580417677062730857254343680358375459830504901946779921551440840042467018726861846771208716547124) (28207773111777032931603757001768168904629103009678199720089299285072053272378730059124752162150690481740889446364416593973999) := by simp only [q11EdgeS005G004082P08LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G004082P08LogH1 = N3.frac (1507318379225581341938613947936628447501278966229844128035861893841383910747423671212538212272458877) (4480437604139992155600237716221160036934417396182254225538524151904211862337738446188365400659572631) := by simp only [q11EdgeS005G004082P08LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6295762959786031539546729 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4480437604139992155600237716221160036934417396182254225538524151904211862337738446188365400659572631 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (28207773111777032931603757001768168904629103009678199720089299285072053272378730059124752162150690481740889446364416593973999 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (96169851643052460075625 : Int) * (1507318379225581341938613947936628447501278966229844128035861893841383910747423671212538212272458877 : Int) * (28207773111777032931603757001768168904629103009678199720089299285072053272378730059124752162150690481740889446364416593973999 : Int) = (144958584908970444920830483812248772433627847576143960269076174758451629568049862426688677891776536985972400406792122573125 : Int) * 6295762959786031539546729 * 4480437604139992155600237716221160036934417396182254225538524151904211862337738446188365400659572631 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G004082P08LogY ^ 2) * q11EdgeS005G004082P08LogH1) = N3.frac (144958584908970444920830483812248772433627847576143960269076174758451629568049862426688677891776536985972400406792122573125) (28207773111777032931603757001768168904629103009678199720089299285072053272378730059124752162150690481740889446364416593973999) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (28207773111777032931603757001768168904629103009678199720089299285072053272378730059124752162150690481740889446364416593973999 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (28207773111777032931603757001768168904629103009678199720089299285072053272378730059124752162150690481740889446364416593973999 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 28207773111777032931603757001768168904629103009678199720089299285072053272378730059124752162150690481740889446364416593973999 + (144958584908970444920830483812248772433627847576143960269076174758451629568049862426688677891776536985972400406792122573125 : Int) * 1) * (28207773111777032931603757001768168904629103009678199720089299285072053272378730059124752162150690481740889446364416593973999 : Int) = (28352731696686003376524587485580417677062730857254343680358375459830504901946779921551440840042467018726861846771208716547124 : Int) * 1 * 28207773111777032931603757001768168904629103009678199720089299285072053272378730059124752162150690481740889446364416593973999 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G004082P08LogY ^ 2) * q11EdgeS005G004082P08LogH1)) = N3.frac (28352731696686003376524587485580417677062730857254343680358375459830504901946779921551440840042467018726861846771208716547124) (28207773111777032931603757001768168904629103009678199720089299285072053272378730059124752162150690481740889446364416593973999) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (28207773111777032931603757001768168904629103009678199720089299285072053272378730059124752162150690481740889446364416593973999 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (28207773111777032931603757001768168904629103009678199720089299285072053272378730059124752162150690481740889446364416593973999 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (28352731696686003376524587485580417677062730857254343680358375459830504901946779921551440840042467018726861846771208716547124 : Int) * 28207773111777032931603757001768168904629103009678199720089299285072053272378730059124752162150690481740889446364416593973999 = (28352731696686003376524587485580417677062730857254343680358375459830504901946779921551440840042467018726861846771208716547124 : Int) * 28207773111777032931603757001768168904629103009678199720089299285072053272378730059124752162150690481740889446364416593973999 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G004082P08LogY ^ 2) * q11EdgeS005G004082P08LogH1)) = q11EdgeS005G004082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G004082P08LogY ^ 2) 0 5 q11EdgeS005G004082P08LogH1 q11EdgeS005G004082P08LogH0 q11EdgeS005G004082P08LogH1_exact hBridge32
theorem q11EdgeS005G004082P08LogP0_exact : (q11EdgeS005G004082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G004082P08LogP0 := by
  have hBridge1 : q11EdgeS005G004082P08LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G004082P08LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G004082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G004082P08LogP1_exact : (q11EdgeS005G004082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G004082P08LogP1 := by
  have hBridge1 : q11EdgeS005G004082P08LogP1 = N3.frac (96169851643052460075625) (6295762959786031539546729) := by simp only [q11EdgeS005G004082P08LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082P08LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G004082P08LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082P08LogY = N3.frac (310112643475) (2509135899027) := by simp only [q11EdgeS005G004082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2509135899027 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2509135899027 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6295762959786031539546729 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (310112643475 : Int) * (310112643475 : Int) * (6295762959786031539546729 : Int) = (96169851643052460075625 : Int) * 2509135899027 * 2509135899027 := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082P08LogY * q11EdgeS005G004082P08LogY) = N3.frac (96169851643052460075625) (6295762959786031539546729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P08LogY ^ 2) = (q11EdgeS005G004082P08LogY * q11EdgeS005G004082P08LogY) := pow_two q11EdgeS005G004082P08LogY
  have hBridge10 : (q11EdgeS005G004082P08LogY ^ 2) = N3.frac (96169851643052460075625) (6295762959786031539546729) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6295762959786031539546729 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6295762959786031539546729 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (96169851643052460075625 : Int) * (6295762959786031539546729 : Int) = (96169851643052460075625 : Int) * 1 * 6295762959786031539546729 := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082P08LogP0 * (q11EdgeS005G004082P08LogY ^ 2)) = N3.frac (96169851643052460075625) (6295762959786031539546729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6295762959786031539546729 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6295762959786031539546729 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (96169851643052460075625 : Int) * 6295762959786031539546729 = (96169851643052460075625 : Int) * 6295762959786031539546729 := by decide +kernel
  have hBridge19 : (q11EdgeS005G004082P08LogP0 * (q11EdgeS005G004082P08LogY ^ 2)) = q11EdgeS005G004082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P08LogY ^ 2) 0 q11EdgeS005G004082P08LogP0 q11EdgeS005G004082P08LogP1 q11EdgeS005G004082P08LogP0_exact hBridge19
theorem q11EdgeS005G004082P08LogP2_exact : (q11EdgeS005G004082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G004082P08LogP2 := by
  have hBridge1 : q11EdgeS005G004082P08LogP2 = N3.frac (9248640365046719954829076373063284580719140625) (39636631245813772184185925756784422995870774599441) := by simp only [q11EdgeS005G004082P08LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082P08LogP1 = N3.frac (96169851643052460075625) (6295762959786031539546729) := by simp only [q11EdgeS005G004082P08LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082P08LogY = N3.frac (310112643475) (2509135899027) := by simp only [q11EdgeS005G004082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2509135899027 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2509135899027 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6295762959786031539546729 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (310112643475 : Int) * (310112643475 : Int) * (6295762959786031539546729 : Int) = (96169851643052460075625 : Int) * 2509135899027 * 2509135899027 := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082P08LogY * q11EdgeS005G004082P08LogY) = N3.frac (96169851643052460075625) (6295762959786031539546729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P08LogY ^ 2) = (q11EdgeS005G004082P08LogY * q11EdgeS005G004082P08LogY) := pow_two q11EdgeS005G004082P08LogY
  have hBridge10 : (q11EdgeS005G004082P08LogY ^ 2) = N3.frac (96169851643052460075625) (6295762959786031539546729) := hBridge9.trans hBridge8
  have hInt11 : (6295762959786031539546729 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6295762959786031539546729 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (39636631245813772184185925756784422995870774599441 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (96169851643052460075625 : Int) * (96169851643052460075625 : Int) * (39636631245813772184185925756784422995870774599441 : Int) = (9248640365046719954829076373063284580719140625 : Int) * 6295762959786031539546729 * 6295762959786031539546729 := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082P08LogP1 * (q11EdgeS005G004082P08LogY ^ 2)) = N3.frac (9248640365046719954829076373063284580719140625) (39636631245813772184185925756784422995870774599441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (39636631245813772184185925756784422995870774599441 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (39636631245813772184185925756784422995870774599441 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (9248640365046719954829076373063284580719140625 : Int) * 39636631245813772184185925756784422995870774599441 = (9248640365046719954829076373063284580719140625 : Int) * 39636631245813772184185925756784422995870774599441 := by decide +kernel
  have hBridge19 : (q11EdgeS005G004082P08LogP1 * (q11EdgeS005G004082P08LogY ^ 2)) = q11EdgeS005G004082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P08LogY ^ 2) 1 q11EdgeS005G004082P08LogP1 q11EdgeS005G004082P08LogP2 q11EdgeS005G004082P08LogP1_exact hBridge19
theorem q11EdgeS005G004082P08LogP3_exact : (q11EdgeS005G004082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G004082P08LogP3 := by
  have hBridge1 : q11EdgeS005G004082P08LogP3 = N3.frac (889440371806489605192658714755701129508529012778719719409072509765625) (249542834848092013009855259370410985782823819375550996309549150495676778489) := by simp only [q11EdgeS005G004082P08LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082P08LogP2 = N3.frac (9248640365046719954829076373063284580719140625) (39636631245813772184185925756784422995870774599441) := by simp only [q11EdgeS005G004082P08LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082P08LogY = N3.frac (310112643475) (2509135899027) := by simp only [q11EdgeS005G004082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2509135899027 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2509135899027 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6295762959786031539546729 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (310112643475 : Int) * (310112643475 : Int) * (6295762959786031539546729 : Int) = (96169851643052460075625 : Int) * 2509135899027 * 2509135899027 := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082P08LogY * q11EdgeS005G004082P08LogY) = N3.frac (96169851643052460075625) (6295762959786031539546729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P08LogY ^ 2) = (q11EdgeS005G004082P08LogY * q11EdgeS005G004082P08LogY) := pow_two q11EdgeS005G004082P08LogY
  have hBridge10 : (q11EdgeS005G004082P08LogY ^ 2) = N3.frac (96169851643052460075625) (6295762959786031539546729) := hBridge9.trans hBridge8
  have hInt11 : (39636631245813772184185925756784422995870774599441 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6295762959786031539546729 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (249542834848092013009855259370410985782823819375550996309549150495676778489 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9248640365046719954829076373063284580719140625 : Int) * (96169851643052460075625 : Int) * (249542834848092013009855259370410985782823819375550996309549150495676778489 : Int) = (889440371806489605192658714755701129508529012778719719409072509765625 : Int) * 39636631245813772184185925756784422995870774599441 * 6295762959786031539546729 := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082P08LogP2 * (q11EdgeS005G004082P08LogY ^ 2)) = N3.frac (889440371806489605192658714755701129508529012778719719409072509765625) (249542834848092013009855259370410985782823819375550996309549150495676778489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (249542834848092013009855259370410985782823819375550996309549150495676778489 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (249542834848092013009855259370410985782823819375550996309549150495676778489 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (889440371806489605192658714755701129508529012778719719409072509765625 : Int) * 249542834848092013009855259370410985782823819375550996309549150495676778489 = (889440371806489605192658714755701129508529012778719719409072509765625 : Int) * 249542834848092013009855259370410985782823819375550996309549150495676778489 := by decide +kernel
  have hBridge19 : (q11EdgeS005G004082P08LogP2 * (q11EdgeS005G004082P08LogY ^ 2)) = q11EdgeS005G004082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P08LogY ^ 2) 2 q11EdgeS005G004082P08LogP2 q11EdgeS005G004082P08LogP3 q11EdgeS005G004082P08LogP2_exact hBridge19
theorem q11EdgeS005G004082P08LogP4_exact : (q11EdgeS005G004082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G004082P08LogP4 := by
  have hBridge1 : q11EdgeS005G004082P08LogP4 = N3.frac (85537348601971525345168527593341015882153664046744641954141969120260703675345288238525390625) (1571062536516620625989693744648978194769211294765206027136885092226152211469077117494621633997512481) := by simp only [q11EdgeS005G004082P08LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082P08LogP3 = N3.frac (889440371806489605192658714755701129508529012778719719409072509765625) (249542834848092013009855259370410985782823819375550996309549150495676778489) := by simp only [q11EdgeS005G004082P08LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082P08LogY = N3.frac (310112643475) (2509135899027) := by simp only [q11EdgeS005G004082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2509135899027 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2509135899027 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6295762959786031539546729 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (310112643475 : Int) * (310112643475 : Int) * (6295762959786031539546729 : Int) = (96169851643052460075625 : Int) * 2509135899027 * 2509135899027 := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082P08LogY * q11EdgeS005G004082P08LogY) = N3.frac (96169851643052460075625) (6295762959786031539546729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P08LogY ^ 2) = (q11EdgeS005G004082P08LogY * q11EdgeS005G004082P08LogY) := pow_two q11EdgeS005G004082P08LogY
  have hBridge10 : (q11EdgeS005G004082P08LogY ^ 2) = N3.frac (96169851643052460075625) (6295762959786031539546729) := hBridge9.trans hBridge8
  have hInt11 : (249542834848092013009855259370410985782823819375550996309549150495676778489 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6295762959786031539546729 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1571062536516620625989693744648978194769211294765206027136885092226152211469077117494621633997512481 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (889440371806489605192658714755701129508529012778719719409072509765625 : Int) * (96169851643052460075625 : Int) * (1571062536516620625989693744648978194769211294765206027136885092226152211469077117494621633997512481 : Int) = (85537348601971525345168527593341015882153664046744641954141969120260703675345288238525390625 : Int) * 249542834848092013009855259370410985782823819375550996309549150495676778489 * 6295762959786031539546729 := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082P08LogP3 * (q11EdgeS005G004082P08LogY ^ 2)) = N3.frac (85537348601971525345168527593341015882153664046744641954141969120260703675345288238525390625) (1571062536516620625989693744648978194769211294765206027136885092226152211469077117494621633997512481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1571062536516620625989693744648978194769211294765206027136885092226152211469077117494621633997512481 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1571062536516620625989693744648978194769211294765206027136885092226152211469077117494621633997512481 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (85537348601971525345168527593341015882153664046744641954141969120260703675345288238525390625 : Int) * 1571062536516620625989693744648978194769211294765206027136885092226152211469077117494621633997512481 = (85537348601971525345168527593341015882153664046744641954141969120260703675345288238525390625 : Int) * 1571062536516620625989693744648978194769211294765206027136885092226152211469077117494621633997512481 := by decide +kernel
  have hBridge19 : (q11EdgeS005G004082P08LogP3 * (q11EdgeS005G004082P08LogY ^ 2)) = q11EdgeS005G004082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P08LogY ^ 2) 3 q11EdgeS005G004082P08LogP3 q11EdgeS005G004082P08LogP4 q11EdgeS005G004082P08LogP3_exact hBridge19
theorem q11EdgeS005G004082P08LogP5_exact : (q11EdgeS005G004082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G004082P08LogP5 := by
  have hBridge1 : q11EdgeS005G004082P08LogP5 = N3.frac (8226114124991662345531693079728061477279541211643887341138749847107336933422776497932583942763853511905670166015625) (9891037324908829729263655052568059226298516639757290810940403645414875822782152098654133875039852506584467727945964260224649) := by simp only [q11EdgeS005G004082P08LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082P08LogP4 = N3.frac (85537348601971525345168527593341015882153664046744641954141969120260703675345288238525390625) (1571062536516620625989693744648978194769211294765206027136885092226152211469077117494621633997512481) := by simp only [q11EdgeS005G004082P08LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082P08LogY = N3.frac (310112643475) (2509135899027) := by simp only [q11EdgeS005G004082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2509135899027 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2509135899027 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6295762959786031539546729 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (310112643475 : Int) * (310112643475 : Int) * (6295762959786031539546729 : Int) = (96169851643052460075625 : Int) * 2509135899027 * 2509135899027 := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082P08LogY * q11EdgeS005G004082P08LogY) = N3.frac (96169851643052460075625) (6295762959786031539546729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P08LogY ^ 2) = (q11EdgeS005G004082P08LogY * q11EdgeS005G004082P08LogY) := pow_two q11EdgeS005G004082P08LogY
  have hBridge10 : (q11EdgeS005G004082P08LogY ^ 2) = N3.frac (96169851643052460075625) (6295762959786031539546729) := hBridge9.trans hBridge8
  have hInt11 : (1571062536516620625989693744648978194769211294765206027136885092226152211469077117494621633997512481 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6295762959786031539546729 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (9891037324908829729263655052568059226298516639757290810940403645414875822782152098654133875039852506584467727945964260224649 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (85537348601971525345168527593341015882153664046744641954141969120260703675345288238525390625 : Int) * (96169851643052460075625 : Int) * (9891037324908829729263655052568059226298516639757290810940403645414875822782152098654133875039852506584467727945964260224649 : Int) = (8226114124991662345531693079728061477279541211643887341138749847107336933422776497932583942763853511905670166015625 : Int) * 1571062536516620625989693744648978194769211294765206027136885092226152211469077117494621633997512481 * 6295762959786031539546729 := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082P08LogP4 * (q11EdgeS005G004082P08LogY ^ 2)) = N3.frac (8226114124991662345531693079728061477279541211643887341138749847107336933422776497932583942763853511905670166015625) (9891037324908829729263655052568059226298516639757290810940403645414875822782152098654133875039852506584467727945964260224649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9891037324908829729263655052568059226298516639757290810940403645414875822782152098654133875039852506584467727945964260224649 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (9891037324908829729263655052568059226298516639757290810940403645414875822782152098654133875039852506584467727945964260224649 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8226114124991662345531693079728061477279541211643887341138749847107336933422776497932583942763853511905670166015625 : Int) * 9891037324908829729263655052568059226298516639757290810940403645414875822782152098654133875039852506584467727945964260224649 = (8226114124991662345531693079728061477279541211643887341138749847107336933422776497932583942763853511905670166015625 : Int) * 9891037324908829729263655052568059226298516639757290810940403645414875822782152098654133875039852506584467727945964260224649 := by decide +kernel
  have hBridge19 : (q11EdgeS005G004082P08LogP4 * (q11EdgeS005G004082P08LogY ^ 2)) = q11EdgeS005G004082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P08LogY ^ 2) 4 q11EdgeS005G004082P08LogP4 q11EdgeS005G004082P08LogP5 q11EdgeS005G004082P08LogP4_exact hBridge19
theorem q11EdgeS005G004082P08LogP6_exact : (q11EdgeS005G004082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G004082P08LogP6 := by
  have hBridge1 : q11EdgeS005G004082P08LogP6 = N3.frac (791104174999266468950829270741198500553753716822429843696347445935286644574680192086343408436422811632741886502964829964697360992431640625) (62271626424022125557748365237303328790234186096355152998210158813843452755117822590140185722254089973032480437783351265825801245711937433233173123121) := by simp only [q11EdgeS005G004082P08LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082P08LogP5 = N3.frac (8226114124991662345531693079728061477279541211643887341138749847107336933422776497932583942763853511905670166015625) (9891037324908829729263655052568059226298516639757290810940403645414875822782152098654133875039852506584467727945964260224649) := by simp only [q11EdgeS005G004082P08LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082P08LogY = N3.frac (310112643475) (2509135899027) := by simp only [q11EdgeS005G004082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2509135899027 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2509135899027 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6295762959786031539546729 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (310112643475 : Int) * (310112643475 : Int) * (6295762959786031539546729 : Int) = (96169851643052460075625 : Int) * 2509135899027 * 2509135899027 := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082P08LogY * q11EdgeS005G004082P08LogY) = N3.frac (96169851643052460075625) (6295762959786031539546729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P08LogY ^ 2) = (q11EdgeS005G004082P08LogY * q11EdgeS005G004082P08LogY) := pow_two q11EdgeS005G004082P08LogY
  have hBridge10 : (q11EdgeS005G004082P08LogY ^ 2) = N3.frac (96169851643052460075625) (6295762959786031539546729) := hBridge9.trans hBridge8
  have hInt11 : (9891037324908829729263655052568059226298516639757290810940403645414875822782152098654133875039852506584467727945964260224649 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6295762959786031539546729 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (62271626424022125557748365237303328790234186096355152998210158813843452755117822590140185722254089973032480437783351265825801245711937433233173123121 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8226114124991662345531693079728061477279541211643887341138749847107336933422776497932583942763853511905670166015625 : Int) * (96169851643052460075625 : Int) * (62271626424022125557748365237303328790234186096355152998210158813843452755117822590140185722254089973032480437783351265825801245711937433233173123121 : Int) = (791104174999266468950829270741198500553753716822429843696347445935286644574680192086343408436422811632741886502964829964697360992431640625 : Int) * 9891037324908829729263655052568059226298516639757290810940403645414875822782152098654133875039852506584467727945964260224649 * 6295762959786031539546729 := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082P08LogP5 * (q11EdgeS005G004082P08LogY ^ 2)) = N3.frac (791104174999266468950829270741198500553753716822429843696347445935286644574680192086343408436422811632741886502964829964697360992431640625) (62271626424022125557748365237303328790234186096355152998210158813843452755117822590140185722254089973032480437783351265825801245711937433233173123121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (62271626424022125557748365237303328790234186096355152998210158813843452755117822590140185722254089973032480437783351265825801245711937433233173123121 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (62271626424022125557748365237303328790234186096355152998210158813843452755117822590140185722254089973032480437783351265825801245711937433233173123121 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (791104174999266468950829270741198500553753716822429843696347445935286644574680192086343408436422811632741886502964829964697360992431640625 : Int) * 62271626424022125557748365237303328790234186096355152998210158813843452755117822590140185722254089973032480437783351265825801245711937433233173123121 = (791104174999266468950829270741198500553753716822429843696347445935286644574680192086343408436422811632741886502964829964697360992431640625 : Int) * 62271626424022125557748365237303328790234186096355152998210158813843452755117822590140185722254089973032480437783351265825801245711937433233173123121 := by decide +kernel
  have hBridge19 : (q11EdgeS005G004082P08LogP5 * (q11EdgeS005G004082P08LogY ^ 2)) = q11EdgeS005G004082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P08LogY ^ 2) 5 q11EdgeS005G004082P08LogP5 q11EdgeS005G004082P08LogP6 q11EdgeS005G004082P08LogP5_exact hBridge19
def q11EdgeS005G004082P08LogPositive : QI := ⟨((273181457387 : Rat) / 1099511627776), ((68295364349 : Rat) / 274877906944)⟩
theorem q11EdgeS005G004082P08LogPositive_exact : logPos q11EdgeS005G004082P08LogArgument q11EdgeS005G004082P08LogK = q11EdgeS005G004082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G004082P08LogArgument q11EdgeS005G004082P08LogK q11EdgeS005G004082P08LogDown q11EdgeS005G004082P08LogUp q11EdgeS005G004082P08LogY q11EdgeS005G004082P08LogH0 q11EdgeS005G004082P08LogP6 q11EdgeS005G004082P08LogPositive
    q11EdgeS005G004082P08LogDown_exact q11EdgeS005G004082P08LogUp_exact q11EdgeS005G004082P08LogY_exact q11EdgeS005G004082P08LogH0_exact q11EdgeS005G004082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G004082P08LogDown = N3.frac (1409624271251) (1099511627776) := by simp only [q11EdgeS005G004082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G004082P08LogUp = N3.frac (352406067813) (274877906944) := by simp only [q11EdgeS005G004082P08LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G004082P08LogY = N3.frac (310112643475) (2509135899027) := by simp only [q11EdgeS005G004082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G004082P08LogH0 = N3.frac (28352731696686003376524587485580417677062730857254343680358375459830504901946779921551440840042467018726861846771208716547124) (28207773111777032931603757001768168904629103009678199720089299285072053272378730059124752162150690481740889446364416593973999) := by simp only [q11EdgeS005G004082P08LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G004082P08LogP6 = N3.frac (791104174999266468950829270741198500553753716822429843696347445935286644574680192086343408436422811632741886502964829964697360992431640625) (62271626424022125557748365237303328790234186096355152998210158813843452755117822590140185722254089973032480437783351265825801245711937433233173123121) := by simp only [q11EdgeS005G004082P08LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1409624271251 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G004082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2509135899027 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2509135899027 ≤ (310112643475 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G004082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2509135899027 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (28207773111777032931603757001768168904629103009678199720089299285072053272378730059124752162150690481740889446364416593973999 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (70777136146368302886410178225562420513148130202177501136629123714371734748062842153734533881126534843751738369070196727183307211527398973 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (310112643475 : Int) * (28352731696686003376524587485580417677062730857254343680358375459830504901946779921551440840042467018726861846771208716547124 : Int) * (70777136146368302886410178225562420513148130202177501136629123714371734748062842153734533881126534843751738369070196727183307211527398973 : Int) = (8792540576196718404126815583487246770528542339545597399142096249204606550586661595236370442100644078437889456293339928609390598048615900 : Int) * 2509135899027 * 28207773111777032931603757001768168904629103009678199720089299285072053272378730059124752162150690481740889446364416593973999 := by decide +kernel
  have hBridge21 : (q11EdgeS005G004082P08LogY * q11EdgeS005G004082P08LogH0) = N3.frac (8792540576196718404126815583487246770528542339545597399142096249204606550586661595236370442100644078437889456293339928609390598048615900) (70777136146368302886410178225562420513148130202177501136629123714371734748062842153734533881126534843751738369070196727183307211527398973) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (70777136146368302886410178225562420513148130202177501136629123714371734748062842153734533881126534843751738369070196727183307211527398973 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (70777136146368302886410178225562420513148130202177501136629123714371734748062842153734533881126534843751738369070196727183307211527398973 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (8792540576196718404126815583487246770528542339545597399142096249204606550586661595236370442100644078437889456293339928609390598048615900 : Int) * (70777136146368302886410178225562420513148130202177501136629123714371734748062842153734533881126534843751738369070196727183307211527398973 : Int) = (17585081152393436808253631166974493541057084679091194798284192498409213101173323190472740884201288156875778912586679857218781196097231800 : Int) * 1 * 70777136146368302886410178225562420513148130202177501136629123714371734748062842153734533881126534843751738369070196727183307211527398973 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G004082P08LogY * q11EdgeS005G004082P08LogH0)) = N3.frac (17585081152393436808253631166974493541057084679091194798284192498409213101173323190472740884201288156875778912586679857218781196097231800) (70777136146368302886410178225562420513148130202177501136629123714371734748062842153734533881126534843751738369070196727183307211527398973) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2509135899027 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (62271626424022125557748365237303328790234186096355152998210158813843452755117822590140185722254089973032480437783351265825801245711937433233173123121 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (156247973351312245120680418215540642081184026828747710466048181357257539761950357860022084648168765365412598988729319617430760270232038660201492631602143695103267 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (310112643475 : Int) * (791104174999266468950829270741198500553753716822429843696347445935286644574680192086343408436422811632741886502964829964697360992431640625 : Int) * (156247973351312245120680418215540642081184026828747710466048181357257539761950357860022084648168765365412598988729319617430760270232038660201492631602143695103267 : Int) = (245331406973131530872270674942959539596430816457910296001405371661056385130916841420616729836860694588221567285792846845306189545719325542449951171875 : Int) * 2509135899027 * 62271626424022125557748365237303328790234186096355152998210158813843452755117822590140185722254089973032480437783351265825801245711937433233173123121 := by decide +kernel
  have hBridge31 : (q11EdgeS005G004082P08LogY * q11EdgeS005G004082P08LogP6) = N3.frac (245331406973131530872270674942959539596430816457910296001405371661056385130916841420616729836860694588221567285792846845306189545719325542449951171875) (156247973351312245120680418215540642081184026828747710466048181357257539761950357860022084648168765365412598988729319617430760270232038660201492631602143695103267) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2509135899027 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2509135899027 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (6295762959786031539546729 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (310112643475 : Int) * (310112643475 : Int) * (6295762959786031539546729 : Int) = (96169851643052460075625 : Int) * 2509135899027 * 2509135899027 := by decide +kernel
  have hBridge36 : (q11EdgeS005G004082P08LogY * q11EdgeS005G004082P08LogY) = N3.frac (96169851643052460075625) (6295762959786031539546729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G004082P08LogY ^ 2) = (q11EdgeS005G004082P08LogY * q11EdgeS005G004082P08LogY) := pow_two q11EdgeS005G004082P08LogY
  have hBridge38 : (q11EdgeS005G004082P08LogY ^ 2) = N3.frac (96169851643052460075625) (6295762959786031539546729) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (6295762959786031539546729 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (6295762959786031539546729 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 6295762959786031539546729 - (96169851643052460075625 : Int) * 1) * (6295762959786031539546729 : Int) = (6199593108142979079471104 : Int) * 1 * 6295762959786031539546729 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G004082P08LogY ^ 2)) = N3.frac (6199593108142979079471104) (6295762959786031539546729) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (156247973351312245120680418215540642081184026828747710466048181357257539761950357860022084648168765365412598988729319617430760270232038660201492631602143695103267 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (6295762959786031539546729 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (153861234124835078033863016878891637200957561954416639512591796324370719684366495610553445576130661514253351872419149703830637480817000499860958316767808053051392 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (6199593108142979079471104 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (245331406973131530872270674942959539596430816457910296001405371661056385130916841420616729836860694588221567285792846845306189545719325542449951171875 : Int) * 6295762959786031539546729 * (153861234124835078033863016878891637200957561954416639512591796324370719684366495610553445576130661514253351872419149703830637480817000499860958316767808053051392 : Int) = (245331406973131530872270674942959539596430816457910296001405371661056385130916841420616729836860694588221567285792846845306189545719325542449951171875 : Int) * 156247973351312245120680418215540642081184026828747710466048181357257539761950357860022084648168765365412598988729319617430760270232038660201492631602143695103267 * (6199593108142979079471104 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G004082P08LogY * q11EdgeS005G004082P08LogP6) / ((1 : Rat) - (q11EdgeS005G004082P08LogY ^ 2))) = N3.frac (245331406973131530872270674942959539596430816457910296001405371661056385130916841420616729836860694588221567285792846845306189545719325542449951171875) (153861234124835078033863016878891637200957561954416639512591796324370719684366495610553445576130661514253351872419149703830637480817000499860958316767808053051392) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (153861234124835078033863016878891637200957561954416639512591796324370719684366495610553445576130661514253351872419149703830637480817000499860958316767808053051392 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (76930617062417539016931508439445818600478780977208319756295898162185359842183247805276722788065330757126675936209574851915318740408500249930479158383904026525696 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (245331406973131530872270674942959539596430816457910296001405371661056385130916841420616729836860694588221567285792846845306189545719325542449951171875 : Int) * (76930617062417539016931508439445818600478780977208319756295898162185359842183247805276722788065330757126675936209574851915318740408500249930479158383904026525696 : Int) = (245331406973131530872270674942959539596430816457910296001405371661056385130916841420616729836860694588221567285792846845306189545719325542449951171875 : Int) * 1 * 153861234124835078033863016878891637200957561954416639512591796324370719684366495610553445576130661514253351872419149703830637480817000499860958316767808053051392 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G004082P08LogY * q11EdgeS005G004082P08LogP6) / ((1 : Rat) - (q11EdgeS005G004082P08LogY ^ 2)))) = N3.frac (245331406973131530872270674942959539596430816457910296001405371661056385130916841420616729836860694588221567285792846845306189545719325542449951171875) (76930617062417539016931508439445818600478780977208319756295898162185359842183247805276722788065330757126675936209574851915318740408500249930479158383904026525696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G004082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G004082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G004082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G004082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((352406067813 : Int) * 1099511627776 - (1409624271251 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G004082P08LogUp - q11EdgeS005G004082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1409624271251 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1409624271251 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1409624271251 : Int) = (1 : Int) * 1099511627776 * (1409624271251 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G004082P08LogUp - q11EdgeS005G004082P08LogDown) / q11EdgeS005G004082P08LogDown) = N3.frac (1) (1409624271251) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (70777136146368302886410178225562420513148130202177501136629123714371734748062842153734533881126534843751738369070196727183307211527398973 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (76930617062417539016931508439445818600478780977208319756295898162185359842183247805276722788065330757126675936209574851915318740408500249930479158383904026525696 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (846236787686592929186246592833904004605266590749291517319254879784038958264015725858043950668718638328393435298305323371068506144493502749235270742222944291782656 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((17585081152393436808253631166974493541057084679091194798284192498409213101173323190472740884201288156875778912586679857218781196097231800 : Int) * 76930617062417539016931508439445818600478780977208319756295898162185359842183247805276722788065330757126675936209574851915318740408500249930479158383904026525696 - (245331406973131530872270674942959539596430816457910296001405371661056385130916841420616729836860694588221567285792846845306189545719325542449951171875 : Int) * 70777136146368302886410178225562420513148130202177501136629123714371734748062842153734533881126534843751738369070196727183307211527398973) * (846236787686592929186246592833904004605266590749291517319254879784038958264015725858043950668718638328393435298305323371068506144493502749235270742222944291782656 : Int) = (210253528125862809946500431551996863843769415966317564355839088465917922113091132787807487525023604066747573660083976568088807337363118800527198542828191053358975 : Int) * 70777136146368302886410178225562420513148130202177501136629123714371734748062842153734533881126534843751738369070196727183307211527398973 * 76930617062417539016931508439445818600478780977208319756295898162185359842183247805276722788065330757126675936209574851915318740408500249930479158383904026525696 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G004082P08LogY * q11EdgeS005G004082P08LogH0)) - ((2 : Rat) * ((q11EdgeS005G004082P08LogY * q11EdgeS005G004082P08LogP6) / ((1 : Rat) - (q11EdgeS005G004082P08LogY ^ 2))))) = N3.frac (210253528125862809946500431551996863843769415966317564355839088465917922113091132787807487525023604066747573660083976568088807337363118800527198542828191053358975) (846236787686592929186246592833904004605266590749291517319254879784038958264015725858043950668718638328393435298305323371068506144493502749235270742222944291782656) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G004082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (846236787686592929186246592833904004605266590749291517319254879784038958264015725858043950668718638328393435298305323371068506144493502749235270742222944291782656 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (846236787686592929186246592833904004605266590749291517319254879784038958264015725858043950668718638328393435298305323371068506144493502749235270742222944291782656 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((210253528125862809946500431551996863843769415966317564355839088465917922113091132787807487525023604066747573660083976568088807337363118800527198542828191053358975 : Int) * 1 + (0 : Int) * 846236787686592929186246592833904004605266590749291517319254879784038958264015725858043950668718638328393435298305323371068506144493502749235270742222944291782656) * (846236787686592929186246592833904004605266590749291517319254879784038958264015725858043950668718638328393435298305323371068506144493502749235270742222944291782656 : Int) = (210253528125862809946500431551996863843769415966317564355839088465917922113091132787807487525023604066747573660083976568088807337363118800527198542828191053358975 : Int) * 846236787686592929186246592833904004605266590749291517319254879784038958264015725858043950668718638328393435298305323371068506144493502749235270742222944291782656 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G004082P08LogY * q11EdgeS005G004082P08LogH0)) - ((2 : Rat) * ((q11EdgeS005G004082P08LogY * q11EdgeS005G004082P08LogP6) / ((1 : Rat) - (q11EdgeS005G004082P08LogY ^ 2))))) + ((q11EdgeS005G004082P08LogK : Rat) * L2.lo)) = N3.frac (210253528125862809946500431551996863843769415966317564355839088465917922113091132787807487525023604066747573660083976568088807337363118800527198542828191053358975) (846236787686592929186246592833904004605266590749291517319254879784038958264015725858043950668718638328393435298305323371068506144493502749235270742222944291782656) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (70777136146368302886410178225562420513148130202177501136629123714371734748062842153734533881126534843751738369070196727183307211527398973 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (76930617062417539016931508439445818600478780977208319756295898162185359842183247805276722788065330757126675936209574851915318740408500249930479158383904026525696 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (120890969669513275598035227547700572086466655821327359617036411397719851180573675122577707238388376904056205042615046195866929449213357535605038677460420613111808 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((17585081152393436808253631166974493541057084679091194798284192498409213101173323190472740884201288156875778912586679857218781196097231800 : Int) * 76930617062417539016931508439445818600478780977208319756295898162185359842183247805276722788065330757126675936209574851915318740408500249930479158383904026525696 + (245331406973131530872270674942959539596430816457910296001405371661056385130916841420616729836860694588221567285792846845306189545719325542449951171875 : Int) * 70777136146368302886410178225562420513148130202177501136629123714371734748062842153734533881126534843751738369070196727183307211527398973) * (120890969669513275598035227547700572086466655821327359617036411397719851180573675122577707238388376904056205042615046195866929449213357535605038677460420613111808 : Int) = (30036218304465728699987046461598116956073503691062720331130444996849834327090624751526808290896738874736929848717835864053749995422836424361860529251727139877175 : Int) * 70777136146368302886410178225562420513148130202177501136629123714371734748062842153734533881126534843751738369070196727183307211527398973 * 76930617062417539016931508439445818600478780977208319756295898162185359842183247805276722788065330757126675936209574851915318740408500249930479158383904026525696 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G004082P08LogY * q11EdgeS005G004082P08LogH0)) + ((2 : Rat) * ((q11EdgeS005G004082P08LogY * q11EdgeS005G004082P08LogP6) / ((1 : Rat) - (q11EdgeS005G004082P08LogY ^ 2))))) = N3.frac (30036218304465728699987046461598116956073503691062720331130444996849834327090624751526808290896738874736929848717835864053749995422836424361860529251727139877175) (120890969669513275598035227547700572086466655821327359617036411397719851180573675122577707238388376904056205042615046195866929449213357535605038677460420613111808) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (120890969669513275598035227547700572086466655821327359617036411397719851180573675122577707238388376904056205042615046195866929449213357535605038677460420613111808 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1409624271251 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (846236787686592929186246592833904004605266590749291517319254879784038958264015725858043950668718638328393435298305323371068506144493502749235270742222944291782656 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((30036218304465728699987046461598116956073503691062720331130444996849834327090624751526808290896738874736929848717835864053749995422836424361860529251727139877175 : Int) * 1409624271251 + (1 : Int) * 120890969669513275598035227547700572086466655821327359617036411397719851180573675122577707238388376904056205042615046195866929449213357535605038677460420613111808) * (846236787686592929186246592833904004605266590749291517319254879784038958264015725858043950668718638328393435298305323371068506144493502749235270742222944291782656 : Int) = (210253528131860428806391513366452841911323115844104946624746768763911502519864524241449430000465237091328679112078667077884582334042161936044852959017152481482881 : Int) * 120890969669513275598035227547700572086466655821327359617036411397719851180573675122577707238388376904056205042615046195866929449213357535605038677460420613111808 * 1409624271251 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G004082P08LogY * q11EdgeS005G004082P08LogH0)) + ((2 : Rat) * ((q11EdgeS005G004082P08LogY * q11EdgeS005G004082P08LogP6) / ((1 : Rat) - (q11EdgeS005G004082P08LogY ^ 2))))) + ((q11EdgeS005G004082P08LogUp - q11EdgeS005G004082P08LogDown) / q11EdgeS005G004082P08LogDown)) = N3.frac (210253528131860428806391513366452841911323115844104946624746768763911502519864524241449430000465237091328679112078667077884582334042161936044852959017152481482881) (846236787686592929186246592833904004605266590749291517319254879784038958264015725858043950668718638328393435298305323371068506144493502749235270742222944291782656) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G004082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (846236787686592929186246592833904004605266590749291517319254879784038958264015725858043950668718638328393435298305323371068506144493502749235270742222944291782656 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (846236787686592929186246592833904004605266590749291517319254879784038958264015725858043950668718638328393435298305323371068506144493502749235270742222944291782656 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((210253528131860428806391513366452841911323115844104946624746768763911502519864524241449430000465237091328679112078667077884582334042161936044852959017152481482881 : Int) * 1 + (0 : Int) * 846236787686592929186246592833904004605266590749291517319254879784038958264015725858043950668718638328393435298305323371068506144493502749235270742222944291782656) * (846236787686592929186246592833904004605266590749291517319254879784038958264015725858043950668718638328393435298305323371068506144493502749235270742222944291782656 : Int) = (210253528131860428806391513366452841911323115844104946624746768763911502519864524241449430000465237091328679112078667077884582334042161936044852959017152481482881 : Int) * 846236787686592929186246592833904004605266590749291517319254879784038958264015725858043950668718638328393435298305323371068506144493502749235270742222944291782656 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G004082P08LogY * q11EdgeS005G004082P08LogH0)) + ((2 : Rat) * ((q11EdgeS005G004082P08LogY * q11EdgeS005G004082P08LogP6) / ((1 : Rat) - (q11EdgeS005G004082P08LogY ^ 2))))) + ((q11EdgeS005G004082P08LogUp - q11EdgeS005G004082P08LogDown) / q11EdgeS005G004082P08LogDown)) + ((q11EdgeS005G004082P08LogK : Rat) * L2.hi)) = N3.frac (210253528131860428806391513366452841911323115844104946624746768763911502519864524241449430000465237091328679112078667077884582334042161936044852959017152481482881) (846236787686592929186246592833904004605266590749291517319254879784038958264015725858043950668718638328393435298305323371068506144493502749235270742222944291782656) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (846236787686592929186246592833904004605266590749291517319254879784038958264015725858043950668718638328393435298305323371068506144493502749235270742222944291782656 : Nat) := by decide +kernel
  have hInt113 : (273181457387 : Int) * 846236787686592929186246592833904004605266590749291517319254879784038958264015725858043950668718638328393435298305323371068506144493502749235270742222944291782656 ≤ (210253528125862809946500431551996863843769415966317564355839088465917922113091132787807487525023604066747573660083976568088807337363118800527198542828191053358975 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (210253528125862809946500431551996863843769415966317564355839088465917922113091132787807487525023604066747573660083976568088807337363118800527198542828191053358975 : Int) * 1099511627776 < ((273181457387 : Int)+1) * 846236787686592929186246592833904004605266590749291517319254879784038958264015725858043950668718638328393435298305323371068506144493502749235270742222944291782656 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G004082P08LogY * q11EdgeS005G004082P08LogH0)) - ((2 : Rat) * ((q11EdgeS005G004082P08LogY * q11EdgeS005G004082P08LogP6) / ((1 : Rat) - (q11EdgeS005G004082P08LogY ^ 2))))) + ((q11EdgeS005G004082P08LogK : Rat) * L2.lo))) = N3.frac (273181457387) 1099511627776 := root129_rdn_cert (273181457387 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (846236787686592929186246592833904004605266590749291517319254879784038958264015725858043950668718638328393435298305323371068506144493502749235270742222944291782656 : Nat) := by decide +kernel
  have hInt117 : ((273181457396 : Int)-1) * 846236787686592929186246592833904004605266590749291517319254879784038958264015725858043950668718638328393435298305323371068506144493502749235270742222944291782656 < (210253528131860428806391513366452841911323115844104946624746768763911502519864524241449430000465237091328679112078667077884582334042161936044852959017152481482881 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (210253528131860428806391513366452841911323115844104946624746768763911502519864524241449430000465237091328679112078667077884582334042161936044852959017152481482881 : Int) * 1099511627776 ≤ (273181457396 : Int) * 846236787686592929186246592833904004605266590749291517319254879784038958264015725858043950668718638328393435298305323371068506144493502749235270742222944291782656 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G004082P08LogY * q11EdgeS005G004082P08LogH0)) + ((2 : Rat) * ((q11EdgeS005G004082P08LogY * q11EdgeS005G004082P08LogP6) / ((1 : Rat) - (q11EdgeS005G004082P08LogY ^ 2))))) + ((q11EdgeS005G004082P08LogUp - q11EdgeS005G004082P08LogDown) / q11EdgeS005G004082P08LogDown)) + ((q11EdgeS005G004082P08LogK : Rat) * L2.hi))) = N3.frac (273181457396) 1099511627776 := root129_rup_cert (273181457396 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G004082P08LogPositive.lo = N3.frac (273181457387) (1099511627776) := by simp only [q11EdgeS005G004082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G004082P08LogPositive.hi = N3.frac (68295364349) (274877906944) := by simp only [q11EdgeS005G004082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (273181457387 : Int) * 1099511627776 = (273181457387 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G004082P08LogY * q11EdgeS005G004082P08LogH0)) - ((2 : Rat) * ((q11EdgeS005G004082P08LogY * q11EdgeS005G004082P08LogP6) / ((1 : Rat) - (q11EdgeS005G004082P08LogY ^ 2))))) + ((q11EdgeS005G004082P08LogK : Rat) * L2.lo))) = q11EdgeS005G004082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (273181457396 : Int) * 274877906944 = (68295364349 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G004082P08LogY * q11EdgeS005G004082P08LogH0)) + ((2 : Rat) * ((q11EdgeS005G004082P08LogY * q11EdgeS005G004082P08LogP6) / ((1 : Rat) - (q11EdgeS005G004082P08LogY ^ 2))))) + ((q11EdgeS005G004082P08LogUp - q11EdgeS005G004082P08LogDown) / q11EdgeS005G004082P08LogDown)) + ((q11EdgeS005G004082P08LogK : Rat) * L2.hi))) = q11EdgeS005G004082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G004082P08LogValue : QI := ⟨((273181457387 : Rat) / 1099511627776), ((68295364349 : Rat) / 274877906944)⟩
theorem q11EdgeS005G004082P08LogValue_exact : logI q11EdgeS005G004082P08LogArgument = q11EdgeS005G004082P08LogValue := by
  refine q11LogI082_exact q11EdgeS005G004082P08LogArgument q11EdgeS005G004082P08LogK q11EdgeS005G004082P08LogPositive q11EdgeS005G004082P08LogValue q11EdgeS005G004082P08LogK_exact q11EdgeS005G004082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G004082P08LogArgument = N3.frac (365239766414865731837560745492069630427281) (284888234609376841934138048887332025000000) := by simp only [q11EdgeS005G004082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (284888234609376841934138048887332025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 284888234609376841934138048887332025000000 < (365239766414865731837560745492069630427281 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G004082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G004082P08LogPositive.lo = N3.frac (273181457387) (1099511627776) := by simp only [q11EdgeS005G004082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G004082P08LogPositive.hi = N3.frac (68295364349) (274877906944) := by simp only [q11EdgeS005G004082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G004082P08LogValue.lo = N3.frac (273181457387) (1099511627776) := by simp only [q11EdgeS005G004082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G004082P08LogValue.hi = N3.frac (68295364349) (274877906944) := by simp only [q11EdgeS005G004082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (273181457387 : Int) * 1099511627776 = (273181457387 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G004082P08LogPositive.lo = q11EdgeS005G004082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (68295364349 : Int) * 274877906944 = (68295364349 : Int) * 274877906944 := by decide +kernel
  have hBridge20 : q11EdgeS005G004082P08LogPositive.hi = q11EdgeS005G004082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G004082P08AtanMagnitude : Rat := ((51581835914091539159 : Rat) / 602145398237500000000)
def q11EdgeS005G004082P08AtanReduced : Rat := ((51581835914091539159 : Rat) / 602145398237500000000)
def q11EdgeS005G004082P08AtanRatio : Rat := ((51581835914091539159 : Rat) / 602145398237500000000)
def q11EdgeS005G004082P08AtanDown : Rat := ((94187929585 : Rat) / 1099511627776)
def q11EdgeS005G004082P08AtanUp : Rat := ((47093964793 : Rat) / 549755813888)
def q11EdgeS005G004082P08AtanIndex : Nat := 0
theorem q11EdgeS005G004082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G004082P08AtanArgument = q11EdgeS005G004082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS005G004082P08AtanArgument = N3.frac (51581835914091539159) (602145398237500000000) := by simp only [q11EdgeS005G004082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (602145398237500000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 602145398237500000000 ≤ (51581835914091539159 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G004082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G004082P08AtanMagnitude = N3.frac (51581835914091539159) (602145398237500000000) := by simp only [q11EdgeS005G004082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (51581835914091539159 : Int) * 602145398237500000000 = (51581835914091539159 : Int) * 602145398237500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G004082P08AtanArgument = q11EdgeS005G004082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G004082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS005G004082P08AtanMagnitude = q11EdgeS005G004082P08AtanReduced := by
  have hBridge1 : q11EdgeS005G004082P08AtanMagnitude = N3.frac (51581835914091539159) (602145398237500000000) := by simp only [q11EdgeS005G004082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (602145398237500000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (51581835914091539159 : Int) * 1 ≤ (1 : Int) * 602145398237500000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G004082P08AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G004082P08AtanReduced = N3.frac (51581835914091539159) (602145398237500000000) := by simp only [q11EdgeS005G004082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (51581835914091539159 : Int) * 602145398237500000000 = (51581835914091539159 : Int) * 602145398237500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G004082P08AtanMagnitude = q11EdgeS005G004082P08AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G004082P08AtanIndex_exact : atIdx q11EdgeS005G004082P08AtanReduced = q11EdgeS005G004082P08AtanIndex := by
  have hBridge1 : q11EdgeS005G004082P08AtanReduced = N3.frac (51581835914091539159) (602145398237500000000) := by simp only [q11EdgeS005G004082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (602145398237500000000 : Int) := by decide +kernel
  have hInt11 : 0 < (8 : Int) := by decide +kernel
  have hInt12 : (51581835914091539159 : Int) * 8 < (1 : Int) * 602145398237500000000 := by decide +kernel
  have hBridge13 : q11EdgeS005G004082P08AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS005G004082P08AtanIndex]
theorem q11EdgeS005G004082P08AtanRatio_exact : (q11EdgeS005G004082P08AtanReduced - (q11EdgeS005G004082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS005G004082P08AtanReduced * ((q11EdgeS005G004082P08AtanIndex : Rat) / 4)) = q11EdgeS005G004082P08AtanRatio := by
  have hBridge1 : q11EdgeS005G004082P08AtanReduced = N3.frac (51581835914091539159) (602145398237500000000) := by simp only [q11EdgeS005G004082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS005G004082P08AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS005G004082P08AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS005G004082P08AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G004082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((51581835914091539159 : Int) * 1 - (0 : Int) * 602145398237500000000) * (602145398237500000000 : Int) = (51581835914091539159 : Int) * 602145398237500000000 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeS005G004082P08AtanReduced - ((q11EdgeS005G004082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (51581835914091539159) (602145398237500000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (51581835914091539159 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 602145398237500000000 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeS005G004082P08AtanReduced * ((q11EdgeS005G004082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G004082P08AtanReduced * ((q11EdgeS005G004082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (51581835914091539159 : Int) * 1 * (602145398237500000000 : Int) = (51581835914091539159 : Int) * 602145398237500000000 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G004082P08AtanReduced - ((q11EdgeS005G004082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G004082P08AtanReduced * ((q11EdgeS005G004082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (51581835914091539159) (602145398237500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G004082P08AtanRatio = N3.frac (51581835914091539159) (602145398237500000000) := by simp only [q11EdgeS005G004082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (51581835914091539159 : Int) * 602145398237500000000 = (51581835914091539159 : Int) * 602145398237500000000 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G004082P08AtanReduced - ((q11EdgeS005G004082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G004082P08AtanReduced * ((q11EdgeS005G004082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G004082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G004082P08AtanDown_exact : rdn q11EdgeS005G004082P08AtanRatio = q11EdgeS005G004082P08AtanDown := by
  have hBridge1 : q11EdgeS005G004082P08AtanRatio = N3.frac (51581835914091539159) (602145398237500000000) := by simp only [q11EdgeS005G004082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (602145398237500000000 : Nat) := by decide +kernel
  have hInt3 : (94187929585 : Int) * 602145398237500000000 ≤ (51581835914091539159 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (51581835914091539159 : Int) * 1099511627776 < ((94187929585 : Int)+1) * 602145398237500000000 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G004082P08AtanRatio) = N3.frac (94187929585) 1099511627776 := root129_rdn_cert (94187929585 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G004082P08AtanDown = N3.frac (94187929585) (1099511627776) := by simp only [q11EdgeS005G004082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (94187929585 : Int) * 1099511627776 = (94187929585 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G004082P08AtanRatio) = q11EdgeS005G004082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G004082P08AtanUp_exact : rup q11EdgeS005G004082P08AtanRatio = q11EdgeS005G004082P08AtanUp := by
  have hBridge1 : q11EdgeS005G004082P08AtanRatio = N3.frac (51581835914091539159) (602145398237500000000) := by simp only [q11EdgeS005G004082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (602145398237500000000 : Nat) := by decide +kernel
  have hInt3 : ((94187929586 : Int)-1) * 602145398237500000000 < (51581835914091539159 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (51581835914091539159 : Int) * 1099511627776 ≤ (94187929586 : Int) * 602145398237500000000 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G004082P08AtanRatio) = N3.frac (94187929586) 1099511627776 := root129_rup_cert (94187929586 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G004082P08AtanUp = N3.frac (47093964793) (549755813888) := by simp only [q11EdgeS005G004082P08AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (94187929586 : Int) * 549755813888 = (47093964793 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G004082P08AtanRatio) = q11EdgeS005G004082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G004082P08AtanH0 : Rat := ((1785141090397234092414796356612244601916019831521565597149575175254678849462123543491307523684672259096446787344001313346593 : Rat) / (693 * 2 ^ 400))
def q11EdgeS005G004082P08AtanH1 : Rat := ((491251863347161639234353624856842183283717579996853031938205755339195058323286465871538867962004671 : Rat) / (693 * 2 ^ 320))
def q11EdgeS005G004082P08AtanH2 : Rat := ((1218043495894276961113841104212434611362501631457406562781212591427600465893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G004082P08AtanH3 : Rat := ((143867808857159314704054012493742770723456657500799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G004082P08AtanH4 : Rat := ((13218341721045340657317911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G004082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G004082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G004082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G004082P08AtanP1 : Rat := ((8871366079508918272225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G004082P08AtanP2 : Rat := ((78701136116661434835659303519354479206450625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G004082P08AtanP3 : Rat := ((698186589364164485943172768294219806374633656018410916149771390625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G004082P08AtanP4 : Rat := ((6193868826053270911522611369798773066816837586368037402302619854632304614820610562890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G004082P08AtanP5 : Rat := ((54948077804376712032822424445634498663115825604846929285583599078960964710525178344941386068095256576650390625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G004082P08AtanP6 : Rat := ((487464513567964441683820258688312626811244496222405684753311159425445903742131036953438044643410998601569663006431594449746337890625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G004082P08AtanH6_exact : hsum (-q11EdgeS005G004082P08AtanDown ^ 2) 6 0 = q11EdgeS005G004082P08AtanH6 := by
  have hBridge1 : q11EdgeS005G004082P08AtanDown = N3.frac (94187929585) (1099511627776) := by simp only [q11EdgeS005G004082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (94187929585 : Int) * (94187929585 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8871366079508918272225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G004082P08AtanDown * q11EdgeS005G004082P08AtanDown) = N3.frac (8871366079508918272225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P08AtanDown ^ 2) = (q11EdgeS005G004082P08AtanDown * q11EdgeS005G004082P08AtanDown) := pow_two q11EdgeS005G004082P08AtanDown
  have hBridge8 : (q11EdgeS005G004082P08AtanDown ^ 2) = N3.frac (8871366079508918272225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082P08AtanDown ^ 2)) = N3.frac (-8871366079508918272225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8871366079508918272225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082P08AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G004082P08AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G004082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G004082P08AtanH5_exact : hsum (-q11EdgeS005G004082P08AtanDown ^ 2) 5 1 = q11EdgeS005G004082P08AtanH5 := by
  have hBridge1 : q11EdgeS005G004082P08AtanDown = N3.frac (94187929585) (1099511627776) := by simp only [q11EdgeS005G004082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (94187929585 : Int) * (94187929585 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8871366079508918272225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G004082P08AtanDown * q11EdgeS005G004082P08AtanDown) = N3.frac (8871366079508918272225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P08AtanDown ^ 2) = (q11EdgeS005G004082P08AtanDown * q11EdgeS005G004082P08AtanDown) := pow_two q11EdgeS005G004082P08AtanDown
  have hBridge8 : (q11EdgeS005G004082P08AtanDown ^ 2) = N3.frac (8871366079508918272225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082P08AtanDown ^ 2)) = N3.frac (-8871366079508918272225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8871366079508918272225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082P08AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G004082P08AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G004082P08AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G004082P08AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-8871366079508918272225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G004082P08AtanDown ^ 2)) * q11EdgeS005G004082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G004082P08AtanDown ^ 2)) * q11EdgeS005G004082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G004082P08AtanDown ^ 2)) * q11EdgeS005G004082P08AtanH6)) = q11EdgeS005G004082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G004082P08AtanDown ^ 2) 5 0 q11EdgeS005G004082P08AtanH6 q11EdgeS005G004082P08AtanH5 q11EdgeS005G004082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e1b14e2352c1a234 : q11EdgeS005G004082P08AtanH4 = N3.frac (13218341721045340657317911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G004082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P08AtanH4_exact : hsum (-q11EdgeS005G004082P08AtanDown ^ 2) 4 2 = q11EdgeS005G004082P08AtanH4 := by
  have hBridge1 : q11EdgeS005G004082P08AtanDown = N3.frac (94187929585) (1099511627776) := by simp only [q11EdgeS005G004082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (94187929585 : Int) * (94187929585 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8871366079508918272225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G004082P08AtanDown * q11EdgeS005G004082P08AtanDown) = N3.frac (8871366079508918272225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P08AtanDown ^ 2) = (q11EdgeS005G004082P08AtanDown * q11EdgeS005G004082P08AtanDown) := pow_two q11EdgeS005G004082P08AtanDown
  have hBridge8 : (q11EdgeS005G004082P08AtanDown ^ 2) = N3.frac (8871366079508918272225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082P08AtanDown ^ 2)) = N3.frac (-8871366079508918272225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8871366079508918272225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082P08AtanH4 = N3.frac (13218341721045340657317911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e1b14e2352c1a234
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G004082P08AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G004082P08AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-8871366079508918272225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-8871366079508918272225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G004082P08AtanDown ^ 2)) * q11EdgeS005G004082P08AtanH5) = N3.frac (-8871366079508918272225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-8871366079508918272225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13218341721045340657317911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G004082P08AtanDown ^ 2)) * q11EdgeS005G004082P08AtanH5)) = N3.frac (13218341721045340657317911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13218341721045340657317911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13218341721045340657317911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G004082P08AtanDown ^ 2)) * q11EdgeS005G004082P08AtanH5)) = q11EdgeS005G004082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G004082P08AtanDown ^ 2) 4 1 q11EdgeS005G004082P08AtanH5 q11EdgeS005G004082P08AtanH4 q11EdgeS005G004082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7c5c91226838e4a3 : q11EdgeS005G004082P08AtanH3 = N3.frac (143867808857159314704054012493742770723456657500799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G004082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P08AtanH3_exact : hsum (-q11EdgeS005G004082P08AtanDown ^ 2) 3 3 = q11EdgeS005G004082P08AtanH3 := by
  have hBridge1 : q11EdgeS005G004082P08AtanDown = N3.frac (94187929585) (1099511627776) := by simp only [q11EdgeS005G004082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (94187929585 : Int) * (94187929585 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8871366079508918272225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G004082P08AtanDown * q11EdgeS005G004082P08AtanDown) = N3.frac (8871366079508918272225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P08AtanDown ^ 2) = (q11EdgeS005G004082P08AtanDown * q11EdgeS005G004082P08AtanDown) := pow_two q11EdgeS005G004082P08AtanDown
  have hBridge8 : (q11EdgeS005G004082P08AtanDown ^ 2) = N3.frac (8871366079508918272225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082P08AtanDown ^ 2)) = N3.frac (-8871366079508918272225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8871366079508918272225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082P08AtanH3 = N3.frac (143867808857159314704054012493742770723456657500799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7c5c91226838e4a3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G004082P08AtanH4 = N3.frac (13218341721045340657317911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e1b14e2352c1a234
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-8871366079508918272225 : Int) * (13218341721045340657317911 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-117264748371439171158683706452749746068666321975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G004082P08AtanDown ^ 2)) * q11EdgeS005G004082P08AtanH4) = N3.frac (-117264748371439171158683706452749746068666321975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-117264748371439171158683706452749746068666321975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143867808857159314704054012493742770723456657500799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G004082P08AtanDown ^ 2)) * q11EdgeS005G004082P08AtanH4)) = N3.frac (143867808857159314704054012493742770723456657500799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143867808857159314704054012493742770723456657500799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143867808857159314704054012493742770723456657500799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G004082P08AtanDown ^ 2)) * q11EdgeS005G004082P08AtanH4)) = q11EdgeS005G004082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G004082P08AtanDown ^ 2) 3 2 q11EdgeS005G004082P08AtanH4 q11EdgeS005G004082P08AtanH3 q11EdgeS005G004082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3ad19256ced07cc0 : q11EdgeS005G004082P08AtanH2 = N3.frac (1218043495894276961113841104212434611362501631457406562781212591427600465893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G004082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P08AtanH2_exact : hsum (-q11EdgeS005G004082P08AtanDown ^ 2) 2 4 = q11EdgeS005G004082P08AtanH2 := by
  have hBridge1 : q11EdgeS005G004082P08AtanDown = N3.frac (94187929585) (1099511627776) := by simp only [q11EdgeS005G004082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (94187929585 : Int) * (94187929585 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8871366079508918272225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G004082P08AtanDown * q11EdgeS005G004082P08AtanDown) = N3.frac (8871366079508918272225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P08AtanDown ^ 2) = (q11EdgeS005G004082P08AtanDown * q11EdgeS005G004082P08AtanDown) := pow_two q11EdgeS005G004082P08AtanDown
  have hBridge8 : (q11EdgeS005G004082P08AtanDown ^ 2) = N3.frac (8871366079508918272225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082P08AtanDown ^ 2)) = N3.frac (-8871366079508918272225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8871366079508918272225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082P08AtanH2 = N3.frac (1218043495894276961113841104212434611362501631457406562781212591427600465893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3ad19256ced07cc0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G004082P08AtanH3 = N3.frac (143867808857159314704054012493742770723456657500799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7c5c91226838e4a3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-8871366079508918272225 : Int) * (143867808857159314704054012493742770723456657500799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1276303999428675857476812760481584021188941815479475039412101213637007775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G004082P08AtanDown ^ 2)) * q11EdgeS005G004082P08AtanH3) = N3.frac (-1276303999428675857476812760481584021188941815479475039412101213637007775) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1276303999428675857476812760481584021188941815479475039412101213637007775 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1218043495894276961113841104212434611362501631457406562781212591427600465893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G004082P08AtanDown ^ 2)) * q11EdgeS005G004082P08AtanH3)) = N3.frac (1218043495894276961113841104212434611362501631457406562781212591427600465893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1218043495894276961113841104212434611362501631457406562781212591427600465893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1218043495894276961113841104212434611362501631457406562781212591427600465893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G004082P08AtanDown ^ 2)) * q11EdgeS005G004082P08AtanH3)) = q11EdgeS005G004082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G004082P08AtanDown ^ 2) 2 3 q11EdgeS005G004082P08AtanH3 q11EdgeS005G004082P08AtanH2 q11EdgeS005G004082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f6096eb1cb5e6185 : q11EdgeS005G004082P08AtanH1 = N3.frac (491251863347161639234353624856842183283717579996853031938205755339195058323286465871538867962004671) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G004082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P08AtanH1_exact : hsum (-q11EdgeS005G004082P08AtanDown ^ 2) 1 5 = q11EdgeS005G004082P08AtanH1 := by
  have hBridge1 : q11EdgeS005G004082P08AtanDown = N3.frac (94187929585) (1099511627776) := by simp only [q11EdgeS005G004082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (94187929585 : Int) * (94187929585 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8871366079508918272225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G004082P08AtanDown * q11EdgeS005G004082P08AtanDown) = N3.frac (8871366079508918272225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P08AtanDown ^ 2) = (q11EdgeS005G004082P08AtanDown * q11EdgeS005G004082P08AtanDown) := pow_two q11EdgeS005G004082P08AtanDown
  have hBridge8 : (q11EdgeS005G004082P08AtanDown ^ 2) = N3.frac (8871366079508918272225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082P08AtanDown ^ 2)) = N3.frac (-8871366079508918272225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8871366079508918272225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082P08AtanH1 = N3.frac (491251863347161639234353624856842183283717579996853031938205755339195058323286465871538867962004671) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f6096eb1cb5e6185
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G004082P08AtanH2 = N3.frac (1218043495894276961113841104212434611362501631457406562781212591427600465893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3ad19256ced07cc0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-8871366079508918272225 : Int) * (1218043495894276961113841104212434611362501631457406562781212591427600465893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-2161141950568589798896389268324355189507164667533757919560856067737698332041501183765374120344385 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G004082P08AtanDown ^ 2)) * q11EdgeS005G004082P08AtanH2) = N3.frac (-2161141950568589798896389268324355189507164667533757919560856067737698332041501183765374120344385) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-2161141950568589798896389268324355189507164667533757919560856067737698332041501183765374120344385 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (491251863347161639234353624856842183283717579996853031938205755339195058323286465871538867962004671 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G004082P08AtanDown ^ 2)) * q11EdgeS005G004082P08AtanH2)) = N3.frac (491251863347161639234353624856842183283717579996853031938205755339195058323286465871538867962004671) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (491251863347161639234353624856842183283717579996853031938205755339195058323286465871538867962004671 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (491251863347161639234353624856842183283717579996853031938205755339195058323286465871538867962004671 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G004082P08AtanDown ^ 2)) * q11EdgeS005G004082P08AtanH2)) = q11EdgeS005G004082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G004082P08AtanDown ^ 2) 1 4 q11EdgeS005G004082P08AtanH2 q11EdgeS005G004082P08AtanH1 q11EdgeS005G004082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_13df4b2710e10213 : q11EdgeS005G004082P08AtanH0 = N3.frac (1785141090397234092414796356612244601916019831521565597149575175254678849462123543491307523684672259096446787344001313346593) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G004082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P08AtanH0_exact : hsum (-q11EdgeS005G004082P08AtanDown ^ 2) 0 6 = q11EdgeS005G004082P08AtanH0 := by
  have hBridge1 : q11EdgeS005G004082P08AtanDown = N3.frac (94187929585) (1099511627776) := by simp only [q11EdgeS005G004082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (94187929585 : Int) * (94187929585 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8871366079508918272225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G004082P08AtanDown * q11EdgeS005G004082P08AtanDown) = N3.frac (8871366079508918272225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P08AtanDown ^ 2) = (q11EdgeS005G004082P08AtanDown * q11EdgeS005G004082P08AtanDown) := pow_two q11EdgeS005G004082P08AtanDown
  have hBridge8 : (q11EdgeS005G004082P08AtanDown ^ 2) = N3.frac (8871366079508918272225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082P08AtanDown ^ 2)) = N3.frac (-8871366079508918272225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8871366079508918272225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082P08AtanH0 = N3.frac (1785141090397234092414796356612244601916019831521565597149575175254678849462123543491307523684672259096446787344001313346593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_13df4b2710e10213
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G004082P08AtanH1 = N3.frac (491251863347161639234353624856842183283717579996853031938205755339195058323286465871538867962004671) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f6096eb1cb5e6185
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-8871366079508918272225 : Int) * (491251863347161639234353624856842183283717579996853031938205755339195058323286465871538867962004671 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-4358075116993560216755629585842626994466282909086297242071758827989952595547404387036706138463258088634110833112699562975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G004082P08AtanDown ^ 2)) * q11EdgeS005G004082P08AtanH1) = N3.frac (-4358075116993560216755629585842626994466282909086297242071758827989952595547404387036706138463258088634110833112699562975) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-4358075116993560216755629585842626994466282909086297242071758827989952595547404387036706138463258088634110833112699562975 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1785141090397234092414796356612244601916019831521565597149575175254678849462123543491307523684672259096446787344001313346593 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G004082P08AtanDown ^ 2)) * q11EdgeS005G004082P08AtanH1)) = N3.frac (1785141090397234092414796356612244601916019831521565597149575175254678849462123543491307523684672259096446787344001313346593) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1785141090397234092414796356612244601916019831521565597149575175254678849462123543491307523684672259096446787344001313346593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1785141090397234092414796356612244601916019831521565597149575175254678849462123543491307523684672259096446787344001313346593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G004082P08AtanDown ^ 2)) * q11EdgeS005G004082P08AtanH1)) = q11EdgeS005G004082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G004082P08AtanDown ^ 2) 0 5 q11EdgeS005G004082P08AtanH1 q11EdgeS005G004082P08AtanH0 q11EdgeS005G004082P08AtanH1_exact hBridge33
theorem q11EdgeS005G004082P08AtanP0_exact : (q11EdgeS005G004082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G004082P08AtanP0 := by
  have hBridge1 : q11EdgeS005G004082P08AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G004082P08AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G004082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b08f71159bbae04d : q11EdgeS005G004082P08AtanP1 = N3.frac (8871366079508918272225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G004082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P08AtanP1_exact : (q11EdgeS005G004082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G004082P08AtanP1 := by
  have hBridge1 : q11EdgeS005G004082P08AtanP1 = N3.frac (8871366079508918272225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b08f71159bbae04d
  have hBridge2 : q11EdgeS005G004082P08AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G004082P08AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082P08AtanDown = N3.frac (94187929585) (1099511627776) := by simp only [q11EdgeS005G004082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (94187929585 : Int) * (94187929585 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8871366079508918272225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G004082P08AtanDown * q11EdgeS005G004082P08AtanDown) = N3.frac (8871366079508918272225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P08AtanDown ^ 2) = (q11EdgeS005G004082P08AtanDown * q11EdgeS005G004082P08AtanDown) := pow_two q11EdgeS005G004082P08AtanDown
  have hBridge10 : (q11EdgeS005G004082P08AtanDown ^ 2) = N3.frac (8871366079508918272225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (8871366079508918272225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8871366079508918272225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G004082P08AtanP0 * (q11EdgeS005G004082P08AtanDown ^ 2)) = N3.frac (8871366079508918272225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8871366079508918272225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (8871366079508918272225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G004082P08AtanP0 * (q11EdgeS005G004082P08AtanDown ^ 2)) = q11EdgeS005G004082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P08AtanDown ^ 2) 0 q11EdgeS005G004082P08AtanP0 q11EdgeS005G004082P08AtanP1 q11EdgeS005G004082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_80e7307ed85fc141 : q11EdgeS005G004082P08AtanP2 = N3.frac (78701136116661434835659303519354479206450625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G004082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P08AtanP2_exact : (q11EdgeS005G004082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G004082P08AtanP2 := by
  have hBridge1 : q11EdgeS005G004082P08AtanP2 = N3.frac (78701136116661434835659303519354479206450625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_80e7307ed85fc141
  have hBridge2 : q11EdgeS005G004082P08AtanP1 = N3.frac (8871366079508918272225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b08f71159bbae04d
  have hBridge3 : q11EdgeS005G004082P08AtanDown = N3.frac (94187929585) (1099511627776) := by simp only [q11EdgeS005G004082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (94187929585 : Int) * (94187929585 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8871366079508918272225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G004082P08AtanDown * q11EdgeS005G004082P08AtanDown) = N3.frac (8871366079508918272225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P08AtanDown ^ 2) = (q11EdgeS005G004082P08AtanDown * q11EdgeS005G004082P08AtanDown) := pow_two q11EdgeS005G004082P08AtanDown
  have hBridge10 : (q11EdgeS005G004082P08AtanDown ^ 2) = N3.frac (8871366079508918272225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8871366079508918272225 : Int) * (8871366079508918272225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (78701136116661434835659303519354479206450625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G004082P08AtanP1 * (q11EdgeS005G004082P08AtanDown ^ 2)) = N3.frac (78701136116661434835659303519354479206450625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (78701136116661434835659303519354479206450625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (78701136116661434835659303519354479206450625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G004082P08AtanP1 * (q11EdgeS005G004082P08AtanDown ^ 2)) = q11EdgeS005G004082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P08AtanDown ^ 2) 1 q11EdgeS005G004082P08AtanP1 q11EdgeS005G004082P08AtanP2 q11EdgeS005G004082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_29dd65b035b49ac4 : q11EdgeS005G004082P08AtanP3 = N3.frac (698186589364164485943172768294219806374633656018410916149771390625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G004082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P08AtanP3_exact : (q11EdgeS005G004082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G004082P08AtanP3 := by
  have hBridge1 : q11EdgeS005G004082P08AtanP3 = N3.frac (698186589364164485943172768294219806374633656018410916149771390625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_29dd65b035b49ac4
  have hBridge2 : q11EdgeS005G004082P08AtanP2 = N3.frac (78701136116661434835659303519354479206450625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_80e7307ed85fc141
  have hBridge3 : q11EdgeS005G004082P08AtanDown = N3.frac (94187929585) (1099511627776) := by simp only [q11EdgeS005G004082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (94187929585 : Int) * (94187929585 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8871366079508918272225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G004082P08AtanDown * q11EdgeS005G004082P08AtanDown) = N3.frac (8871366079508918272225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P08AtanDown ^ 2) = (q11EdgeS005G004082P08AtanDown * q11EdgeS005G004082P08AtanDown) := pow_two q11EdgeS005G004082P08AtanDown
  have hBridge10 : (q11EdgeS005G004082P08AtanDown ^ 2) = N3.frac (8871366079508918272225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (78701136116661434835659303519354479206450625 : Int) * (8871366079508918272225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (698186589364164485943172768294219806374633656018410916149771390625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G004082P08AtanP2 * (q11EdgeS005G004082P08AtanDown ^ 2)) = N3.frac (698186589364164485943172768294219806374633656018410916149771390625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (698186589364164485943172768294219806374633656018410916149771390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (698186589364164485943172768294219806374633656018410916149771390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G004082P08AtanP2 * (q11EdgeS005G004082P08AtanDown ^ 2)) = q11EdgeS005G004082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P08AtanDown ^ 2) 2 q11EdgeS005G004082P08AtanP2 q11EdgeS005G004082P08AtanP3 q11EdgeS005G004082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ada4a619d21c7ce6 : q11EdgeS005G004082P08AtanP4 = N3.frac (6193868826053270911522611369798773066816837586368037402302619854632304614820610562890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G004082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P08AtanP4_exact : (q11EdgeS005G004082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G004082P08AtanP4 := by
  have hBridge1 : q11EdgeS005G004082P08AtanP4 = N3.frac (6193868826053270911522611369798773066816837586368037402302619854632304614820610562890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ada4a619d21c7ce6
  have hBridge2 : q11EdgeS005G004082P08AtanP3 = N3.frac (698186589364164485943172768294219806374633656018410916149771390625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_29dd65b035b49ac4
  have hBridge3 : q11EdgeS005G004082P08AtanDown = N3.frac (94187929585) (1099511627776) := by simp only [q11EdgeS005G004082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (94187929585 : Int) * (94187929585 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8871366079508918272225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G004082P08AtanDown * q11EdgeS005G004082P08AtanDown) = N3.frac (8871366079508918272225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P08AtanDown ^ 2) = (q11EdgeS005G004082P08AtanDown * q11EdgeS005G004082P08AtanDown) := pow_two q11EdgeS005G004082P08AtanDown
  have hBridge10 : (q11EdgeS005G004082P08AtanDown ^ 2) = N3.frac (8871366079508918272225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (698186589364164485943172768294219806374633656018410916149771390625 : Int) * (8871366079508918272225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (6193868826053270911522611369798773066816837586368037402302619854632304614820610562890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G004082P08AtanP3 * (q11EdgeS005G004082P08AtanDown ^ 2)) = N3.frac (6193868826053270911522611369798773066816837586368037402302619854632304614820610562890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6193868826053270911522611369798773066816837586368037402302619854632304614820610562890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (6193868826053270911522611369798773066816837586368037402302619854632304614820610562890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G004082P08AtanP3 * (q11EdgeS005G004082P08AtanDown ^ 2)) = q11EdgeS005G004082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P08AtanDown ^ 2) 3 q11EdgeS005G004082P08AtanP3 q11EdgeS005G004082P08AtanP4 q11EdgeS005G004082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_57356d64f60dd747 : q11EdgeS005G004082P08AtanP5 = N3.frac (54948077804376712032822424445634498663115825604846929285583599078960964710525178344941386068095256576650390625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G004082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P08AtanP5_exact : (q11EdgeS005G004082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G004082P08AtanP5 := by
  have hBridge1 : q11EdgeS005G004082P08AtanP5 = N3.frac (54948077804376712032822424445634498663115825604846929285583599078960964710525178344941386068095256576650390625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_57356d64f60dd747
  have hBridge2 : q11EdgeS005G004082P08AtanP4 = N3.frac (6193868826053270911522611369798773066816837586368037402302619854632304614820610562890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ada4a619d21c7ce6
  have hBridge3 : q11EdgeS005G004082P08AtanDown = N3.frac (94187929585) (1099511627776) := by simp only [q11EdgeS005G004082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (94187929585 : Int) * (94187929585 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8871366079508918272225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G004082P08AtanDown * q11EdgeS005G004082P08AtanDown) = N3.frac (8871366079508918272225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P08AtanDown ^ 2) = (q11EdgeS005G004082P08AtanDown * q11EdgeS005G004082P08AtanDown) := pow_two q11EdgeS005G004082P08AtanDown
  have hBridge10 : (q11EdgeS005G004082P08AtanDown ^ 2) = N3.frac (8871366079508918272225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6193868826053270911522611369798773066816837586368037402302619854632304614820610562890625 : Int) * (8871366079508918272225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (54948077804376712032822424445634498663115825604846929285583599078960964710525178344941386068095256576650390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G004082P08AtanP4 * (q11EdgeS005G004082P08AtanDown ^ 2)) = N3.frac (54948077804376712032822424445634498663115825604846929285583599078960964710525178344941386068095256576650390625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (54948077804376712032822424445634498663115825604846929285583599078960964710525178344941386068095256576650390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (54948077804376712032822424445634498663115825604846929285583599078960964710525178344941386068095256576650390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G004082P08AtanP4 * (q11EdgeS005G004082P08AtanDown ^ 2)) = q11EdgeS005G004082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P08AtanDown ^ 2) 4 q11EdgeS005G004082P08AtanP4 q11EdgeS005G004082P08AtanP5 q11EdgeS005G004082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_92f26d47083533c3 : q11EdgeS005G004082P08AtanP6 = N3.frac (487464513567964441683820258688312626811244496222405684753311159425445903742131036953438044643410998601569663006431594449746337890625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G004082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P08AtanP6_exact : (q11EdgeS005G004082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G004082P08AtanP6 := by
  have hBridge1 : q11EdgeS005G004082P08AtanP6 = N3.frac (487464513567964441683820258688312626811244496222405684753311159425445903742131036953438044643410998601569663006431594449746337890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_92f26d47083533c3
  have hBridge2 : q11EdgeS005G004082P08AtanP5 = N3.frac (54948077804376712032822424445634498663115825604846929285583599078960964710525178344941386068095256576650390625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_57356d64f60dd747
  have hBridge3 : q11EdgeS005G004082P08AtanDown = N3.frac (94187929585) (1099511627776) := by simp only [q11EdgeS005G004082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (94187929585 : Int) * (94187929585 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8871366079508918272225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G004082P08AtanDown * q11EdgeS005G004082P08AtanDown) = N3.frac (8871366079508918272225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P08AtanDown ^ 2) = (q11EdgeS005G004082P08AtanDown * q11EdgeS005G004082P08AtanDown) := pow_two q11EdgeS005G004082P08AtanDown
  have hBridge10 : (q11EdgeS005G004082P08AtanDown ^ 2) = N3.frac (8871366079508918272225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (54948077804376712032822424445634498663115825604846929285583599078960964710525178344941386068095256576650390625 : Int) * (8871366079508918272225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (487464513567964441683820258688312626811244496222405684753311159425445903742131036953438044643410998601569663006431594449746337890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G004082P08AtanP5 * (q11EdgeS005G004082P08AtanDown ^ 2)) = N3.frac (487464513567964441683820258688312626811244496222405684753311159425445903742131036953438044643410998601569663006431594449746337890625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (487464513567964441683820258688312626811244496222405684753311159425445903742131036953438044643410998601569663006431594449746337890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (487464513567964441683820258688312626811244496222405684753311159425445903742131036953438044643410998601569663006431594449746337890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G004082P08AtanP5 * (q11EdgeS005G004082P08AtanDown ^ 2)) = q11EdgeS005G004082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P08AtanDown ^ 2) 5 q11EdgeS005G004082P08AtanP5 q11EdgeS005G004082P08AtanP6 q11EdgeS005G004082P08AtanP5_exact hBridge19
def q11EdgeS005G004082P08AtanSeries : QI := ⟨((2642474485027865495191252424293890070128067637534028762000725000481861821984223253231000168839527904889589573690112426179868665280736745169193897865032223271515 : Rat) / (9009 * 2 ^ 520)), ((2642474485056052963677814066543162787480158028728498880205252956416708867164785495456492139580375231621373504540948018861510572180772166633152180400991845373349 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS005G004082P08AtanShifted : QI := ⟨((2642474485027865495191252424293890070128067637534028762000725000481861821984223253231000168839527904889589573690112426179868665280736745169193897865032223271515 : Rat) / (9009 * 2 ^ 520)), ((2642474485056052963677814066543162787480158028728498880205252956416708867164785495456492139580375231621373504540948018861510572180772166633152180400991845373349 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS005G004082P08AtanPositive : QI := ⟨((2642474485027865495191252424293890070128067637534028762000725000481861821984223253231000168839527904889589573690112426179868665280736745169193897865032223271515 : Rat) / (9009 * 2 ^ 520)), ((2642474485056052963677814066543162787480158028728498880205252956416708867164785495456492139580375231621373504540948018861510572180772166633152180400991845373349 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS005G004082P08AtanValue : QI := ⟨((46979274023 : Rat) / 549755813888), ((5872409253 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_c73f5878ef3bd55e : q11EdgeS005G004082P08AtanSeries.lo = N3.frac (2642474485027865495191252424293890070128067637534028762000725000481861821984223253231000168839527904889589573690112426179868665280736745169193897865032223271515) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G004082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b998de4b806656e6 : q11EdgeS005G004082P08AtanSeries.hi = N3.frac (2642474485056052963677814066543162787480158028728498880205252956416708867164785495456492139580375231621373504540948018861510572180772166633152180400991845373349) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G004082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P08AtanSeries_exact : atser q11EdgeS005G004082P08AtanRatio = q11EdgeS005G004082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G004082P08AtanRatio q11EdgeS005G004082P08AtanDown q11EdgeS005G004082P08AtanUp q11EdgeS005G004082P08AtanH0 q11EdgeS005G004082P08AtanP6 q11EdgeS005G004082P08AtanSeries
    q11EdgeS005G004082P08AtanDown_exact q11EdgeS005G004082P08AtanUp_exact q11EdgeS005G004082P08AtanH0_exact q11EdgeS005G004082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G004082P08AtanDown = N3.frac (94187929585) (1099511627776) := by simp only [q11EdgeS005G004082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G004082P08AtanUp = N3.frac (47093964793) (549755813888) := by simp only [q11EdgeS005G004082P08AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G004082P08AtanH0 = N3.frac (1785141090397234092414796356612244601916019831521565597149575175254678849462123543491307523684672259096446787344001313346593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_13df4b2710e10213
  have hBridge7 : q11EdgeS005G004082P08AtanP6 = N3.frac (487464513567964441683820258688312626811244496222405684753311159425445903742131036953438044643410998601569663006431594449746337890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_92f26d47083533c3
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (94187929585 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G004082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (94187929585 : Int) * (1785141090397234092414796356612244601916019831521565597149575175254678849462123543491307523684672259096446787344001313346593 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (168138743321624804375126221848708643714062431974816783873282663319551725914927307438929958100392630483579005730056264873636422183653905 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G004082P08AtanDown * q11EdgeS005G004082P08AtanH0) = N3.frac (168138743321624804375126221848708643714062431974816783873282663319551725914927307438929958100392630483579005730056264873636422183653905) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (94187929585 : Int) * (487464513567964441683820258688312626811244496222405684753311159425445903742131036953438044643410998601569663006431594449746337890625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (45913273279125711945099501359131274156563879696414745134848579579558607838890526106413455472533681570499176889721958420151984894353804931640625 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G004082P08AtanDown * q11EdgeS005G004082P08AtanP6) = N3.frac (45913273279125711945099501359131274156563879696414745134848579579558607838890526106413455472533681570499176889721958420151984894353804931640625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (45913273279125711945099501359131274156563879696414745134848579579558607838890526106413455472533681570499176889721958420151984894353804931640625 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (45913273279125711945099501359131274156563879696414745134848579579558607838890526106413455472533681570499176889721958420151984894353804931640625 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G004082P08AtanDown * q11EdgeS005G004082P08AtanP6) / (13 : Rat)) = N3.frac (45913273279125711945099501359131274156563879696414745134848579579558607838890526106413455472533681570499176889721958420151984894353804931640625) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((168138743321624804375126221848708643714062431974816783873282663319551725914927307438929958100392630483579005730056264873636422183653905 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (45913273279125711945099501359131274156563879696414745134848579579558607838890526106413455472533681570499176889721958420151984894353804931640625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2642474485027865495191252424293890070128067637534028762000725000481861821984223253231000168839527904889589573690112426179868665280736745169193897865032223271515 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G004082P08AtanDown * q11EdgeS005G004082P08AtanH0) - ((q11EdgeS005G004082P08AtanDown * q11EdgeS005G004082P08AtanP6) / (13 : Rat))) = N3.frac (2642474485027865495191252424293890070128067637534028762000725000481861821984223253231000168839527904889589573690112426179868665280736745169193897865032223271515) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((168138743321624804375126221848708643714062431974816783873282663319551725914927307438929958100392630483579005730056264873636422183653905 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (45913273279125711945099501359131274156563879696414745134848579579558607838890526106413455472533681570499176889721958420151984894353804931640625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2642474485027929130988017292530645978036951393480009759537984231318618722115520521461464871108711393938874505372769138039037819915107075820257472238667477177765 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G004082P08AtanDown * q11EdgeS005G004082P08AtanH0) + ((q11EdgeS005G004082P08AtanDown * q11EdgeS005G004082P08AtanP6) / (13 : Rat))) = N3.frac (2642474485027929130988017292530645978036951393480009759537984231318618722115520521461464871108711393938874505372769138039037819915107075820257472238667477177765) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((47093964793 : Int) * 1099511627776 - (94187929585 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G004082P08AtanUp - q11EdgeS005G004082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((2642474485027929130988017292530645978036951393480009759537984231318618722115520521461464871108711393938874505372769138039037819915107075820257472238667477177765 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2642474485056052963677814066543162787480158028728498880205252956416708867164785495456492139580375231621373504540948018861510572180772166633152180400991845373349 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G004082P08AtanDown * q11EdgeS005G004082P08AtanH0) + ((q11EdgeS005G004082P08AtanDown * q11EdgeS005G004082P08AtanP6) / (13 : Rat))) + (q11EdgeS005G004082P08AtanUp - q11EdgeS005G004082P08AtanDown)) = N3.frac (2642474485056052963677814066543162787480158028728498880205252956416708867164785495456492139580375231621373504540948018861510572180772166633152180400991845373349) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G004082P08AtanSeries.lo = N3.frac (2642474485027865495191252424293890070128067637534028762000725000481861821984223253231000168839527904889589573690112426179868665280736745169193897865032223271515) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c73f5878ef3bd55e
  have hBridge52 : q11EdgeS005G004082P08AtanSeries.hi = N3.frac (2642474485056052963677814066543162787480158028728498880205252956416708867164785495456492139580375231621373504540948018861510572180772166633152180400991845373349) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b998de4b806656e6
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (2642474485027865495191252424293890070128067637534028762000725000481861821984223253231000168839527904889589573690112426179868665280736745169193897865032223271515 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2642474485027865495191252424293890070128067637534028762000725000481861821984223253231000168839527904889589573690112426179868665280736745169193897865032223271515 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G004082P08AtanDown * q11EdgeS005G004082P08AtanH0) - ((q11EdgeS005G004082P08AtanDown * q11EdgeS005G004082P08AtanP6) / (13 : Rat))) = q11EdgeS005G004082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (2642474485056052963677814066543162787480158028728498880205252956416708867164785495456492139580375231621373504540948018861510572180772166633152180400991845373349 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2642474485056052963677814066543162787480158028728498880205252956416708867164785495456492139580375231621373504540948018861510572180772166633152180400991845373349 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G004082P08AtanDown * q11EdgeS005G004082P08AtanH0) + ((q11EdgeS005G004082P08AtanDown * q11EdgeS005G004082P08AtanP6) / (13 : Rat))) + (q11EdgeS005G004082P08AtanUp - q11EdgeS005G004082P08AtanDown)) = q11EdgeS005G004082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_23ac5e867392ca94 : q11EdgeS005G004082P08AtanShifted.lo = N3.frac (2642474485027865495191252424293890070128067637534028762000725000481861821984223253231000168839527904889589573690112426179868665280736745169193897865032223271515) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G004082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c8991dfe325ee4bc : q11EdgeS005G004082P08AtanShifted.hi = N3.frac (2642474485056052963677814066543162787480158028728498880205252956416708867164785495456492139580375231621373504540948018861510572180772166633152180400991845373349) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G004082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P08AtanShifted_exact : atanS q11EdgeS005G004082P08AtanReduced = q11EdgeS005G004082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G004082P08AtanReduced q11EdgeS005G004082P08AtanRatio q11EdgeS005G004082P08AtanIndex q11EdgeS005G004082P08AtanSeries q11EdgeS005G004082P08AtanShifted
    q11EdgeS005G004082P08AtanIndex_exact q11EdgeS005G004082P08AtanRatio_exact q11EdgeS005G004082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G004082P08AtanSeries.lo = N3.frac (2642474485027865495191252424293890070128067637534028762000725000481861821984223253231000168839527904889589573690112426179868665280736745169193897865032223271515) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c73f5878ef3bd55e
  have hBridge5 : q11EdgeS005G004082P08AtanSeries.hi = N3.frac (2642474485056052963677814066543162787480158028728498880205252956416708867164785495456492139580375231621373504540948018861510572180772166633152180400991845373349) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b998de4b806656e6
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (2642474485027865495191252424293890070128067637534028762000725000481861821984223253231000168839527904889589573690112426179868665280736745169193897865032223271515 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2642474485027865495191252424293890070128067637534028762000725000481861821984223253231000168839527904889589573690112426179868665280736745169193897865032223271515 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS005G004082P08AtanSeries.lo) = N3.frac (2642474485027865495191252424293890070128067637534028762000725000481861821984223253231000168839527904889589573690112426179868665280736745169193897865032223271515) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (2642474485056052963677814066543162787480158028728498880205252956416708867164785495456492139580375231621373504540948018861510572180772166633152180400991845373349 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2642474485056052963677814066543162787480158028728498880205252956416708867164785495456492139580375231621373504540948018861510572180772166633152180400991845373349 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS005G004082P08AtanSeries.hi) = N3.frac (2642474485056052963677814066543162787480158028728498880205252956416708867164785495456492139580375231621373504540948018861510572180772166633152180400991845373349) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS005G004082P08AtanShifted.lo = N3.frac (2642474485027865495191252424293890070128067637534028762000725000481861821984223253231000168839527904889589573690112426179868665280736745169193897865032223271515) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_23ac5e867392ca94
  have hBridge17 : q11EdgeS005G004082P08AtanShifted.hi = N3.frac (2642474485056052963677814066543162787480158028728498880205252956416708867164785495456492139580375231621373504540948018861510572180772166633152180400991845373349) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c8991dfe325ee4bc
  have hInt18 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (2642474485027865495191252424293890070128067637534028762000725000481861821984223253231000168839527904889589573690112426179868665280736745169193897865032223271515 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2642474485027865495191252424293890070128067637534028762000725000481861821984223253231000168839527904889589573690112426179868665280736745169193897865032223271515 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS005G004082P08AtanSeries.lo) = q11EdgeS005G004082P08AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (2642474485056052963677814066543162787480158028728498880205252956416708867164785495456492139580375231621373504540948018861510572180772166633152180400991845373349 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2642474485056052963677814066543162787480158028728498880205252956416708867164785495456492139580375231621373504540948018861510572180772166633152180400991845373349 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS005G004082P08AtanSeries.hi) = q11EdgeS005G004082P08AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS005G004082P08AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_157fb66560d54f6c : q11EdgeS005G004082P08AtanPositive.lo = N3.frac (2642474485027865495191252424293890070128067637534028762000725000481861821984223253231000168839527904889589573690112426179868665280736745169193897865032223271515) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G004082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f542da48481227c5 : q11EdgeS005G004082P08AtanPositive.hi = N3.frac (2642474485056052963677814066543162787480158028728498880205252956416708867164785495456492139580375231621373504540948018861510572180772166633152180400991845373349) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G004082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P08AtanPositive_exact : atanP q11EdgeS005G004082P08AtanMagnitude = q11EdgeS005G004082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G004082P08AtanMagnitude q11EdgeS005G004082P08AtanReduced q11EdgeS005G004082P08AtanShifted q11EdgeS005G004082P08AtanPositive
    q11EdgeS005G004082P08AtanReduced_exact q11EdgeS005G004082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G004082P08AtanMagnitude = N3.frac (51581835914091539159) (602145398237500000000) := by simp only [q11EdgeS005G004082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (602145398237500000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (51581835914091539159 : Int) * 1 ≤ (1 : Int) * 602145398237500000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G004082P08AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G004082P08AtanShifted.lo = N3.frac (2642474485027865495191252424293890070128067637534028762000725000481861821984223253231000168839527904889589573690112426179868665280736745169193897865032223271515) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_23ac5e867392ca94
  have hBridge10 : q11EdgeS005G004082P08AtanShifted.hi = N3.frac (2642474485056052963677814066543162787480158028728498880205252956416708867164785495456492139580375231621373504540948018861510572180772166633152180400991845373349) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c8991dfe325ee4bc
  have hBridge11 : q11EdgeS005G004082P08AtanPositive.lo = N3.frac (2642474485027865495191252424293890070128067637534028762000725000481861821984223253231000168839527904889589573690112426179868665280736745169193897865032223271515) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_157fb66560d54f6c
  have hBridge12 : q11EdgeS005G004082P08AtanPositive.hi = N3.frac (2642474485056052963677814066543162787480158028728498880205252956416708867164785495456492139580375231621373504540948018861510572180772166633152180400991845373349) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f542da48481227c5
  have hInt13 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt15 : (2642474485027865495191252424293890070128067637534028762000725000481861821984223253231000168839527904889589573690112426179868665280736745169193897865032223271515 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2642474485027865495191252424293890070128067637534028762000725000481861821984223253231000168839527904889589573690112426179868665280736745169193897865032223271515 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G004082P08AtanShifted.lo = q11EdgeS005G004082P08AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt18 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (2642474485056052963677814066543162787480158028728498880205252956416708867164785495456492139580375231621373504540948018861510572180772166633152180400991845373349 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2642474485056052963677814066543162787480158028728498880205252956416708867164785495456492139580375231621373504540948018861510572180772166633152180400991845373349 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G004082P08AtanShifted.hi = q11EdgeS005G004082P08AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G004082P08AtanValue_exact : atanI q11EdgeS005G004082P08AtanArgument = q11EdgeS005G004082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G004082P08AtanArgument q11EdgeS005G004082P08AtanMagnitude q11EdgeS005G004082P08AtanPositive q11EdgeS005G004082P08AtanValue
    q11EdgeS005G004082P08AtanMagnitude_exact q11EdgeS005G004082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G004082P08AtanArgument = N3.frac (51581835914091539159) (602145398237500000000) := by simp only [q11EdgeS005G004082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (602145398237500000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 602145398237500000000 ≤ (51581835914091539159 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G004082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G004082P08AtanPositive.lo = N3.frac (2642474485027865495191252424293890070128067637534028762000725000481861821984223253231000168839527904889589573690112426179868665280736745169193897865032223271515) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_157fb66560d54f6c
  have hBridge10 : q11EdgeS005G004082P08AtanPositive.hi = N3.frac (2642474485056052963677814066543162787480158028728498880205252956416708867164785495456492139580375231621373504540948018861510572180772166633152180400991845373349) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f542da48481227c5
  have hInt11 : 0 < ((9009 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (93958548046 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) ≤ (2642474485027865495191252424293890070128067637534028762000725000481861821984223253231000168839527904889589573690112426179868665280736745169193897865032223271515 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6519983182780632527325303757572620448261240362360677362574046750021956663239214834877027049559884818217028147188625458039847140589039394244081546294213975474176 rfl
  have hInt13 : (2642474485027865495191252424293890070128067637534028762000725000481861821984223253231000168839527904889589573690112426179868665280736745169193897865032223271515 : Int) * 1099511627776 < ((93958548046 : Int)+1) * ((9009 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 24402497877277698933810668391889515298928930947134841854043313901879322606375526851909042851799637224678203087474300066988368854355684227809658164143113799467007 rfl
  have hBridge14 : (rdn q11EdgeS005G004082P08AtanPositive.lo) = N3.frac (93958548046) 1099511627776 := root129_rdn_cert (93958548046 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((9009 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt16 : ((93958548048 : Int)-1) * ((9009 * 2 ^ 520 : Nat) : Int) < (2642474485056052963677814066543162787480158028728498880205252956416708867164785495456492139580375231621373504540948018861510572180772166633152180400991845373349 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6589951481266395517050951016054151239591525689716821469578360546184484177859550739778166016562230741443864071675505941006223511539295919460619187254213975474175 rfl
  have hInt17 : (2642474485056052963677814066543162787480158028728498880205252956416708867164785495456492139580375231621373504540948018861510572180772166633152180400991845373349 : Int) * 1099511627776 ≤ (93958548048 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 24332529578791935944085021133407984507598645619778697747039000105716795091755190947007903884797291301451367162987419584021992483405427702593120523183113799467008 rfl
  have hBridge18 : (rup q11EdgeS005G004082P08AtanPositive.hi) = N3.frac (93958548048) 1099511627776 := root129_rup_cert (93958548048 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G004082P08AtanValue.lo = N3.frac (46979274023) (549755813888) := by simp only [q11EdgeS005G004082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G004082P08AtanValue.hi = N3.frac (5872409253) (68719476736) := by simp only [q11EdgeS005G004082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (93958548046 : Int) * 549755813888 = (46979274023 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G004082P08AtanPositive.lo) = q11EdgeS005G004082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (93958548048 : Int) * 68719476736 = (5872409253 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G004082P08AtanPositive.hi) = q11EdgeS005G004082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G004082P08 : EV := ⟨⟨((12941432417 : Rat) / 1099511627776), ((12941432421 : Rat) / 1099511627776)⟩, ⟨((273181457387 : Rat) / 2199023255552), ((68295364349 : Rat) / 549755813888)⟩, ⟨((46979274023 : Rat) / 549755813888), ((5872409253 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS005G004082P08AtU_exact : edge q11EdgeS005G004082P08U q11EdgeS005G004082Y = q11EdgeS005G004082P08 := by
  refine q11Edge082_exact q11EdgeS005G004082P08U q11EdgeS005G004082Y q11EdgeS005G004082P08LogArgument q11EdgeS005G004082P08AtanArgument q11EdgeS005G004082P08LogValue q11EdgeS005G004082P08AtanValue q11EdgeS005G004082P08
    q11EdgeS005G004082P08LogArgument_exact q11EdgeS005G004082P08AtanArgument_exact q11EdgeS005G004082P08LogValue_exact q11EdgeS005G004082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G004082P08U = N3.frac (51581835914091539159) (533749224457869205000) := by simp only [q11EdgeS005G004082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 533749224457869205000 ≤ (51581835914091539159 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G004082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (106749844891573841 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 106749844891573841 ≤ (120429079647500000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G004082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G004082P08LogValue.lo = N3.frac (273181457387) (1099511627776) := by simp only [q11EdgeS005G004082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G004082P08LogValue.hi = N3.frac (68295364349) (274877906944) := by simp only [q11EdgeS005G004082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (273181457387 : Int) * (2199023255552 : Int) = (273181457387 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P08LogValue.lo) = N3.frac (273181457387) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (68295364349 : Int) * (549755813888 : Int) = (68295364349 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P08LogValue.hi) = N3.frac (68295364349) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G004082P08AtanValue.lo = N3.frac (46979274023) (549755813888) := by simp only [q11EdgeS005G004082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G004082P08AtanValue.hi = N3.frac (5872409253) (68719476736) := by simp only [q11EdgeS005G004082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((273181457387 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1925841798165 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1925841798165) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (234745391443139744288821215232000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (51581835914091539159 : Int) * (-1925841798165 : Int) * (234745391443139744288821215232000 : Int) = (-19867691125889205247276214368647 : Int) * 533749224457869205000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G004082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P08LogValue.lo) - (1 : Rat))) = N3.frac (-19867691125889205247276214368647) (234745391443139744288821215232000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (1833948370649529252256415744 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (120429079647500000 : Int) * (46979274023 : Int) * (1833948370649529252256415744 : Int) = (176802210409299835840390625 : Int) * 106749844891573841 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G004082Y * q11EdgeS005G004082P08AtanValue.lo) = N3.frac (176802210409299835840390625) (1833948370649529252256415744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (234745391443139744288821215232000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1833948370649529252256415744 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (234745391443139744288821215232000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-19867691125889205247276214368647 : Int) * 1833948370649529252256415744 + (176802210409299835840390625 : Int) * 234745391443139744288821215232000) * (234745391443139744288821215232000 : Int) = (2762991806501173740293785631353 : Int) * 234745391443139744288821215232000 * 1833948370649529252256415744 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G004082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G004082Y * q11EdgeS005G004082P08AtanValue.lo)) = N3.frac (2762991806501173740293785631353) (234745391443139744288821215232000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((68295364349 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-481460449539 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P08LogValue.hi) - (1 : Rat)) = N3.frac (-481460449539) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (293431739303924680361026519040000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (51581835914091539159 : Int) * (-481460449539 : Int) * (293431739303924680361026519040000 : Int) = (-24834613907245447428288561997701 : Int) * 533749224457869205000 * 549755813888 := by decide +kernel
  have hBridge67 : (q11EdgeS005G004082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P08LogValue.hi) - (1 : Rat))) = N3.frac (-24834613907245447428288561997701) (293431739303924680361026519040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (229243546331191156532051968 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (120429079647500000 : Int) * (5872409253 : Int) * (229243546331191156532051968 : Int) = (22100276301632905572421875 : Int) * 106749844891573841 * 68719476736 := by decide +kernel
  have hBridge72 : (q11EdgeS005G004082Y * q11EdgeS005G004082P08AtanValue.hi) = N3.frac (22100276301632905572421875) (229243546331191156532051968) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (293431739303924680361026519040000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (229243546331191156532051968 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (293431739303924680361026519040000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-24834613907245447428288561997701 : Int) * 229243546331191156532051968 + (22100276301632905572421875 : Int) * 293431739303924680361026519040000) * (293431739303924680361026519040000 : Int) = (3453739758844671704411438002299 : Int) * 293431739303924680361026519040000 * 229243546331191156532051968 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G004082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G004082Y * q11EdgeS005G004082P08AtanValue.hi)) = N3.frac (3453739758844671704411438002299) (293431739303924680361026519040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (234745391443139744288821215232000 : Nat) := by decide +kernel
  have hInt79 : (12941432417 : Int) * 234745391443139744288821215232000 ≤ (2762991806501173740293785631353 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (2762991806501173740293785631353 : Int) * 1099511627776 < ((12941432417 : Int)+1) * 234745391443139744288821215232000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G004082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G004082Y * q11EdgeS005G004082P08AtanValue.lo))) = N3.frac (12941432417) 1099511627776 := root129_rdn_cert (12941432417 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (293431739303924680361026519040000 : Nat) := by decide +kernel
  have hInt83 : ((12941432421 : Int)-1) * 293431739303924680361026519040000 < (3453739758844671704411438002299 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (3453739758844671704411438002299 : Int) * 1099511627776 ≤ (12941432421 : Int) * 293431739303924680361026519040000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G004082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G004082Y * q11EdgeS005G004082P08AtanValue.hi))) = N3.frac (12941432421) 1099511627776 := root129_rup_cert (12941432421 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G004082P08.g.lo = N3.frac (12941432417) (1099511627776) := by simp only [q11EdgeS005G004082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (12941432417 : Int) * 1099511627776 = (12941432417 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G004082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G004082Y * q11EdgeS005G004082P08AtanValue.lo))) = q11EdgeS005G004082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G004082P08.g.hi = N3.frac (12941432421) (1099511627776) := by simp only [q11EdgeS005G004082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (12941432421 : Int) * 1099511627776 = (12941432421 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G004082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G004082Y * q11EdgeS005G004082P08AtanValue.hi))) = q11EdgeS005G004082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G004082P08.l.lo = N3.frac (273181457387) (2199023255552) := by simp only [q11EdgeS005G004082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (273181457387 : Int) * 2199023255552 = (273181457387 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P08LogValue.lo) = q11EdgeS005G004082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G004082P08.l.hi = N3.frac (68295364349) (549755813888) := by simp only [q11EdgeS005G004082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (68295364349 : Int) * 549755813888 = (68295364349 : Int) * 549755813888 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P08LogValue.hi) = q11EdgeS005G004082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G004082P08.a.lo = N3.frac (46979274023) (549755813888) := by simp only [q11EdgeS005G004082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (46979274023 : Int) * 549755813888 = (46979274023 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G004082P08AtanValue.lo = q11EdgeS005G004082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G004082P08.a.hi = N3.frac (5872409253) (68719476736) := by simp only [q11EdgeS005G004082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (5872409253 : Int) * 68719476736 = (5872409253 : Int) * 68719476736 := by decide +kernel
  have hBridge115 : q11EdgeS005G004082P08AtanValue.hi = q11EdgeS005G004082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G004082P08_exact : edge (q11EdgeS005G004082X - pinnedEdge 8) q11EdgeS005G004082Y = q11EdgeS005G004082P08 := by
  rw [q11EdgeS005G004082P08U_exact]
  exact q11EdgeS005G004082P08AtU_exact

end Li2Lean.P0.Q11Data
end
