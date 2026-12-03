/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G009.Coordinates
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

def q11EdgeS005G009082P03U : Rat := ((17247829801767215559 : Rat) / 42164298178834861250)
def q11EdgeS005G009082P03LogArgument : Rat := ((2615651069484555397794433423481971682481 : Rat) / 1777828040913696797049212598306751562500)
def q11EdgeS005G009082P03AtanArgument : Rat := ((5749276600589071853 : Rat) / 16049103251562500000)
theorem q11EdgeS005G009082P03U_exact : q11EdgeS005G009082X - pinnedEdge 3 = q11EdgeS005G009082P03U := by
  have hBridge1 : q11EdgeS005G009082X = N3.frac (174402064654156015361) (168657192715339445000) := by simp only [q11EdgeS005G009082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (42164298178834861250 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((174402064654156015361 : Int) * 32 - (20 : Int) * 168657192715339445000) * (42164298178834861250 : Int) = (17247829801767215559 : Int) * 168657192715339445000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G009082X - pinnedEdge 3) = N3.frac (17247829801767215559) (42164298178834861250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G009082P03U = N3.frac (17247829801767215559) (42164298178834861250) := by simp only [q11EdgeS005G009082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (42164298178834861250 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (42164298178834861250 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (17247829801767215559 : Int) * 42164298178834861250 = (17247829801767215559 : Int) * 42164298178834861250 := by decide +kernel
  have hBridge12 : (q11EdgeS005G009082X - pinnedEdge 3) = q11EdgeS005G009082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G009082P03LogArgument_exact : q11EdgeS005G009082P03U ^ 2 + q11EdgeS005G009082Y ^ 2 = q11EdgeS005G009082P03LogArgument := by
  have hBridge1 : q11EdgeS005G009082P03U = N3.frac (17247829801767215559) (42164298178834861250) := by simp only [q11EdgeS005G009082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (42164298178834861250 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (42164298178834861250 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1777828040913696797049212598306751562500 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (17247829801767215559 : Int) * (17247829801767215559 : Int) * (1777828040913696797049212598306751562500 : Int) = (297487632870729306366210767231971682481 : Int) * 42164298178834861250 * 42164298178834861250 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082P03U * q11EdgeS005G009082P03U) = N3.frac (297487632870729306366210767231971682481) (1777828040913696797049212598306751562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P03U ^ 2) = (q11EdgeS005G009082P03U * q11EdgeS005G009082P03U) := pow_two q11EdgeS005G009082P03U
  have hBridge8 : (q11EdgeS005G009082P03U ^ 2) = N3.frac (297487632870729306366210767231971682481) (1777828040913696797049212598306751562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082Y = N3.frac (38517847803750000) (33731438543067889) := by simp only [q11EdgeS005G009082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1137809946184765950111496062916321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (38517847803750000 : Int) * (38517847803750000 : Int) * (1137809946184765950111496062916321 : Int) = (1483624599432848698514062500000000 : Int) * 33731438543067889 * 33731438543067889 := by decide +kernel
  have hBridge14 : (q11EdgeS005G009082Y * q11EdgeS005G009082Y) = N3.frac (1483624599432848698514062500000000) (1137809946184765950111496062916321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G009082Y ^ 2) = (q11EdgeS005G009082Y * q11EdgeS005G009082Y) := pow_two q11EdgeS005G009082Y
  have hBridge16 : (q11EdgeS005G009082Y ^ 2) = N3.frac (1483624599432848698514062500000000) (1137809946184765950111496062916321) := hBridge15.trans hBridge14
  have hInt17 : (1777828040913696797049212598306751562500 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1137809946184765950111496062916321 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1777828040913696797049212598306751562500 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((297487632870729306366210767231971682481 : Int) * 1137809946184765950111496062916321 + (1483624599432848698514062500000000 : Int) * 1777828040913696797049212598306751562500) * (1777828040913696797049212598306751562500 : Int) = (2615651069484555397794433423481971682481 : Int) * 1777828040913696797049212598306751562500 * 1137809946184765950111496062916321 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G009082P03U ^ 2) + (q11EdgeS005G009082Y ^ 2)) = N3.frac (2615651069484555397794433423481971682481) (1777828040913696797049212598306751562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G009082P03LogArgument = N3.frac (2615651069484555397794433423481971682481) (1777828040913696797049212598306751562500) := by simp only [q11EdgeS005G009082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1777828040913696797049212598306751562500 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1777828040913696797049212598306751562500 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2615651069484555397794433423481971682481 : Int) * 1777828040913696797049212598306751562500 = (2615651069484555397794433423481971682481 : Int) * 1777828040913696797049212598306751562500 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G009082P03U ^ 2) + (q11EdgeS005G009082Y ^ 2)) = q11EdgeS005G009082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G009082P03AtanArgument_exact : q11EdgeS005G009082P03U / q11EdgeS005G009082Y = q11EdgeS005G009082P03AtanArgument := by
  have hBridge1 : q11EdgeS005G009082P03U = N3.frac (17247829801767215559) (42164298178834861250) := by simp only [q11EdgeS005G009082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082Y = N3.frac (38517847803750000) (33731438543067889) := by simp only [q11EdgeS005G009082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (42164298178834861250 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (16049103251562500000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (38517847803750000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (17247829801767215559 : Int) * 33731438543067889 * (16049103251562500000 : Int) = (5749276600589071853 : Int) * 42164298178834861250 * (38517847803750000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082P03U / q11EdgeS005G009082Y) = N3.frac (5749276600589071853) (16049103251562500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G009082P03AtanArgument = N3.frac (5749276600589071853) (16049103251562500000) := by simp only [q11EdgeS005G009082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (16049103251562500000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (16049103251562500000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5749276600589071853 : Int) * 16049103251562500000 = (5749276600589071853 : Int) * 16049103251562500000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G009082P03U / q11EdgeS005G009082Y) = q11EdgeS005G009082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G009082P03LogK : Int := 1
def q11EdgeS005G009082P03LogDown : Rat := ((202208727371 : Rat) / 274877906944)
def q11EdgeS005G009082P03LogUp : Rat := ((808834909485 : Rat) / 1099511627776)
def q11EdgeS005G009082P03LogY : Rat := ((-72669179573 : Rat) / 477086634315)
theorem q11EdgeS005G009082P03LogK_exact : logRed q11EdgeS005G009082P03LogArgument = q11EdgeS005G009082P03LogK := by
  have hBridge1 : q11EdgeS005G009082P03LogArgument = N3.frac (2615651069484555397794433423481971682481) (1777828040913696797049212598306751562500) := by simp only [q11EdgeS005G009082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1777828040913696797049212598306751562500 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (794449181296542485977163981790004073421 : Int) * 2615651069484555397794433423481971682481 + (-1168842994309766144967794650836126582767 : Int) * 1777828040913696797049212598306751562500 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G009082P03LogArgument.num = (2615651069484555397794433423481971682481 : Int) ∧ q11EdgeS005G009082P03LogArgument.den = (1777828040913696797049212598306751562500 : Nat) := N3.canonical hInt2 (794449181296542485977163981790004073421) (-1168842994309766144967794650836126582767) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 130 ≤ 2615651069484555397794433423481971682481 := by decide +kernel
  have hInt6 : (2615651069484555397794433423481971682481 : Nat) < 2 ^ (130 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 2615651069484555397794433423481971682481 = 130 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 1777828040913696797049212598306751562500 := by decide +kernel
  have hInt9 : (1777828040913696797049212598306751562500 : Nat) < 2 ^ (130 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 1777828040913696797049212598306751562500 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (1777828040913696797049212598306751562500 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1777828040913696797049212598306751562500 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2615651069484555397794433423481971682481 : Int) * 1 * (1777828040913696797049212598306751562500 : Int) = (2615651069484555397794433423481971682481 : Int) * 1777828040913696797049212598306751562500 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G009082P03LogArgument / pow2z (0 : Int)) = N3.frac (2615651069484555397794433423481971682481) (1777828040913696797049212598306751562500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3 : Int) := by decide +kernel
  have hInt40 : 0 < (1777828040913696797049212598306751562500 : Int) := by decide +kernel
  have hInt41 : (4 : Int) * 1777828040913696797049212598306751562500 < (2615651069484555397794433423481971682481 : Int) * 3 := by decide +kernel
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS005G009082P03LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (130 : Int) - 130 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G009082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G009082P03LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2615651069484555397794433423481971682481 : Int) - (Nat.log2 1777828040913696797049212598306751562500 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS005G009082P03LogArgument (0) he hBridge42
theorem q11EdgeS005G009082P03LogDown_exact : rdn (q11EdgeS005G009082P03LogArgument / pow2z q11EdgeS005G009082P03LogK) = q11EdgeS005G009082P03LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G009082P03LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G009082P03LogK]
  have hBridge8 : pow2z q11EdgeS005G009082P03LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082P03LogArgument = N3.frac (2615651069484555397794433423481971682481) (1777828040913696797049212598306751562500) := by simp only [q11EdgeS005G009082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1777828040913696797049212598306751562500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3555656081827393594098425196613503125000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2615651069484555397794433423481971682481 : Int) * 1 * (3555656081827393594098425196613503125000 : Int) = (2615651069484555397794433423481971682481 : Int) * 1777828040913696797049212598306751562500 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082P03LogArgument / pow2z q11EdgeS005G009082P03LogK) = N3.frac (2615651069484555397794433423481971682481) (3555656081827393594098425196613503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3555656081827393594098425196613503125000 : Nat) := by decide +kernel
  have hInt17 : (808834909484 : Int) * 3555656081827393594098425196613503125000 ≤ (2615651069484555397794433423481971682481 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (2615651069484555397794433423481971682481 : Int) * 1099511627776 < ((808834909484 : Int)+1) * 3555656081827393594098425196613503125000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G009082P03LogArgument / pow2z q11EdgeS005G009082P03LogK)) = N3.frac (808834909484) 1099511627776 := root129_rdn_cert (808834909484 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G009082P03LogDown = N3.frac (202208727371) (274877906944) := by simp only [q11EdgeS005G009082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (808834909484 : Int) * 274877906944 = (202208727371 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G009082P03LogArgument / pow2z q11EdgeS005G009082P03LogK)) = q11EdgeS005G009082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G009082P03LogUp_exact : rup (q11EdgeS005G009082P03LogArgument / pow2z q11EdgeS005G009082P03LogK) = q11EdgeS005G009082P03LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G009082P03LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G009082P03LogK]
  have hBridge8 : pow2z q11EdgeS005G009082P03LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082P03LogArgument = N3.frac (2615651069484555397794433423481971682481) (1777828040913696797049212598306751562500) := by simp only [q11EdgeS005G009082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1777828040913696797049212598306751562500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3555656081827393594098425196613503125000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2615651069484555397794433423481971682481 : Int) * 1 * (3555656081827393594098425196613503125000 : Int) = (2615651069484555397794433423481971682481 : Int) * 1777828040913696797049212598306751562500 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082P03LogArgument / pow2z q11EdgeS005G009082P03LogK) = N3.frac (2615651069484555397794433423481971682481) (3555656081827393594098425196613503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3555656081827393594098425196613503125000 : Nat) := by decide +kernel
  have hInt17 : ((808834909485 : Int)-1) * 3555656081827393594098425196613503125000 < (2615651069484555397794433423481971682481 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (2615651069484555397794433423481971682481 : Int) * 1099511627776 ≤ (808834909485 : Int) * 3555656081827393594098425196613503125000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G009082P03LogArgument / pow2z q11EdgeS005G009082P03LogK)) = N3.frac (808834909485) 1099511627776 := root129_rup_cert (808834909485 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G009082P03LogUp = N3.frac (808834909485) (1099511627776) := by simp only [q11EdgeS005G009082P03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (808834909485 : Int) * 1099511627776 = (808834909485 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G009082P03LogArgument / pow2z q11EdgeS005G009082P03LogK)) = q11EdgeS005G009082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G009082P03LogY_exact : logCoordinate q11EdgeS005G009082P03LogDown = q11EdgeS005G009082P03LogY := by
  have hBridge1 : q11EdgeS005G009082P03LogDown = N3.frac (202208727371) (274877906944) := by simp only [q11EdgeS005G009082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((202208727371 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-72669179573 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G009082P03LogDown - (1 : Rat)) = N3.frac (-72669179573) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((202208727371 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (477086634315 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G009082P03LogDown + (1 : Rat)) = N3.frac (477086634315) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (477086634315 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (477086634315 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-72669179573 : Int) * 274877906944 * (477086634315 : Int) = (-72669179573 : Int) * 274877906944 * (477086634315 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G009082P03LogDown - (1 : Rat)) / (q11EdgeS005G009082P03LogDown + (1 : Rat))) = N3.frac (-72669179573) (477086634315) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G009082P03LogDown = ((q11EdgeS005G009082P03LogDown - (1 : Rat)) / (q11EdgeS005G009082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G009082P03LogDown = N3.frac (-72669179573) (477086634315) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G009082P03LogY = N3.frac (-72669179573) (477086634315) := by simp only [q11EdgeS005G009082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (477086634315 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (477086634315 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-72669179573 : Int) * 477086634315 = (-72669179573 : Int) * 477086634315 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G009082P03LogDown = q11EdgeS005G009082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G009082P03LogH0 : Rat := ((47408494371083010160310690742394870853393735796083398816513983431104770056406212938594383040561691759119742345337361468 : Rat) / 47039557092788345557987598410639993197306460159012184529988698223401028365237920533597567293664743883897128157939453125)
def q11EdgeS005G009082P03LogH1 : Rat := ((69863771289142560073982595607418212386244572894221339328156923999566327535968936580975761238767 : Rat) / 206665852649065846442473022914006904031456619945428904384929088640284729682766911943487780078125)
def q11EdgeS005G009082P03LogH2 : Rat := ((184659891621333437779908670713758705679632543692596351717223431497364448 : Rat) / 907975697282094599272915151210443180577491536003794480523744241857703125)
def q11EdgeS005G009082P03LogH3 : Rat := ((580356491209548868569803110378075901530460522887 : Rat) / 3989144100427818611000714915319798873806534248125)
def q11EdgeS005G009082P03LogH4 : Rat := ((283472834444497352763604 : Rat) / 2503728223062159890711475)
def q11EdgeS005G009082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G009082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G009082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G009082P03LogP1 : Rat := ((5280809659812920462329 : Rat) / 227611656642014535519225)
def q11EdgeS005G009082P03LogP2 : Rat := ((27886950663173452740592297349695195108104241 : Rat) / 51807066239322319623385907991166219140344600625)
def q11EdgeS005G009082P03LogP3 : Rat := ((147265678444812697650952801581472009499576884446173777728445637289 : Rat) / 11791892172494735055492404561174586760746643324724603643165509634515625)
def q11EdgeS005G009082P03LogP4 : Rat := ((777682017290270275607549153030770106932473396119250071854759796958246285330516922186081 : Rat) / 2683972112325530473278870427454635117291644414875700056947131021302399086789180674590750390625)
def q11EdgeS005G009082P03LogP5 : Rat := ((4106790709169257903189493544882415013741834377877527936443813103730923607956803508323138607112446083888642649 : Rat) / 610903338867381111142696083255064846718265716350807591298554522381831537210882084851916458359282388102560105947265625)
def q11EdgeS005G009082P03LogP6 : Rat := ((21687180047810971203011479333307847440015670639986968336527572448806548202306028075712342700682266414938067139443387591377347269521 : Rat) / 139048721007742602440394504675876482119318742935418277719532334419877339948705131248363358415165246707276271977145634269961245766328369140625)
theorem q11EdgeS005G009082P03LogH6_exact : hsum (q11EdgeS005G009082P03LogY ^ 2) 6 0 = q11EdgeS005G009082P03LogH6 := by
  have hBridge1 : q11EdgeS005G009082P03LogY = N3.frac (-72669179573) (477086634315) := by simp only [q11EdgeS005G009082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (477086634315 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (477086634315 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (227611656642014535519225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-72669179573 : Int) * (-72669179573 : Int) * (227611656642014535519225 : Int) = (5280809659812920462329 : Int) * 477086634315 * 477086634315 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082P03LogY * q11EdgeS005G009082P03LogY) = N3.frac (5280809659812920462329) (227611656642014535519225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P03LogY ^ 2) = (q11EdgeS005G009082P03LogY * q11EdgeS005G009082P03LogY) := pow_two q11EdgeS005G009082P03LogY
  have hBridge8 : (q11EdgeS005G009082P03LogY ^ 2) = N3.frac (5280809659812920462329) (227611656642014535519225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082P03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G009082P03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G009082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G009082P03LogH5_exact : hsum (q11EdgeS005G009082P03LogY ^ 2) 5 1 = q11EdgeS005G009082P03LogH5 := by
  have hBridge1 : q11EdgeS005G009082P03LogY = N3.frac (-72669179573) (477086634315) := by simp only [q11EdgeS005G009082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (477086634315 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (477086634315 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (227611656642014535519225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-72669179573 : Int) * (-72669179573 : Int) * (227611656642014535519225 : Int) = (5280809659812920462329 : Int) * 477086634315 * 477086634315 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082P03LogY * q11EdgeS005G009082P03LogY) = N3.frac (5280809659812920462329) (227611656642014535519225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P03LogY ^ 2) = (q11EdgeS005G009082P03LogY * q11EdgeS005G009082P03LogY) := pow_two q11EdgeS005G009082P03LogY
  have hBridge8 : (q11EdgeS005G009082P03LogY ^ 2) = N3.frac (5280809659812920462329) (227611656642014535519225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082P03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G009082P03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G009082P03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G009082P03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (227611656642014535519225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5280809659812920462329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 227611656642014535519225 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G009082P03LogY ^ 2) * q11EdgeS005G009082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G009082P03LogY ^ 2) * q11EdgeS005G009082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G009082P03LogY ^ 2) * q11EdgeS005G009082P03LogH6)) = q11EdgeS005G009082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G009082P03LogY ^ 2) 5 0 q11EdgeS005G009082P03LogH6 q11EdgeS005G009082P03LogH5 q11EdgeS005G009082P03LogH6_exact hBridge32
theorem q11EdgeS005G009082P03LogH4_exact : hsum (q11EdgeS005G009082P03LogY ^ 2) 4 2 = q11EdgeS005G009082P03LogH4 := by
  have hBridge1 : q11EdgeS005G009082P03LogY = N3.frac (-72669179573) (477086634315) := by simp only [q11EdgeS005G009082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (477086634315 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (477086634315 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (227611656642014535519225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-72669179573 : Int) * (-72669179573 : Int) * (227611656642014535519225 : Int) = (5280809659812920462329 : Int) * 477086634315 * 477086634315 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082P03LogY * q11EdgeS005G009082P03LogY) = N3.frac (5280809659812920462329) (227611656642014535519225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P03LogY ^ 2) = (q11EdgeS005G009082P03LogY * q11EdgeS005G009082P03LogY) := pow_two q11EdgeS005G009082P03LogY
  have hBridge8 : (q11EdgeS005G009082P03LogY ^ 2) = N3.frac (5280809659812920462329) (227611656642014535519225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082P03LogH4 = N3.frac (283472834444497352763604) (2503728223062159890711475) := by simp only [q11EdgeS005G009082P03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G009082P03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G009082P03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (227611656642014535519225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2503728223062159890711475 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5280809659812920462329 : Int) * (1 : Int) * (2503728223062159890711475 : Int) = (5280809659812920462329 : Int) * 227611656642014535519225 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G009082P03LogY ^ 2) * q11EdgeS005G009082P03LogH5) = N3.frac (5280809659812920462329) (2503728223062159890711475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2503728223062159890711475 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2503728223062159890711475 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2503728223062159890711475 + (5280809659812920462329 : Int) * 9) * (2503728223062159890711475 : Int) = (283472834444497352763604 : Int) * 9 * 2503728223062159890711475 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G009082P03LogY ^ 2) * q11EdgeS005G009082P03LogH5)) = N3.frac (283472834444497352763604) (2503728223062159890711475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2503728223062159890711475 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2503728223062159890711475 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (283472834444497352763604 : Int) * 2503728223062159890711475 = (283472834444497352763604 : Int) * 2503728223062159890711475 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G009082P03LogY ^ 2) * q11EdgeS005G009082P03LogH5)) = q11EdgeS005G009082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G009082P03LogY ^ 2) 4 1 q11EdgeS005G009082P03LogH5 q11EdgeS005G009082P03LogH4 q11EdgeS005G009082P03LogH5_exact hBridge32
theorem q11EdgeS005G009082P03LogH3_exact : hsum (q11EdgeS005G009082P03LogY ^ 2) 3 3 = q11EdgeS005G009082P03LogH3 := by
  have hBridge1 : q11EdgeS005G009082P03LogY = N3.frac (-72669179573) (477086634315) := by simp only [q11EdgeS005G009082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (477086634315 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (477086634315 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (227611656642014535519225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-72669179573 : Int) * (-72669179573 : Int) * (227611656642014535519225 : Int) = (5280809659812920462329 : Int) * 477086634315 * 477086634315 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082P03LogY * q11EdgeS005G009082P03LogY) = N3.frac (5280809659812920462329) (227611656642014535519225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P03LogY ^ 2) = (q11EdgeS005G009082P03LogY * q11EdgeS005G009082P03LogY) := pow_two q11EdgeS005G009082P03LogY
  have hBridge8 : (q11EdgeS005G009082P03LogY ^ 2) = N3.frac (5280809659812920462329) (227611656642014535519225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082P03LogH3 = N3.frac (580356491209548868569803110378075901530460522887) (3989144100427818611000714915319798873806534248125) := by simp only [q11EdgeS005G009082P03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G009082P03LogH4 = N3.frac (283472834444497352763604) (2503728223062159890711475) := by simp only [q11EdgeS005G009082P03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (227611656642014535519225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2503728223062159890711475 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (569877728632545515857244987902828410543790606875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5280809659812920462329 : Int) * (283472834444497352763604 : Int) * (569877728632545515857244987902828410543790606875 : Int) = (1496966082429050387508303210749641569524273716 : Int) * 227611656642014535519225 * 2503728223062159890711475 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G009082P03LogY ^ 2) * q11EdgeS005G009082P03LogH4) = N3.frac (1496966082429050387508303210749641569524273716) (569877728632545515857244987902828410543790606875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (569877728632545515857244987902828410543790606875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3989144100427818611000714915319798873806534248125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 569877728632545515857244987902828410543790606875 + (1496966082429050387508303210749641569524273716 : Int) * 7) * (3989144100427818611000714915319798873806534248125 : Int) = (580356491209548868569803110378075901530460522887 : Int) * 7 * 569877728632545515857244987902828410543790606875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G009082P03LogY ^ 2) * q11EdgeS005G009082P03LogH4)) = N3.frac (580356491209548868569803110378075901530460522887) (3989144100427818611000714915319798873806534248125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3989144100427818611000714915319798873806534248125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3989144100427818611000714915319798873806534248125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (580356491209548868569803110378075901530460522887 : Int) * 3989144100427818611000714915319798873806534248125 = (580356491209548868569803110378075901530460522887 : Int) * 3989144100427818611000714915319798873806534248125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G009082P03LogY ^ 2) * q11EdgeS005G009082P03LogH4)) = q11EdgeS005G009082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G009082P03LogY ^ 2) 3 2 q11EdgeS005G009082P03LogH4 q11EdgeS005G009082P03LogH3 q11EdgeS005G009082P03LogH4_exact hBridge32
theorem q11EdgeS005G009082P03LogH2_exact : hsum (q11EdgeS005G009082P03LogY ^ 2) 2 4 = q11EdgeS005G009082P03LogH2 := by
  have hBridge1 : q11EdgeS005G009082P03LogY = N3.frac (-72669179573) (477086634315) := by simp only [q11EdgeS005G009082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (477086634315 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (477086634315 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (227611656642014535519225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-72669179573 : Int) * (-72669179573 : Int) * (227611656642014535519225 : Int) = (5280809659812920462329 : Int) * 477086634315 * 477086634315 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082P03LogY * q11EdgeS005G009082P03LogY) = N3.frac (5280809659812920462329) (227611656642014535519225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P03LogY ^ 2) = (q11EdgeS005G009082P03LogY * q11EdgeS005G009082P03LogY) := pow_two q11EdgeS005G009082P03LogY
  have hBridge8 : (q11EdgeS005G009082P03LogY ^ 2) = N3.frac (5280809659812920462329) (227611656642014535519225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082P03LogH2 = N3.frac (184659891621333437779908670713758705679632543692596351717223431497364448) (907975697282094599272915151210443180577491536003794480523744241857703125) := by simp only [q11EdgeS005G009082P03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G009082P03LogH3 = N3.frac (580356491209548868569803110378075901530460522887) (3989144100427818611000714915319798873806534248125) := by simp only [q11EdgeS005G009082P03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (227611656642014535519225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3989144100427818611000714915319798873806534248125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (907975697282094599272915151210443180577491536003794480523744241857703125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5280809659812920462329 : Int) * (580356491209548868569803110378075901530460522887 : Int) * (907975697282094599272915151210443180577491536003794480523744241857703125 : Int) = (3064752164914517925325640471670069564134236491837455612474583125823823 : Int) * 227611656642014535519225 * 3989144100427818611000714915319798873806534248125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G009082P03LogY ^ 2) * q11EdgeS005G009082P03LogH3) = N3.frac (3064752164914517925325640471670069564134236491837455612474583125823823) (907975697282094599272915151210443180577491536003794480523744241857703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (907975697282094599272915151210443180577491536003794480523744241857703125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (907975697282094599272915151210443180577491536003794480523744241857703125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 907975697282094599272915151210443180577491536003794480523744241857703125 + (3064752164914517925325640471670069564134236491837455612474583125823823 : Int) * 5) * (907975697282094599272915151210443180577491536003794480523744241857703125 : Int) = (184659891621333437779908670713758705679632543692596351717223431497364448 : Int) * 5 * 907975697282094599272915151210443180577491536003794480523744241857703125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G009082P03LogY ^ 2) * q11EdgeS005G009082P03LogH3)) = N3.frac (184659891621333437779908670713758705679632543692596351717223431497364448) (907975697282094599272915151210443180577491536003794480523744241857703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (907975697282094599272915151210443180577491536003794480523744241857703125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (907975697282094599272915151210443180577491536003794480523744241857703125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (184659891621333437779908670713758705679632543692596351717223431497364448 : Int) * 907975697282094599272915151210443180577491536003794480523744241857703125 = (184659891621333437779908670713758705679632543692596351717223431497364448 : Int) * 907975697282094599272915151210443180577491536003794480523744241857703125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G009082P03LogY ^ 2) * q11EdgeS005G009082P03LogH3)) = q11EdgeS005G009082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G009082P03LogY ^ 2) 2 3 q11EdgeS005G009082P03LogH3 q11EdgeS005G009082P03LogH2 q11EdgeS005G009082P03LogH3_exact hBridge32
theorem q11EdgeS005G009082P03LogH1_exact : hsum (q11EdgeS005G009082P03LogY ^ 2) 1 5 = q11EdgeS005G009082P03LogH1 := by
  have hBridge1 : q11EdgeS005G009082P03LogY = N3.frac (-72669179573) (477086634315) := by simp only [q11EdgeS005G009082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (477086634315 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (477086634315 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (227611656642014535519225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-72669179573 : Int) * (-72669179573 : Int) * (227611656642014535519225 : Int) = (5280809659812920462329 : Int) * 477086634315 * 477086634315 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082P03LogY * q11EdgeS005G009082P03LogY) = N3.frac (5280809659812920462329) (227611656642014535519225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P03LogY ^ 2) = (q11EdgeS005G009082P03LogY * q11EdgeS005G009082P03LogY) := pow_two q11EdgeS005G009082P03LogY
  have hBridge8 : (q11EdgeS005G009082P03LogY ^ 2) = N3.frac (5280809659812920462329) (227611656642014535519225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082P03LogH1 = N3.frac (69863771289142560073982595607418212386244572894221339328156923999566327535968936580975761238767) (206665852649065846442473022914006904031456619945428904384929088640284729682766911943487780078125) := by simp only [q11EdgeS005G009082P03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G009082P03LogH2 = N3.frac (184659891621333437779908670713758705679632543692596351717223431497364448) (907975697282094599272915151210443180577491536003794480523744241857703125) := by simp only [q11EdgeS005G009082P03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (227611656642014535519225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (907975697282094599272915151210443180577491536003794480523744241857703125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (206665852649065846442473022914006904031456619945428904384929088640284729682766911943487780078125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5280809659812920462329 : Int) * (184659891621333437779908670713758705679632543692596351717223431497364448 : Int) * (206665852649065846442473022914006904031456619945428904384929088640284729682766911943487780078125 : Int) = (975153739453944593158254636082577709092366245745037866513894452804750975046632599813167879392 : Int) * 227611656642014535519225 * 907975697282094599272915151210443180577491536003794480523744241857703125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G009082P03LogY ^ 2) * q11EdgeS005G009082P03LogH2) = N3.frac (975153739453944593158254636082577709092366245745037866513894452804750975046632599813167879392) (206665852649065846442473022914006904031456619945428904384929088640284729682766911943487780078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (206665852649065846442473022914006904031456619945428904384929088640284729682766911943487780078125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (206665852649065846442473022914006904031456619945428904384929088640284729682766911943487780078125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 206665852649065846442473022914006904031456619945428904384929088640284729682766911943487780078125 + (975153739453944593158254636082577709092366245745037866513894452804750975046632599813167879392 : Int) * 3) * (206665852649065846442473022914006904031456619945428904384929088640284729682766911943487780078125 : Int) = (69863771289142560073982595607418212386244572894221339328156923999566327535968936580975761238767 : Int) * 3 * 206665852649065846442473022914006904031456619945428904384929088640284729682766911943487780078125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G009082P03LogY ^ 2) * q11EdgeS005G009082P03LogH2)) = N3.frac (69863771289142560073982595607418212386244572894221339328156923999566327535968936580975761238767) (206665852649065846442473022914006904031456619945428904384929088640284729682766911943487780078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (206665852649065846442473022914006904031456619945428904384929088640284729682766911943487780078125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (206665852649065846442473022914006904031456619945428904384929088640284729682766911943487780078125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (69863771289142560073982595607418212386244572894221339328156923999566327535968936580975761238767 : Int) * 206665852649065846442473022914006904031456619945428904384929088640284729682766911943487780078125 = (69863771289142560073982595607418212386244572894221339328156923999566327535968936580975761238767 : Int) * 206665852649065846442473022914006904031456619945428904384929088640284729682766911943487780078125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G009082P03LogY ^ 2) * q11EdgeS005G009082P03LogH2)) = q11EdgeS005G009082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G009082P03LogY ^ 2) 1 4 q11EdgeS005G009082P03LogH2 q11EdgeS005G009082P03LogH1 q11EdgeS005G009082P03LogH2_exact hBridge32
theorem q11EdgeS005G009082P03LogH0_exact : hsum (q11EdgeS005G009082P03LogY ^ 2) 0 6 = q11EdgeS005G009082P03LogH0 := by
  have hBridge1 : q11EdgeS005G009082P03LogY = N3.frac (-72669179573) (477086634315) := by simp only [q11EdgeS005G009082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (477086634315 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (477086634315 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (227611656642014535519225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-72669179573 : Int) * (-72669179573 : Int) * (227611656642014535519225 : Int) = (5280809659812920462329 : Int) * 477086634315 * 477086634315 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082P03LogY * q11EdgeS005G009082P03LogY) = N3.frac (5280809659812920462329) (227611656642014535519225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P03LogY ^ 2) = (q11EdgeS005G009082P03LogY * q11EdgeS005G009082P03LogY) := pow_two q11EdgeS005G009082P03LogY
  have hBridge8 : (q11EdgeS005G009082P03LogY ^ 2) = N3.frac (5280809659812920462329) (227611656642014535519225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082P03LogH0 = N3.frac (47408494371083010160310690742394870853393735796083398816513983431104770056406212938594383040561691759119742345337361468) (47039557092788345557987598410639993197306460159012184529988698223401028365237920533597567293664743883897128157939453125) := by simp only [q11EdgeS005G009082P03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G009082P03LogH1 = N3.frac (69863771289142560073982595607418212386244572894221339328156923999566327535968936580975761238767) (206665852649065846442473022914006904031456619945428904384929088640284729682766911943487780078125) := by simp only [q11EdgeS005G009082P03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (227611656642014535519225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (206665852649065846442473022914006904031456619945428904384929088640284729682766911943487780078125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (47039557092788345557987598410639993197306460159012184529988698223401028365237920533597567293664743883897128157939453125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5280809659812920462329 : Int) * (69863771289142560073982595607418212386244572894221339328156923999566327535968936580975761238767 : Int) * (47039557092788345557987598410639993197306460159012184529988698223401028365237920533597567293664743883897128157939453125 : Int) = (368937278294664602323092331754877656087275637071214286525285207703741691168292404996815746896947875222614187397908343 : Int) * 227611656642014535519225 * 206665852649065846442473022914006904031456619945428904384929088640284729682766911943487780078125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G009082P03LogY ^ 2) * q11EdgeS005G009082P03LogH1) = N3.frac (368937278294664602323092331754877656087275637071214286525285207703741691168292404996815746896947875222614187397908343) (47039557092788345557987598410639993197306460159012184529988698223401028365237920533597567293664743883897128157939453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (47039557092788345557987598410639993197306460159012184529988698223401028365237920533597567293664743883897128157939453125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (47039557092788345557987598410639993197306460159012184529988698223401028365237920533597567293664743883897128157939453125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 47039557092788345557987598410639993197306460159012184529988698223401028365237920533597567293664743883897128157939453125 + (368937278294664602323092331754877656087275637071214286525285207703741691168292404996815746896947875222614187397908343 : Int) * 1) * (47039557092788345557987598410639993197306460159012184529988698223401028365237920533597567293664743883897128157939453125 : Int) = (47408494371083010160310690742394870853393735796083398816513983431104770056406212938594383040561691759119742345337361468 : Int) * 1 * 47039557092788345557987598410639993197306460159012184529988698223401028365237920533597567293664743883897128157939453125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G009082P03LogY ^ 2) * q11EdgeS005G009082P03LogH1)) = N3.frac (47408494371083010160310690742394870853393735796083398816513983431104770056406212938594383040561691759119742345337361468) (47039557092788345557987598410639993197306460159012184529988698223401028365237920533597567293664743883897128157939453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (47039557092788345557987598410639993197306460159012184529988698223401028365237920533597567293664743883897128157939453125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (47039557092788345557987598410639993197306460159012184529988698223401028365237920533597567293664743883897128157939453125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (47408494371083010160310690742394870853393735796083398816513983431104770056406212938594383040561691759119742345337361468 : Int) * 47039557092788345557987598410639993197306460159012184529988698223401028365237920533597567293664743883897128157939453125 = (47408494371083010160310690742394870853393735796083398816513983431104770056406212938594383040561691759119742345337361468 : Int) * 47039557092788345557987598410639993197306460159012184529988698223401028365237920533597567293664743883897128157939453125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G009082P03LogY ^ 2) * q11EdgeS005G009082P03LogH1)) = q11EdgeS005G009082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G009082P03LogY ^ 2) 0 5 q11EdgeS005G009082P03LogH1 q11EdgeS005G009082P03LogH0 q11EdgeS005G009082P03LogH1_exact hBridge32
theorem q11EdgeS005G009082P03LogP0_exact : (q11EdgeS005G009082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G009082P03LogP0 := by
  have hBridge1 : q11EdgeS005G009082P03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G009082P03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G009082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G009082P03LogP1_exact : (q11EdgeS005G009082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G009082P03LogP1 := by
  have hBridge1 : q11EdgeS005G009082P03LogP1 = N3.frac (5280809659812920462329) (227611656642014535519225) := by simp only [q11EdgeS005G009082P03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082P03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G009082P03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082P03LogY = N3.frac (-72669179573) (477086634315) := by simp only [q11EdgeS005G009082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (477086634315 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (477086634315 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (227611656642014535519225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-72669179573 : Int) * (-72669179573 : Int) * (227611656642014535519225 : Int) = (5280809659812920462329 : Int) * 477086634315 * 477086634315 := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082P03LogY * q11EdgeS005G009082P03LogY) = N3.frac (5280809659812920462329) (227611656642014535519225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P03LogY ^ 2) = (q11EdgeS005G009082P03LogY * q11EdgeS005G009082P03LogY) := pow_two q11EdgeS005G009082P03LogY
  have hBridge10 : (q11EdgeS005G009082P03LogY ^ 2) = N3.frac (5280809659812920462329) (227611656642014535519225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (227611656642014535519225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (227611656642014535519225 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (5280809659812920462329 : Int) * (227611656642014535519225 : Int) = (5280809659812920462329 : Int) * 1 * 227611656642014535519225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082P03LogP0 * (q11EdgeS005G009082P03LogY ^ 2)) = N3.frac (5280809659812920462329) (227611656642014535519225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (227611656642014535519225 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (227611656642014535519225 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5280809659812920462329 : Int) * 227611656642014535519225 = (5280809659812920462329 : Int) * 227611656642014535519225 := by decide +kernel
  have hBridge19 : (q11EdgeS005G009082P03LogP0 * (q11EdgeS005G009082P03LogY ^ 2)) = q11EdgeS005G009082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P03LogY ^ 2) 0 q11EdgeS005G009082P03LogP0 q11EdgeS005G009082P03LogP1 q11EdgeS005G009082P03LogP0_exact hBridge19
theorem q11EdgeS005G009082P03LogP2_exact : (q11EdgeS005G009082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G009082P03LogP2 := by
  have hBridge1 : q11EdgeS005G009082P03LogP2 = N3.frac (27886950663173452740592297349695195108104241) (51807066239322319623385907991166219140344600625) := by simp only [q11EdgeS005G009082P03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082P03LogP1 = N3.frac (5280809659812920462329) (227611656642014535519225) := by simp only [q11EdgeS005G009082P03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082P03LogY = N3.frac (-72669179573) (477086634315) := by simp only [q11EdgeS005G009082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (477086634315 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (477086634315 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (227611656642014535519225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-72669179573 : Int) * (-72669179573 : Int) * (227611656642014535519225 : Int) = (5280809659812920462329 : Int) * 477086634315 * 477086634315 := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082P03LogY * q11EdgeS005G009082P03LogY) = N3.frac (5280809659812920462329) (227611656642014535519225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P03LogY ^ 2) = (q11EdgeS005G009082P03LogY * q11EdgeS005G009082P03LogY) := pow_two q11EdgeS005G009082P03LogY
  have hBridge10 : (q11EdgeS005G009082P03LogY ^ 2) = N3.frac (5280809659812920462329) (227611656642014535519225) := hBridge9.trans hBridge8
  have hInt11 : (227611656642014535519225 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (227611656642014535519225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (51807066239322319623385907991166219140344600625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5280809659812920462329 : Int) * (5280809659812920462329 : Int) * (51807066239322319623385907991166219140344600625 : Int) = (27886950663173452740592297349695195108104241 : Int) * 227611656642014535519225 * 227611656642014535519225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082P03LogP1 * (q11EdgeS005G009082P03LogY ^ 2)) = N3.frac (27886950663173452740592297349695195108104241) (51807066239322319623385907991166219140344600625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (51807066239322319623385907991166219140344600625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (51807066239322319623385907991166219140344600625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (27886950663173452740592297349695195108104241 : Int) * 51807066239322319623385907991166219140344600625 = (27886950663173452740592297349695195108104241 : Int) * 51807066239322319623385907991166219140344600625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G009082P03LogP1 * (q11EdgeS005G009082P03LogY ^ 2)) = q11EdgeS005G009082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P03LogY ^ 2) 1 q11EdgeS005G009082P03LogP1 q11EdgeS005G009082P03LogP2 q11EdgeS005G009082P03LogP1_exact hBridge19
theorem q11EdgeS005G009082P03LogP3_exact : (q11EdgeS005G009082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G009082P03LogP3 := by
  have hBridge1 : q11EdgeS005G009082P03LogP3 = N3.frac (147265678444812697650952801581472009499576884446173777728445637289) (11791892172494735055492404561174586760746643324724603643165509634515625) := by simp only [q11EdgeS005G009082P03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082P03LogP2 = N3.frac (27886950663173452740592297349695195108104241) (51807066239322319623385907991166219140344600625) := by simp only [q11EdgeS005G009082P03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082P03LogY = N3.frac (-72669179573) (477086634315) := by simp only [q11EdgeS005G009082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (477086634315 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (477086634315 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (227611656642014535519225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-72669179573 : Int) * (-72669179573 : Int) * (227611656642014535519225 : Int) = (5280809659812920462329 : Int) * 477086634315 * 477086634315 := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082P03LogY * q11EdgeS005G009082P03LogY) = N3.frac (5280809659812920462329) (227611656642014535519225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P03LogY ^ 2) = (q11EdgeS005G009082P03LogY * q11EdgeS005G009082P03LogY) := pow_two q11EdgeS005G009082P03LogY
  have hBridge10 : (q11EdgeS005G009082P03LogY ^ 2) = N3.frac (5280809659812920462329) (227611656642014535519225) := hBridge9.trans hBridge8
  have hInt11 : (51807066239322319623385907991166219140344600625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (227611656642014535519225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (11791892172494735055492404561174586760746643324724603643165509634515625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (27886950663173452740592297349695195108104241 : Int) * (5280809659812920462329 : Int) * (11791892172494735055492404561174586760746643324724603643165509634515625 : Int) = (147265678444812697650952801581472009499576884446173777728445637289 : Int) * 51807066239322319623385907991166219140344600625 * 227611656642014535519225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082P03LogP2 * (q11EdgeS005G009082P03LogY ^ 2)) = N3.frac (147265678444812697650952801581472009499576884446173777728445637289) (11791892172494735055492404561174586760746643324724603643165509634515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11791892172494735055492404561174586760746643324724603643165509634515625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (11791892172494735055492404561174586760746643324724603643165509634515625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (147265678444812697650952801581472009499576884446173777728445637289 : Int) * 11791892172494735055492404561174586760746643324724603643165509634515625 = (147265678444812697650952801581472009499576884446173777728445637289 : Int) * 11791892172494735055492404561174586760746643324724603643165509634515625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G009082P03LogP2 * (q11EdgeS005G009082P03LogY ^ 2)) = q11EdgeS005G009082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P03LogY ^ 2) 2 q11EdgeS005G009082P03LogP2 q11EdgeS005G009082P03LogP3 q11EdgeS005G009082P03LogP2_exact hBridge19
theorem q11EdgeS005G009082P03LogP4_exact : (q11EdgeS005G009082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G009082P03LogP4 := by
  have hBridge1 : q11EdgeS005G009082P03LogP4 = N3.frac (777682017290270275607549153030770106932473396119250071854759796958246285330516922186081) (2683972112325530473278870427454635117291644414875700056947131021302399086789180674590750390625) := by simp only [q11EdgeS005G009082P03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082P03LogP3 = N3.frac (147265678444812697650952801581472009499576884446173777728445637289) (11791892172494735055492404561174586760746643324724603643165509634515625) := by simp only [q11EdgeS005G009082P03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082P03LogY = N3.frac (-72669179573) (477086634315) := by simp only [q11EdgeS005G009082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (477086634315 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (477086634315 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (227611656642014535519225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-72669179573 : Int) * (-72669179573 : Int) * (227611656642014535519225 : Int) = (5280809659812920462329 : Int) * 477086634315 * 477086634315 := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082P03LogY * q11EdgeS005G009082P03LogY) = N3.frac (5280809659812920462329) (227611656642014535519225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P03LogY ^ 2) = (q11EdgeS005G009082P03LogY * q11EdgeS005G009082P03LogY) := pow_two q11EdgeS005G009082P03LogY
  have hBridge10 : (q11EdgeS005G009082P03LogY ^ 2) = N3.frac (5280809659812920462329) (227611656642014535519225) := hBridge9.trans hBridge8
  have hInt11 : (11791892172494735055492404561174586760746643324724603643165509634515625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (227611656642014535519225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2683972112325530473278870427454635117291644414875700056947131021302399086789180674590750390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (147265678444812697650952801581472009499576884446173777728445637289 : Int) * (5280809659812920462329 : Int) * (2683972112325530473278870427454635117291644414875700056947131021302399086789180674590750390625 : Int) = (777682017290270275607549153030770106932473396119250071854759796958246285330516922186081 : Int) * 11791892172494735055492404561174586760746643324724603643165509634515625 * 227611656642014535519225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082P03LogP3 * (q11EdgeS005G009082P03LogY ^ 2)) = N3.frac (777682017290270275607549153030770106932473396119250071854759796958246285330516922186081) (2683972112325530473278870427454635117291644414875700056947131021302399086789180674590750390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2683972112325530473278870427454635117291644414875700056947131021302399086789180674590750390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2683972112325530473278870427454635117291644414875700056947131021302399086789180674590750390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (777682017290270275607549153030770106932473396119250071854759796958246285330516922186081 : Int) * 2683972112325530473278870427454635117291644414875700056947131021302399086789180674590750390625 = (777682017290270275607549153030770106932473396119250071854759796958246285330516922186081 : Int) * 2683972112325530473278870427454635117291644414875700056947131021302399086789180674590750390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G009082P03LogP3 * (q11EdgeS005G009082P03LogY ^ 2)) = q11EdgeS005G009082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P03LogY ^ 2) 3 q11EdgeS005G009082P03LogP3 q11EdgeS005G009082P03LogP4 q11EdgeS005G009082P03LogP3_exact hBridge19
theorem q11EdgeS005G009082P03LogP5_exact : (q11EdgeS005G009082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G009082P03LogP5 := by
  have hBridge1 : q11EdgeS005G009082P03LogP5 = N3.frac (4106790709169257903189493544882415013741834377877527936443813103730923607956803508323138607112446083888642649) (610903338867381111142696083255064846718265716350807591298554522381831537210882084851916458359282388102560105947265625) := by simp only [q11EdgeS005G009082P03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082P03LogP4 = N3.frac (777682017290270275607549153030770106932473396119250071854759796958246285330516922186081) (2683972112325530473278870427454635117291644414875700056947131021302399086789180674590750390625) := by simp only [q11EdgeS005G009082P03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082P03LogY = N3.frac (-72669179573) (477086634315) := by simp only [q11EdgeS005G009082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (477086634315 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (477086634315 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (227611656642014535519225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-72669179573 : Int) * (-72669179573 : Int) * (227611656642014535519225 : Int) = (5280809659812920462329 : Int) * 477086634315 * 477086634315 := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082P03LogY * q11EdgeS005G009082P03LogY) = N3.frac (5280809659812920462329) (227611656642014535519225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P03LogY ^ 2) = (q11EdgeS005G009082P03LogY * q11EdgeS005G009082P03LogY) := pow_two q11EdgeS005G009082P03LogY
  have hBridge10 : (q11EdgeS005G009082P03LogY ^ 2) = N3.frac (5280809659812920462329) (227611656642014535519225) := hBridge9.trans hBridge8
  have hInt11 : (2683972112325530473278870427454635117291644414875700056947131021302399086789180674590750390625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (227611656642014535519225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (610903338867381111142696083255064846718265716350807591298554522381831537210882084851916458359282388102560105947265625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (777682017290270275607549153030770106932473396119250071854759796958246285330516922186081 : Int) * (5280809659812920462329 : Int) * (610903338867381111142696083255064846718265716350807591298554522381831537210882084851916458359282388102560105947265625 : Int) = (4106790709169257903189493544882415013741834377877527936443813103730923607956803508323138607112446083888642649 : Int) * 2683972112325530473278870427454635117291644414875700056947131021302399086789180674590750390625 * 227611656642014535519225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082P03LogP4 * (q11EdgeS005G009082P03LogY ^ 2)) = N3.frac (4106790709169257903189493544882415013741834377877527936443813103730923607956803508323138607112446083888642649) (610903338867381111142696083255064846718265716350807591298554522381831537210882084851916458359282388102560105947265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (610903338867381111142696083255064846718265716350807591298554522381831537210882084851916458359282388102560105947265625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (610903338867381111142696083255064846718265716350807591298554522381831537210882084851916458359282388102560105947265625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4106790709169257903189493544882415013741834377877527936443813103730923607956803508323138607112446083888642649 : Int) * 610903338867381111142696083255064846718265716350807591298554522381831537210882084851916458359282388102560105947265625 = (4106790709169257903189493544882415013741834377877527936443813103730923607956803508323138607112446083888642649 : Int) * 610903338867381111142696083255064846718265716350807591298554522381831537210882084851916458359282388102560105947265625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G009082P03LogP4 * (q11EdgeS005G009082P03LogY ^ 2)) = q11EdgeS005G009082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P03LogY ^ 2) 4 q11EdgeS005G009082P03LogP4 q11EdgeS005G009082P03LogP5 q11EdgeS005G009082P03LogP4_exact hBridge19
theorem q11EdgeS005G009082P03LogP6_exact : (q11EdgeS005G009082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G009082P03LogP6 := by
  have hBridge1 : q11EdgeS005G009082P03LogP6 = N3.frac (21687180047810971203011479333307847440015670639986968336527572448806548202306028075712342700682266414938067139443387591377347269521) (139048721007742602440394504675876482119318742935418277719532334419877339948705131248363358415165246707276271977145634269961245766328369140625) := by simp only [q11EdgeS005G009082P03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082P03LogP5 = N3.frac (4106790709169257903189493544882415013741834377877527936443813103730923607956803508323138607112446083888642649) (610903338867381111142696083255064846718265716350807591298554522381831537210882084851916458359282388102560105947265625) := by simp only [q11EdgeS005G009082P03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082P03LogY = N3.frac (-72669179573) (477086634315) := by simp only [q11EdgeS005G009082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (477086634315 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (477086634315 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (227611656642014535519225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-72669179573 : Int) * (-72669179573 : Int) * (227611656642014535519225 : Int) = (5280809659812920462329 : Int) * 477086634315 * 477086634315 := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082P03LogY * q11EdgeS005G009082P03LogY) = N3.frac (5280809659812920462329) (227611656642014535519225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P03LogY ^ 2) = (q11EdgeS005G009082P03LogY * q11EdgeS005G009082P03LogY) := pow_two q11EdgeS005G009082P03LogY
  have hBridge10 : (q11EdgeS005G009082P03LogY ^ 2) = N3.frac (5280809659812920462329) (227611656642014535519225) := hBridge9.trans hBridge8
  have hInt11 : (610903338867381111142696083255064846718265716350807591298554522381831537210882084851916458359282388102560105947265625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (227611656642014535519225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (139048721007742602440394504675876482119318742935418277719532334419877339948705131248363358415165246707276271977145634269961245766328369140625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4106790709169257903189493544882415013741834377877527936443813103730923607956803508323138607112446083888642649 : Int) * (5280809659812920462329 : Int) * (139048721007742602440394504675876482119318742935418277719532334419877339948705131248363358415165246707276271977145634269961245766328369140625 : Int) = (21687180047810971203011479333307847440015670639986968336527572448806548202306028075712342700682266414938067139443387591377347269521 : Int) * 610903338867381111142696083255064846718265716350807591298554522381831537210882084851916458359282388102560105947265625 * 227611656642014535519225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082P03LogP5 * (q11EdgeS005G009082P03LogY ^ 2)) = N3.frac (21687180047810971203011479333307847440015670639986968336527572448806548202306028075712342700682266414938067139443387591377347269521) (139048721007742602440394504675876482119318742935418277719532334419877339948705131248363358415165246707276271977145634269961245766328369140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (139048721007742602440394504675876482119318742935418277719532334419877339948705131248363358415165246707276271977145634269961245766328369140625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (139048721007742602440394504675876482119318742935418277719532334419877339948705131248363358415165246707276271977145634269961245766328369140625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (21687180047810971203011479333307847440015670639986968336527572448806548202306028075712342700682266414938067139443387591377347269521 : Int) * 139048721007742602440394504675876482119318742935418277719532334419877339948705131248363358415165246707276271977145634269961245766328369140625 = (21687180047810971203011479333307847440015670639986968336527572448806548202306028075712342700682266414938067139443387591377347269521 : Int) * 139048721007742602440394504675876482119318742935418277719532334419877339948705131248363358415165246707276271977145634269961245766328369140625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G009082P03LogP5 * (q11EdgeS005G009082P03LogY ^ 2)) = q11EdgeS005G009082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P03LogY ^ 2) 5 q11EdgeS005G009082P03LogP5 q11EdgeS005G009082P03LogP6 q11EdgeS005G009082P03LogP5_exact hBridge19
def q11EdgeS005G009082P03LogPositive : QI := ⟨((424544115713 : Rat) / 1099511627776), ((424544115823 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G009082P03LogPositive_exact : logPos q11EdgeS005G009082P03LogArgument q11EdgeS005G009082P03LogK = q11EdgeS005G009082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G009082P03LogArgument q11EdgeS005G009082P03LogK q11EdgeS005G009082P03LogDown q11EdgeS005G009082P03LogUp q11EdgeS005G009082P03LogY q11EdgeS005G009082P03LogH0 q11EdgeS005G009082P03LogP6 q11EdgeS005G009082P03LogPositive
    q11EdgeS005G009082P03LogDown_exact q11EdgeS005G009082P03LogUp_exact q11EdgeS005G009082P03LogY_exact q11EdgeS005G009082P03LogH0_exact q11EdgeS005G009082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G009082P03LogDown = N3.frac (202208727371) (274877906944) := by simp only [q11EdgeS005G009082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G009082P03LogUp = N3.frac (808834909485) (1099511627776) := by simp only [q11EdgeS005G009082P03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G009082P03LogY = N3.frac (-72669179573) (477086634315) := by simp only [q11EdgeS005G009082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G009082P03LogH0 = N3.frac (47408494371083010160310690742394870853393735796083398816513983431104770056406212938594383040561691759119742345337361468) (47039557092788345557987598410639993197306460159012184529988698223401028365237920533597567293664743883897128157939453125) := by simp only [q11EdgeS005G009082P03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G009082P03LogP6 = N3.frac (21687180047810971203011479333307847440015670639986968336527572448806548202306028075712342700682266414938067139443387591377347269521) (139048721007742602440394504675876482119318742935418277719532334419877339948705131248363358415165246707276271977145634269961245766328369140625) := by simp only [q11EdgeS005G009082P03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 274877906944 < (202208727371 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G009082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (477086634315 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-72669179573 : Int) * 1 < (0 : Int) * 477086634315 := by decide +kernel
  have hBridge16 : q11EdgeS005G009082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G009082P03LogY) = N3.frac (72669179573) (477086634315) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-72669179573) (477086634315))
  have hInt18 : (477086634315 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (47039557092788345557987598410639993197306460159012184529988698223401028365237920533597567293664743883897128157939453125 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (22441943973066677940917483990242077639637434800869762832488018220390616595281206051583492258806235881544961998565549436957958984375 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-72669179573 : Int) * (47408494371083010160310690742394870853393735796083398816513983431104770056406212938594383040561691759119742345337361468 : Int) * (22441943973066677940917483990242077639637434800869762832488018220390616595281206051583492258806235881544961998565549436957958984375 : Int) = (-3445136390737790963829001103030761554119413143038902618681430339820499209005856427067591243383723321228146816902812899784102893164 : Int) * 477086634315 * 47039557092788345557987598410639993197306460159012184529988698223401028365237920533597567293664743883897128157939453125 := by decide +kernel
  have hBridge22 : (q11EdgeS005G009082P03LogY * q11EdgeS005G009082P03LogH0) = N3.frac (-3445136390737790963829001103030761554119413143038902618681430339820499209005856427067591243383723321228146816902812899784102893164) (22441943973066677940917483990242077639637434800869762832488018220390616595281206051583492258806235881544961998565549436957958984375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (22441943973066677940917483990242077639637434800869762832488018220390616595281206051583492258806235881544961998565549436957958984375 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (22441943973066677940917483990242077639637434800869762832488018220390616595281206051583492258806235881544961998565549436957958984375 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-3445136390737790963829001103030761554119413143038902618681430339820499209005856427067591243383723321228146816902812899784102893164 : Int) * (22441943973066677940917483990242077639637434800869762832488018220390616595281206051583492258806235881544961998565549436957958984375 : Int) = (-6890272781475581927658002206061523108238826286077805237362860679640998418011712854135182486767446642456293633805625799568205786328 : Int) * 1 * 22441943973066677940917483990242077639637434800869762832488018220390616595281206051583492258806235881544961998565549436957958984375 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G009082P03LogY * q11EdgeS005G009082P03LogH0)) = N3.frac (-6890272781475581927658002206061523108238826286077805237362860679640998418011712854135182486767446642456293633805625799568205786328) (22441943973066677940917483990242077639637434800869762832488018220390616595281206051583492258806235881544961998565549436957958984375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (477086634315 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (139048721007742602440394504675876482119318742935418277719532334419877339948705131248363358415165246707276271977145634269961245766328369140625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (66338286311389353254126919636635440826968057307755389523945634964194308151262825809652009018461220006131072618436961254451732848142144588403690185546875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (72669179573 : Int) * (21687180047810971203011479333307847440015670639986968336527572448806548202306028075712342700682266414938067139443387591377347269521 : Int) * (66338286311389353254126919636635440826968057307755389523945634964194308151262825809652009018461220006131072618436961254451732848142144588403690185546875 : Int) = (1575989581326358191911173030052526285708587115671236836426987257548090400851657086934319871608395407723761330629741964145240395133202778694533 : Int) * 477086634315 * 139048721007742602440394504675876482119318742935418277719532334419877339948705131248363358415165246707276271977145634269961245766328369140625 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G009082P03LogY) * q11EdgeS005G009082P03LogP6) = N3.frac (1575989581326358191911173030052526285708587115671236836426987257548090400851657086934319871608395407723761330629741964145240395133202778694533) (66338286311389353254126919636635440826968057307755389523945634964194308151262825809652009018461220006131072618436961254451732848142144588403690185546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (477086634315 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (477086634315 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (227611656642014535519225 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-72669179573 : Int) * (-72669179573 : Int) * (227611656642014535519225 : Int) = (5280809659812920462329 : Int) * 477086634315 * 477086634315 := by decide +kernel
  have hBridge37 : (q11EdgeS005G009082P03LogY * q11EdgeS005G009082P03LogY) = N3.frac (5280809659812920462329) (227611656642014535519225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G009082P03LogY ^ 2) = (q11EdgeS005G009082P03LogY * q11EdgeS005G009082P03LogY) := pow_two q11EdgeS005G009082P03LogY
  have hBridge39 : (q11EdgeS005G009082P03LogY ^ 2) = N3.frac (5280809659812920462329) (227611656642014535519225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (227611656642014535519225 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (227611656642014535519225 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 227611656642014535519225 - (5280809659812920462329 : Int) * 1) * (227611656642014535519225 : Int) = (222330846982201615056896 : Int) * 1 * 227611656642014535519225 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G009082P03LogY ^ 2)) = N3.frac (222330846982201615056896) (227611656642014535519225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (66338286311389353254126919636635440826968057307755389523945634964194308151262825809652009018461220006131072618436961254451732848142144588403690185546875 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (227611656642014535519225 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (64799174174792588784106320159579297811651014029393579631463809415192886083439454347366544913675847754153563878706225449282846566782182254182400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (222330846982201615056896 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1575989581326358191911173030052526285708587115671236836426987257548090400851657086934319871608395407723761330629741964145240395133202778694533 : Int) * 227611656642014535519225 * (64799174174792588784106320159579297811651014029393579631463809415192886083439454347366544913675847754153563878706225449282846566782182254182400000000000 : Int) = (1575989581326358191911173030052526285708587115671236836426987257548090400851657086934319871608395407723761330629741964145240395133202778694533 : Int) * 66338286311389353254126919636635440826968057307755389523945634964194308151262825809652009018461220006131072618436961254451732848142144588403690185546875 * (222330846982201615056896 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G009082P03LogY) * q11EdgeS005G009082P03LogP6) / ((1 : Rat) - (q11EdgeS005G009082P03LogY ^ 2))) = N3.frac (1575989581326358191911173030052526285708587115671236836426987257548090400851657086934319871608395407723761330629741964145240395133202778694533) (64799174174792588784106320159579297811651014029393579631463809415192886083439454347366544913675847754153563878706225449282846566782182254182400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (64799174174792588784106320159579297811651014029393579631463809415192886083439454347366544913675847754153563878706225449282846566782182254182400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (32399587087396294392053160079789648905825507014696789815731904707596443041719727173683272456837923877076781939353112724641423283391091127091200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (1575989581326358191911173030052526285708587115671236836426987257548090400851657086934319871608395407723761330629741964145240395133202778694533 : Int) * (32399587087396294392053160079789648905825507014696789815731904707596443041719727173683272456837923877076781939353112724641423283391091127091200000000000 : Int) = (1575989581326358191911173030052526285708587115671236836426987257548090400851657086934319871608395407723761330629741964145240395133202778694533 : Int) * 1 * 64799174174792588784106320159579297811651014029393579631463809415192886083439454347366544913675847754153563878706225449282846566782182254182400000000000 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G009082P03LogY) * q11EdgeS005G009082P03LogP6) / ((1 : Rat) - (q11EdgeS005G009082P03LogY ^ 2)))) = N3.frac (1575989581326358191911173030052526285708587115671236836426987257548090400851657086934319871608395407723761330629741964145240395133202778694533) (32399587087396294392053160079789648905825507014696789815731904707596443041719727173683272456837923877076781939353112724641423283391091127091200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G009082P03LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G009082P03LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G009082P03LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G009082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((808834909485 : Int) * 274877906944 - (202208727371 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge71 : (q11EdgeS005G009082P03LogUp - q11EdgeS005G009082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (808834909484 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (202208727371 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 274877906944 * (808834909484 : Int) = (1 : Int) * 1099511627776 * (202208727371 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G009082P03LogUp - q11EdgeS005G009082P03LogDown) / q11EdgeS005G009082P03LogDown) = N3.frac (1) (808834909484) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (22441943973066677940917483990242077639637434800869762832488018220390616595281206051583492258806235881544961998565549436957958984375 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (32399587087396294392053160079789648905825507014696789815731904707596443041719727173683272456837923877076781939353112724641423283391091127091200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (10182727370324549666073850310791032513259445061761848227801455765244596384540485683157599915006204647081274323796692570601590174780057211371520000000000 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-6890272781475581927658002206061523108238826286077805237362860679640998418011712854135182486767446642456293633805625799568205786328 : Int) * 32399587087396294392053160079789648905825507014696789815731904707596443041719727173683272456837923877076781939353112724641423283391091127091200000000000 - (1575989581326358191911173030052526285708587115671236836426987257548090400851657086934319871608395407723761330629741964145240395133202778694533 : Int) * 22441943973066677940917483990242077639637434800869762832488018220390616595281206051583492258806235881544961998565549436957958984375) * (10182727370324549666073850310791032513259445061761848227801455765244596384540485683157599915006204647081274323796692570601590174780057211371520000000000 : Int) = (-3126367721809344302021757557720781737050198665342674038195744238490647141983663808392874718927154201788648446595710299391231487072100828192759967465053 : Int) * 22441943973066677940917483990242077639637434800869762832488018220390616595281206051583492258806235881544961998565549436957958984375 * 32399587087396294392053160079789648905825507014696789815731904707596443041719727173683272456837923877076781939353112724641423283391091127091200000000000 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G009082P03LogY * q11EdgeS005G009082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G009082P03LogY) * q11EdgeS005G009082P03LogP6) / ((1 : Rat) - (q11EdgeS005G009082P03LogY ^ 2))))) = N3.frac (-3126367721809344302021757557720781737050198665342674038195744238490647141983663808392874718927154201788648446595710299391231487072100828192759967465053) (10182727370324549666073850310791032513259445061761848227801455765244596384540485683157599915006204647081274323796692570601590174780057211371520000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G009082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (10182727370324549666073850310791032513259445061761848227801455765244596384540485683157599915006204647081274323796692570601590174780057211371520000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (497203484879128401663762222206593384436496340906340245498117957287333807838890902497929683349912336283265347841635379423905770252932481024000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-3126367721809344302021757557720781737050198665342674038195744238490647141983663808392874718927154201788648446595710299391231487072100828192759967465053 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 10182727370324549666073850310791032513259445061761848227801455765244596384540485683157599915006204647081274323796692570601590174780057211371520000000000) * (497203484879128401663762222206593384436496340906340245498117957287333807838890902497929683349912336283265347841635379423905770252932481024000000000000000000000 : Int) = (191980519792075361907842195479836531184195537219162305312440586238548149526938158005224166452479352628021203336675853829746489928668724431519496972213619987383 : Int) * 10182727370324549666073850310791032513259445061761848227801455765244596384540485683157599915006204647081274323796692570601590174780057211371520000000000 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G009082P03LogY * q11EdgeS005G009082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G009082P03LogY) * q11EdgeS005G009082P03LogP6) / ((1 : Rat) - (q11EdgeS005G009082P03LogY ^ 2))))) + ((q11EdgeS005G009082P03LogK : Rat) * L2.lo)) = N3.frac (191980519792075361907842195479836531184195537219162305312440586238548149526938158005224166452479352628021203336675853829746489928668724431519496972213619987383) (497203484879128401663762222206593384436496340906340245498117957287333807838890902497929683349912336283265347841635379423905770252932481024000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (22441943973066677940917483990242077639637434800869762832488018220390616595281206051583492258806235881544961998565549436957958984375 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (32399587087396294392053160079789648905825507014696789815731904707596443041719727173683272456837923877076781939353112724641423283391091127091200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (118798485987119746104194920292562045988026859053888229324350317261186957819638999636838665675072387549281533777628079990351885372434000799334400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-6890272781475581927658002206061523108238826286077805237362860679640998418011712854135182486767446642456293633805625799568205786328 : Int) * 32399587087396294392053160079789648905825507014696789815731904707596443041719727173683272456837923877076781939353112724641423283391091127091200000000000 + (1575989581326358191911173030052526285708587115671236836426987257548090400851657086934319871608395407723761330629741964145240395133202778694533 : Int) * 22441943973066677940917483990242077639637434800869762832488018220390616595281206051583492258806235881544961998565549436957958984375) * (118798485987119746104194920292562045988026859053888229324350317261186957819638999636838665675072387549281533777628079990351885372434000799334400000000000 : Int) = (-36474290076218426593860544766060518045200458333801558264027945981926310101123414825004719749965119962405998886975703734946259612109413431272045909999043 : Int) * 22441943973066677940917483990242077639637434800869762832488018220390616595281206051583492258806235881544961998565549436957958984375 * 32399587087396294392053160079789648905825507014696789815731904707596443041719727173683272456837923877076781939353112724641423283391091127091200000000000 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G009082P03LogY * q11EdgeS005G009082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G009082P03LogY) * q11EdgeS005G009082P03LogP6) / ((1 : Rat) - (q11EdgeS005G009082P03LogY ^ 2))))) = N3.frac (-36474290076218426593860544766060518045200458333801558264027945981926310101123414825004719749965119962405998886975703734946259612109413431272045909999043) (118798485987119746104194920292562045988026859053888229324350317261186957819638999636838665675072387549281533777628079990351885372434000799334400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (118798485987119746104194920292562045988026859053888229324350317261186957819638999636838665675072387549281533777628079990351885372434000799334400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (808834909484 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (118798485987119746104194920292562045988026859053888229324350317261186957819638999636838665675072387549281533777628079990351885372434000799334400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-36474290076218426593860544766060518045200458333801558264027945981926310101123414825004719749965119962405998886975703734946259612109413431272045909999043 : Int) * 808834909484 + (1 : Int) * 118798485987119746104194920292562045988026859053888229324350317261186957819638999636838665675072387549281533777628079990351885372434000799334400000000000) * (118798485987119746104194920292562045988026859053888229324350317261186957819638999636838665675072387549281533777628079990351885372434000799334400000000000 : Int) = (-36474290076071550532263614196028357719146830438052475360001937747685072212257236053771184286475613846954506390042983976108313960689976254030445909999043 : Int) * 118798485987119746104194920292562045988026859053888229324350317261186957819638999636838665675072387549281533777628079990351885372434000799334400000000000 * 808834909484 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G009082P03LogY * q11EdgeS005G009082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G009082P03LogY) * q11EdgeS005G009082P03LogP6) / ((1 : Rat) - (q11EdgeS005G009082P03LogY ^ 2))))) + ((q11EdgeS005G009082P03LogUp - q11EdgeS005G009082P03LogDown) / q11EdgeS005G009082P03LogDown)) = N3.frac (-36474290076071550532263614196028357719146830438052475360001937747685072212257236053771184286475613846954506390042983976108313960689976254030445909999043) (118798485987119746104194920292562045988026859053888229324350317261186957819638999636838665675072387549281533777628079990351885372434000799334400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G009082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (118798485987119746104194920292562045988026859053888229324350317261186957819638999636838665675072387549281533777628079990351885372434000799334400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (1160141464717966270548778518482051230351824795448127239495608567003778884957412105828502594483128784660952478297149218655780130590175789056000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-36474290076071550532263614196028357719146830438052475360001937747685072212257236053771184286475613846954506390042983976108313960689976254030445909999043 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 118798485987119746104194920292562045988026859053888229324350317261186957819638999636838665675072387549281533777628079990351885372434000799334400000000000) * (1160141464717966270548778518482051230351824795448127239495608567003778884957412105828502594483128784660952478297149218655780130590175789056000000000000000000000 : Int) = (447954546295807351529519378613445548276238306681020155738172942373276079432092603328012062791730704701872692088135995241465783683776777790167617894139813832533 : Int) * 118798485987119746104194920292562045988026859053888229324350317261186957819638999636838665675072387549281533777628079990351885372434000799334400000000000 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G009082P03LogY * q11EdgeS005G009082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G009082P03LogY) * q11EdgeS005G009082P03LogP6) / ((1 : Rat) - (q11EdgeS005G009082P03LogY ^ 2))))) + ((q11EdgeS005G009082P03LogUp - q11EdgeS005G009082P03LogDown) / q11EdgeS005G009082P03LogDown)) + ((q11EdgeS005G009082P03LogK : Rat) * L2.hi)) = N3.frac (447954546295807351529519378613445548276238306681020155738172942373276079432092603328012062791730704701872692088135995241465783683776777790167617894139813832533) (1160141464717966270548778518482051230351824795448127239495608567003778884957412105828502594483128784660952478297149218655780130590175789056000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (497203484879128401663762222206593384436496340906340245498117957287333807838890902497929683349912336283265347841635379423905770252932481024000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (424544115713 : Int) * 497203484879128401663762222206593384436496340906340245498117957287333807838890902497929683349912336283265347841635379423905770252932481024000000000000000000000 ≤ (191980519792075361907842195479836531184195537219162305312440586238548149526938158005224166452479352628021203336675853829746489928668724431519496972213619987383 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (191980519792075361907842195479836531184195537219162305312440586238548149526938158005224166452479352628021203336675853829746489928668724431519496972213619987383 : Int) * 1099511627776 < ((424544115713 : Int)+1) * 497203484879128401663762222206593384436496340906340245498117957287333807838890902497929683349912336283265347841635379423905770252932481024000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G009082P03LogY * q11EdgeS005G009082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G009082P03LogY) * q11EdgeS005G009082P03LogP6) / ((1 : Rat) - (q11EdgeS005G009082P03LogY ^ 2))))) + ((q11EdgeS005G009082P03LogK : Rat) * L2.lo))) = N3.frac (424544115713) 1099511627776 := root129_rdn_cert (424544115713 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1160141464717966270548778518482051230351824795448127239495608567003778884957412105828502594483128784660952478297149218655780130590175789056000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((424544115823 : Int)-1) * 1160141464717966270548778518482051230351824795448127239495608567003778884957412105828502594483128784660952478297149218655780130590175789056000000000000000000000 < (447954546295807351529519378613445548276238306681020155738172942373276079432092603328012062791730704701872692088135995241465783683776777790167617894139813832533 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (447954546295807351529519378613445548276238306681020155738172942373276079432092603328012062791730704701872692088135995241465783683776777790167617894139813832533 : Int) * 1099511627776 ≤ (424544115823 : Int) * 1160141464717966270548778518482051230351824795448127239495608567003778884957412105828502594483128784660952478297149218655780130590175789056000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G009082P03LogY * q11EdgeS005G009082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G009082P03LogY) * q11EdgeS005G009082P03LogP6) / ((1 : Rat) - (q11EdgeS005G009082P03LogY ^ 2))))) + ((q11EdgeS005G009082P03LogUp - q11EdgeS005G009082P03LogDown) / q11EdgeS005G009082P03LogDown)) + ((q11EdgeS005G009082P03LogK : Rat) * L2.hi))) = N3.frac (424544115823) 1099511627776 := root129_rup_cert (424544115823 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G009082P03LogPositive.lo = N3.frac (424544115713) (1099511627776) := by simp only [q11EdgeS005G009082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G009082P03LogPositive.hi = N3.frac (424544115823) (1099511627776) := by simp only [q11EdgeS005G009082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (424544115713 : Int) * 1099511627776 = (424544115713 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G009082P03LogY * q11EdgeS005G009082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G009082P03LogY) * q11EdgeS005G009082P03LogP6) / ((1 : Rat) - (q11EdgeS005G009082P03LogY ^ 2))))) + ((q11EdgeS005G009082P03LogK : Rat) * L2.lo))) = q11EdgeS005G009082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (424544115823 : Int) * 1099511627776 = (424544115823 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G009082P03LogY * q11EdgeS005G009082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G009082P03LogY) * q11EdgeS005G009082P03LogP6) / ((1 : Rat) - (q11EdgeS005G009082P03LogY ^ 2))))) + ((q11EdgeS005G009082P03LogUp - q11EdgeS005G009082P03LogDown) / q11EdgeS005G009082P03LogDown)) + ((q11EdgeS005G009082P03LogK : Rat) * L2.hi))) = q11EdgeS005G009082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G009082P03LogValue : QI := ⟨((424544115713 : Rat) / 1099511627776), ((424544115823 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G009082P03LogValue_exact : logI q11EdgeS005G009082P03LogArgument = q11EdgeS005G009082P03LogValue := by
  refine q11LogI082_exact q11EdgeS005G009082P03LogArgument q11EdgeS005G009082P03LogK q11EdgeS005G009082P03LogPositive q11EdgeS005G009082P03LogValue q11EdgeS005G009082P03LogK_exact q11EdgeS005G009082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G009082P03LogArgument = N3.frac (2615651069484555397794433423481971682481) (1777828040913696797049212598306751562500) := by simp only [q11EdgeS005G009082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1777828040913696797049212598306751562500 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1777828040913696797049212598306751562500 < (2615651069484555397794433423481971682481 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G009082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G009082P03LogPositive.lo = N3.frac (424544115713) (1099511627776) := by simp only [q11EdgeS005G009082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G009082P03LogPositive.hi = N3.frac (424544115823) (1099511627776) := by simp only [q11EdgeS005G009082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G009082P03LogValue.lo = N3.frac (424544115713) (1099511627776) := by simp only [q11EdgeS005G009082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G009082P03LogValue.hi = N3.frac (424544115823) (1099511627776) := by simp only [q11EdgeS005G009082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (424544115713 : Int) * 1099511627776 = (424544115713 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G009082P03LogPositive.lo = q11EdgeS005G009082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (424544115823 : Int) * 1099511627776 = (424544115823 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G009082P03LogPositive.hi = q11EdgeS005G009082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G009082P03AtanMagnitude : Rat := ((5749276600589071853 : Rat) / 16049103251562500000)
def q11EdgeS005G009082P03AtanReduced : Rat := ((5749276600589071853 : Rat) / 16049103251562500000)
def q11EdgeS005G009082P03AtanRatio : Rat := ((6948003150793787412 : Rat) / 69945689606839071853)
def q11EdgeS005G009082P03AtanDown : Rat := ((109219171289 : Rat) / 1099511627776)
def q11EdgeS005G009082P03AtanUp : Rat := ((54609585645 : Rat) / 549755813888)
def q11EdgeS005G009082P03AtanIndex : Nat := 1
theorem q11EdgeS005G009082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G009082P03AtanArgument = q11EdgeS005G009082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS005G009082P03AtanArgument = N3.frac (5749276600589071853) (16049103251562500000) := by simp only [q11EdgeS005G009082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (16049103251562500000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 16049103251562500000 ≤ (5749276600589071853 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G009082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G009082P03AtanMagnitude = N3.frac (5749276600589071853) (16049103251562500000) := by simp only [q11EdgeS005G009082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (16049103251562500000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (16049103251562500000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (5749276600589071853 : Int) * 16049103251562500000 = (5749276600589071853 : Int) * 16049103251562500000 := by decide +kernel
  have hBridge11 : q11EdgeS005G009082P03AtanArgument = q11EdgeS005G009082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G009082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS005G009082P03AtanMagnitude = q11EdgeS005G009082P03AtanReduced := by
  have hBridge1 : q11EdgeS005G009082P03AtanMagnitude = N3.frac (5749276600589071853) (16049103251562500000) := by simp only [q11EdgeS005G009082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (16049103251562500000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (5749276600589071853 : Int) * 1 ≤ (1 : Int) * 16049103251562500000 := by decide +kernel
  have hBridge6 : q11EdgeS005G009082P03AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G009082P03AtanReduced = N3.frac (5749276600589071853) (16049103251562500000) := by simp only [q11EdgeS005G009082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (16049103251562500000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (16049103251562500000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (5749276600589071853 : Int) * 16049103251562500000 = (5749276600589071853 : Int) * 16049103251562500000 := by decide +kernel
  have hBridge11 : q11EdgeS005G009082P03AtanMagnitude = q11EdgeS005G009082P03AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G009082P03AtanIndex_exact : atIdx q11EdgeS005G009082P03AtanReduced = q11EdgeS005G009082P03AtanIndex := by
  have hBridge1 : q11EdgeS005G009082P03AtanReduced = N3.frac (5749276600589071853) (16049103251562500000) := by simp only [q11EdgeS005G009082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (16049103251562500000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 16049103251562500000 ≤ (5749276600589071853 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G009082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (16049103251562500000 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (5749276600589071853 : Int) * 8 < (3 : Int) * 16049103251562500000 := by decide +kernel
  have hBridge25 : q11EdgeS005G009082P03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G009082P03AtanIndex]
theorem q11EdgeS005G009082P03AtanRatio_exact : (q11EdgeS005G009082P03AtanReduced - (q11EdgeS005G009082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS005G009082P03AtanReduced * ((q11EdgeS005G009082P03AtanIndex : Rat) / 4)) = q11EdgeS005G009082P03AtanRatio := by
  have hBridge1 : q11EdgeS005G009082P03AtanReduced = N3.frac (5749276600589071853) (16049103251562500000) := by simp only [q11EdgeS005G009082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G009082P03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G009082P03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G009082P03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G009082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (16049103251562500000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (16049103251562500000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((5749276600589071853 : Int) * 4 - (1 : Int) * 16049103251562500000) * (16049103251562500000 : Int) = (1737000787698446853 : Int) * 16049103251562500000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G009082P03AtanReduced - ((q11EdgeS005G009082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (1737000787698446853) (16049103251562500000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (16049103251562500000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (64196413006250000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5749276600589071853 : Int) * (1 : Int) * (64196413006250000000 : Int) = (5749276600589071853 : Int) * 16049103251562500000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G009082P03AtanReduced * ((q11EdgeS005G009082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (5749276600589071853) (64196413006250000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (64196413006250000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (64196413006250000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 64196413006250000000 + (5749276600589071853 : Int) * 1) * (64196413006250000000 : Int) = (69945689606839071853 : Int) * 1 * 64196413006250000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G009082P03AtanReduced * ((q11EdgeS005G009082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (69945689606839071853) (64196413006250000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (16049103251562500000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (64196413006250000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (69945689606839071853 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (69945689606839071853 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1737000787698446853 : Int) * 64196413006250000000 * (69945689606839071853 : Int) = (6948003150793787412 : Int) * 16049103251562500000 * (69945689606839071853 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G009082P03AtanReduced - ((q11EdgeS005G009082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G009082P03AtanReduced * ((q11EdgeS005G009082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (6948003150793787412) (69945689606839071853) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G009082P03AtanRatio = N3.frac (6948003150793787412) (69945689606839071853) := by simp only [q11EdgeS005G009082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (69945689606839071853 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (69945689606839071853 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (6948003150793787412 : Int) * 69945689606839071853 = (6948003150793787412 : Int) * 69945689606839071853 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G009082P03AtanReduced - ((q11EdgeS005G009082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G009082P03AtanReduced * ((q11EdgeS005G009082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G009082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G009082P03AtanDown_exact : rdn q11EdgeS005G009082P03AtanRatio = q11EdgeS005G009082P03AtanDown := by
  have hBridge1 : q11EdgeS005G009082P03AtanRatio = N3.frac (6948003150793787412) (69945689606839071853) := by simp only [q11EdgeS005G009082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (69945689606839071853 : Nat) := by decide +kernel
  have hInt3 : (109219171289 : Int) * 69945689606839071853 ≤ (6948003150793787412 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (6948003150793787412 : Int) * 1099511627776 < ((109219171289 : Int)+1) * 69945689606839071853 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G009082P03AtanRatio) = N3.frac (109219171289) 1099511627776 := root129_rdn_cert (109219171289 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G009082P03AtanDown = N3.frac (109219171289) (1099511627776) := by simp only [q11EdgeS005G009082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (109219171289 : Int) * 1099511627776 = (109219171289 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G009082P03AtanRatio) = q11EdgeS005G009082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G009082P03AtanUp_exact : rup q11EdgeS005G009082P03AtanRatio = q11EdgeS005G009082P03AtanUp := by
  have hBridge1 : q11EdgeS005G009082P03AtanRatio = N3.frac (6948003150793787412) (69945689606839071853) := by simp only [q11EdgeS005G009082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (69945689606839071853 : Nat) := by decide +kernel
  have hInt3 : ((109219171290 : Int)-1) * 69945689606839071853 < (6948003150793787412 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (6948003150793787412 : Int) * 1099511627776 ≤ (109219171290 : Int) * 69945689606839071853 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G009082P03AtanRatio) = N3.frac (109219171290) 1099511627776 := root129_rup_cert (109219171290 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G009082P03AtanUp = N3.frac (54609585645) (549755813888) := by simp only [q11EdgeS005G009082P03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (109219171290 : Int) * 549755813888 = (54609585645 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G009082P03AtanRatio) = q11EdgeS005G009082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G009082P03AtanH0 : Rat := ((8918239648003849716679770806141064479171811146031955793672466011677748479039694527529230551099866390522006075711339532427573 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G009082P03AtanH1 : Rat := ((2452561231924631827225408637795123594200661698886473326448343560529455649478616638250611909378735227 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G009082P03AtanH2 : Rat := ((1215860881004626232347015226902117863408210856562755395079750084826209876693 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G009082P03AtanH3 : Rat := ((143587204611016305299855895415553526145309984766815 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G009082P03AtanH4 : Rat := ((13190824569367417624474247 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G009082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G009082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G009082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G009082P03AtanP1 : Rat := ((11928827377055921921521 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G009082P03AtanP2 : Rat := ((142296922591598866025831427822140600882953441 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G009082P03AtanP3 : Rat := ((1697435425881471860588940329111559424821250502245958562634298903761 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G009082P03AtanP4 : Rat := ((20248414179039479738321587622961184727895234860375372359599274331364358291215978973740481 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G009082P03AtanP5 : Rat := ((241539837400893455694972299895970823629782333500273055363128687359007190156461215995029719485779038298302791601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G009082P03AtanP6 : Rat := ((2881287025037413750385649996700367744377237369272131879803440681176286568089753611640625161562545636124672212940799002676406339945121 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G009082P03AtanH6_exact : hsum (-q11EdgeS005G009082P03AtanDown ^ 2) 6 0 = q11EdgeS005G009082P03AtanH6 := by
  have hBridge1 : q11EdgeS005G009082P03AtanDown = N3.frac (109219171289) (1099511627776) := by simp only [q11EdgeS005G009082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (109219171289 : Int) * (109219171289 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11928827377055921921521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G009082P03AtanDown * q11EdgeS005G009082P03AtanDown) = N3.frac (11928827377055921921521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P03AtanDown ^ 2) = (q11EdgeS005G009082P03AtanDown * q11EdgeS005G009082P03AtanDown) := pow_two q11EdgeS005G009082P03AtanDown
  have hBridge8 : (q11EdgeS005G009082P03AtanDown ^ 2) = N3.frac (11928827377055921921521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082P03AtanDown ^ 2)) = N3.frac (-11928827377055921921521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11928827377055921921521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082P03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G009082P03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G009082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G009082P03AtanH5_exact : hsum (-q11EdgeS005G009082P03AtanDown ^ 2) 5 1 = q11EdgeS005G009082P03AtanH5 := by
  have hBridge1 : q11EdgeS005G009082P03AtanDown = N3.frac (109219171289) (1099511627776) := by simp only [q11EdgeS005G009082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (109219171289 : Int) * (109219171289 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11928827377055921921521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G009082P03AtanDown * q11EdgeS005G009082P03AtanDown) = N3.frac (11928827377055921921521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P03AtanDown ^ 2) = (q11EdgeS005G009082P03AtanDown * q11EdgeS005G009082P03AtanDown) := pow_two q11EdgeS005G009082P03AtanDown
  have hBridge8 : (q11EdgeS005G009082P03AtanDown ^ 2) = N3.frac (11928827377055921921521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082P03AtanDown ^ 2)) = N3.frac (-11928827377055921921521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11928827377055921921521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082P03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G009082P03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G009082P03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G009082P03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-11928827377055921921521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G009082P03AtanDown ^ 2)) * q11EdgeS005G009082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G009082P03AtanDown ^ 2)) * q11EdgeS005G009082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G009082P03AtanDown ^ 2)) * q11EdgeS005G009082P03AtanH6)) = q11EdgeS005G009082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G009082P03AtanDown ^ 2) 5 0 q11EdgeS005G009082P03AtanH6 q11EdgeS005G009082P03AtanH5 q11EdgeS005G009082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e35626b4030f4bed : q11EdgeS005G009082P03AtanH4 = N3.frac (13190824569367417624474247) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G009082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P03AtanH4_exact : hsum (-q11EdgeS005G009082P03AtanDown ^ 2) 4 2 = q11EdgeS005G009082P03AtanH4 := by
  have hBridge1 : q11EdgeS005G009082P03AtanDown = N3.frac (109219171289) (1099511627776) := by simp only [q11EdgeS005G009082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (109219171289 : Int) * (109219171289 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11928827377055921921521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G009082P03AtanDown * q11EdgeS005G009082P03AtanDown) = N3.frac (11928827377055921921521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P03AtanDown ^ 2) = (q11EdgeS005G009082P03AtanDown * q11EdgeS005G009082P03AtanDown) := pow_two q11EdgeS005G009082P03AtanDown
  have hBridge8 : (q11EdgeS005G009082P03AtanDown ^ 2) = N3.frac (11928827377055921921521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082P03AtanDown ^ 2)) = N3.frac (-11928827377055921921521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11928827377055921921521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082P03AtanH4 = N3.frac (13190824569367417624474247) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e35626b4030f4bed
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G009082P03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G009082P03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-11928827377055921921521 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-11928827377055921921521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G009082P03AtanDown ^ 2)) * q11EdgeS005G009082P03AtanH5) = N3.frac (-11928827377055921921521) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-11928827377055921921521 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13190824569367417624474247 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G009082P03AtanDown ^ 2)) * q11EdgeS005G009082P03AtanH5)) = N3.frac (13190824569367417624474247) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13190824569367417624474247 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13190824569367417624474247 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G009082P03AtanDown ^ 2)) * q11EdgeS005G009082P03AtanH5)) = q11EdgeS005G009082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G009082P03AtanDown ^ 2) 4 1 q11EdgeS005G009082P03AtanH5 q11EdgeS005G009082P03AtanH4 q11EdgeS005G009082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_80c0a87179c2edc3 : q11EdgeS005G009082P03AtanH3 = N3.frac (143587204611016305299855895415553526145309984766815) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G009082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P03AtanH3_exact : hsum (-q11EdgeS005G009082P03AtanDown ^ 2) 3 3 = q11EdgeS005G009082P03AtanH3 := by
  have hBridge1 : q11EdgeS005G009082P03AtanDown = N3.frac (109219171289) (1099511627776) := by simp only [q11EdgeS005G009082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (109219171289 : Int) * (109219171289 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11928827377055921921521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G009082P03AtanDown * q11EdgeS005G009082P03AtanDown) = N3.frac (11928827377055921921521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P03AtanDown ^ 2) = (q11EdgeS005G009082P03AtanDown * q11EdgeS005G009082P03AtanDown) := pow_two q11EdgeS005G009082P03AtanDown
  have hBridge8 : (q11EdgeS005G009082P03AtanDown ^ 2) = N3.frac (11928827377055921921521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082P03AtanDown ^ 2)) = N3.frac (-11928827377055921921521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11928827377055921921521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082P03AtanH3 = N3.frac (143587204611016305299855895415553526145309984766815) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_80c0a87179c2edc3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G009082P03AtanH4 = N3.frac (13190824569367417624474247) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e35626b4030f4bed
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-11928827377055921921521 : Int) * (13190824569367417624474247 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-157351069249011943186986146194070400089619569687 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G009082P03AtanDown ^ 2)) * q11EdgeS005G009082P03AtanH4) = N3.frac (-157351069249011943186986146194070400089619569687) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-157351069249011943186986146194070400089619569687 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143587204611016305299855895415553526145309984766815 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G009082P03AtanDown ^ 2)) * q11EdgeS005G009082P03AtanH4)) = N3.frac (143587204611016305299855895415553526145309984766815) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143587204611016305299855895415553526145309984766815 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143587204611016305299855895415553526145309984766815 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G009082P03AtanDown ^ 2)) * q11EdgeS005G009082P03AtanH4)) = q11EdgeS005G009082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G009082P03AtanDown ^ 2) 3 2 q11EdgeS005G009082P03AtanH4 q11EdgeS005G009082P03AtanH3 q11EdgeS005G009082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_502bd157935d5427 : q11EdgeS005G009082P03AtanH2 = N3.frac (1215860881004626232347015226902117863408210856562755395079750084826209876693) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G009082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P03AtanH2_exact : hsum (-q11EdgeS005G009082P03AtanDown ^ 2) 2 4 = q11EdgeS005G009082P03AtanH2 := by
  have hBridge1 : q11EdgeS005G009082P03AtanDown = N3.frac (109219171289) (1099511627776) := by simp only [q11EdgeS005G009082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (109219171289 : Int) * (109219171289 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11928827377055921921521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G009082P03AtanDown * q11EdgeS005G009082P03AtanDown) = N3.frac (11928827377055921921521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P03AtanDown ^ 2) = (q11EdgeS005G009082P03AtanDown * q11EdgeS005G009082P03AtanDown) := pow_two q11EdgeS005G009082P03AtanDown
  have hBridge8 : (q11EdgeS005G009082P03AtanDown ^ 2) = N3.frac (11928827377055921921521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082P03AtanDown ^ 2)) = N3.frac (-11928827377055921921521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11928827377055921921521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082P03AtanH2 = N3.frac (1215860881004626232347015226902117863408210856562755395079750084826209876693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_502bd157935d5427
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G009082P03AtanH3 = N3.frac (143587204611016305299855895415553526145309984766815) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_80c0a87179c2edc3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-11928827377055921921521 : Int) * (143587204611016305299855895415553526145309984766815 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1712826977358821610841988222544933612047096794409708579704602533915125615 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G009082P03AtanDown ^ 2)) * q11EdgeS005G009082P03AtanH3) = N3.frac (-1712826977358821610841988222544933612047096794409708579704602533915125615) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1712826977358821610841988222544933612047096794409708579704602533915125615 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1215860881004626232347015226902117863408210856562755395079750084826209876693 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G009082P03AtanDown ^ 2)) * q11EdgeS005G009082P03AtanH3)) = N3.frac (1215860881004626232347015226902117863408210856562755395079750084826209876693) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1215860881004626232347015226902117863408210856562755395079750084826209876693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1215860881004626232347015226902117863408210856562755395079750084826209876693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G009082P03AtanDown ^ 2)) * q11EdgeS005G009082P03AtanH3)) = q11EdgeS005G009082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G009082P03AtanDown ^ 2) 2 3 q11EdgeS005G009082P03AtanH3 q11EdgeS005G009082P03AtanH2 q11EdgeS005G009082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2f87ff58e6a33880 : q11EdgeS005G009082P03AtanH1 = N3.frac (2452561231924631827225408637795123594200661698886473326448343560529455649478616638250611909378735227) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G009082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P03AtanH1_exact : hsum (-q11EdgeS005G009082P03AtanDown ^ 2) 1 5 = q11EdgeS005G009082P03AtanH1 := by
  have hBridge1 : q11EdgeS005G009082P03AtanDown = N3.frac (109219171289) (1099511627776) := by simp only [q11EdgeS005G009082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (109219171289 : Int) * (109219171289 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11928827377055921921521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G009082P03AtanDown * q11EdgeS005G009082P03AtanDown) = N3.frac (11928827377055921921521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P03AtanDown ^ 2) = (q11EdgeS005G009082P03AtanDown * q11EdgeS005G009082P03AtanDown) := pow_two q11EdgeS005G009082P03AtanDown
  have hBridge8 : (q11EdgeS005G009082P03AtanDown ^ 2) = N3.frac (11928827377055921921521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082P03AtanDown ^ 2)) = N3.frac (-11928827377055921921521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11928827377055921921521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082P03AtanH1 = N3.frac (2452561231924631827225408637795123594200661698886473326448343560529455649478616638250611909378735227) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2f87ff58e6a33880
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G009082P03AtanH2 = N3.frac (1215860881004626232347015226902117863408210856562755395079750084826209876693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_502bd157935d5427
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-11928827377055921921521 : Int) * (1215860881004626232347015226902117863408210856562755395079750084826209876693 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-14503794564019317940841432830709098165462024435460622840489496505208133798023197025909301033010053 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G009082P03AtanDown ^ 2)) * q11EdgeS005G009082P03AtanH2) = N3.frac (-14503794564019317940841432830709098165462024435460622840489496505208133798023197025909301033010053) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-14503794564019317940841432830709098165462024435460622840489496505208133798023197025909301033010053 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2452561231924631827225408637795123594200661698886473326448343560529455649478616638250611909378735227 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G009082P03AtanDown ^ 2)) * q11EdgeS005G009082P03AtanH2)) = N3.frac (2452561231924631827225408637795123594200661698886473326448343560529455649478616638250611909378735227) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2452561231924631827225408637795123594200661698886473326448343560529455649478616638250611909378735227 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2452561231924631827225408637795123594200661698886473326448343560529455649478616638250611909378735227 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G009082P03AtanDown ^ 2)) * q11EdgeS005G009082P03AtanH2)) = q11EdgeS005G009082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G009082P03AtanDown ^ 2) 1 4 q11EdgeS005G009082P03AtanH2 q11EdgeS005G009082P03AtanH1 q11EdgeS005G009082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_34f48531d043e387 : q11EdgeS005G009082P03AtanH0 = N3.frac (8918239648003849716679770806141064479171811146031955793672466011677748479039694527529230551099866390522006075711339532427573) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G009082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P03AtanH0_exact : hsum (-q11EdgeS005G009082P03AtanDown ^ 2) 0 6 = q11EdgeS005G009082P03AtanH0 := by
  have hBridge1 : q11EdgeS005G009082P03AtanDown = N3.frac (109219171289) (1099511627776) := by simp only [q11EdgeS005G009082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (109219171289 : Int) * (109219171289 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11928827377055921921521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G009082P03AtanDown * q11EdgeS005G009082P03AtanDown) = N3.frac (11928827377055921921521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P03AtanDown ^ 2) = (q11EdgeS005G009082P03AtanDown * q11EdgeS005G009082P03AtanDown) := pow_two q11EdgeS005G009082P03AtanDown
  have hBridge8 : (q11EdgeS005G009082P03AtanDown ^ 2) = N3.frac (11928827377055921921521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082P03AtanDown ^ 2)) = N3.frac (-11928827377055921921521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11928827377055921921521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082P03AtanH0 = N3.frac (8918239648003849716679770806141064479171811146031955793672466011677748479039694527529230551099866390522006075711339532427573) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_34f48531d043e387
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G009082P03AtanH1 = N3.frac (2452561231924631827225408637795123594200661698886473326448343560529455649478616638250611909378735227) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2f87ff58e6a33880
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-11928827377055921921521 : Int) * (2452561231924631827225408637795123594200661698886473326448343560529455649478616638250611909378735227 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-29256179567288546477989124849371665380619426121303678285768658735595531248660211862490598015811195403398415174230532120267 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G009082P03AtanDown ^ 2)) * q11EdgeS005G009082P03AtanH1) = N3.frac (-29256179567288546477989124849371665380619426121303678285768658735595531248660211862490598015811195403398415174230532120267) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-29256179567288546477989124849371665380619426121303678285768658735595531248660211862490598015811195403398415174230532120267 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8918239648003849716679770806141064479171811146031955793672466011677748479039694527529230551099866390522006075711339532427573 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G009082P03AtanDown ^ 2)) * q11EdgeS005G009082P03AtanH1)) = N3.frac (8918239648003849716679770806141064479171811146031955793672466011677748479039694527529230551099866390522006075711339532427573) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8918239648003849716679770806141064479171811146031955793672466011677748479039694527529230551099866390522006075711339532427573 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8918239648003849716679770806141064479171811146031955793672466011677748479039694527529230551099866390522006075711339532427573 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G009082P03AtanDown ^ 2)) * q11EdgeS005G009082P03AtanH1)) = q11EdgeS005G009082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G009082P03AtanDown ^ 2) 0 5 q11EdgeS005G009082P03AtanH1 q11EdgeS005G009082P03AtanH0 q11EdgeS005G009082P03AtanH1_exact hBridge33
theorem q11EdgeS005G009082P03AtanP0_exact : (q11EdgeS005G009082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G009082P03AtanP0 := by
  have hBridge1 : q11EdgeS005G009082P03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G009082P03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G009082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9f078314404baddd : q11EdgeS005G009082P03AtanP1 = N3.frac (11928827377055921921521) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G009082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P03AtanP1_exact : (q11EdgeS005G009082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G009082P03AtanP1 := by
  have hBridge1 : q11EdgeS005G009082P03AtanP1 = N3.frac (11928827377055921921521) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9f078314404baddd
  have hBridge2 : q11EdgeS005G009082P03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G009082P03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082P03AtanDown = N3.frac (109219171289) (1099511627776) := by simp only [q11EdgeS005G009082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (109219171289 : Int) * (109219171289 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11928827377055921921521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G009082P03AtanDown * q11EdgeS005G009082P03AtanDown) = N3.frac (11928827377055921921521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P03AtanDown ^ 2) = (q11EdgeS005G009082P03AtanDown * q11EdgeS005G009082P03AtanDown) := pow_two q11EdgeS005G009082P03AtanDown
  have hBridge10 : (q11EdgeS005G009082P03AtanDown ^ 2) = N3.frac (11928827377055921921521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (11928827377055921921521 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11928827377055921921521 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G009082P03AtanP0 * (q11EdgeS005G009082P03AtanDown ^ 2)) = N3.frac (11928827377055921921521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11928827377055921921521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (11928827377055921921521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G009082P03AtanP0 * (q11EdgeS005G009082P03AtanDown ^ 2)) = q11EdgeS005G009082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P03AtanDown ^ 2) 0 q11EdgeS005G009082P03AtanP0 q11EdgeS005G009082P03AtanP1 q11EdgeS005G009082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b47871bb05b1f2cf : q11EdgeS005G009082P03AtanP2 = N3.frac (142296922591598866025831427822140600882953441) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G009082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P03AtanP2_exact : (q11EdgeS005G009082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G009082P03AtanP2 := by
  have hBridge1 : q11EdgeS005G009082P03AtanP2 = N3.frac (142296922591598866025831427822140600882953441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b47871bb05b1f2cf
  have hBridge2 : q11EdgeS005G009082P03AtanP1 = N3.frac (11928827377055921921521) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9f078314404baddd
  have hBridge3 : q11EdgeS005G009082P03AtanDown = N3.frac (109219171289) (1099511627776) := by simp only [q11EdgeS005G009082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (109219171289 : Int) * (109219171289 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11928827377055921921521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G009082P03AtanDown * q11EdgeS005G009082P03AtanDown) = N3.frac (11928827377055921921521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P03AtanDown ^ 2) = (q11EdgeS005G009082P03AtanDown * q11EdgeS005G009082P03AtanDown) := pow_two q11EdgeS005G009082P03AtanDown
  have hBridge10 : (q11EdgeS005G009082P03AtanDown ^ 2) = N3.frac (11928827377055921921521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11928827377055921921521 : Int) * (11928827377055921921521 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (142296922591598866025831427822140600882953441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G009082P03AtanP1 * (q11EdgeS005G009082P03AtanDown ^ 2)) = N3.frac (142296922591598866025831427822140600882953441) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (142296922591598866025831427822140600882953441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (142296922591598866025831427822140600882953441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G009082P03AtanP1 * (q11EdgeS005G009082P03AtanDown ^ 2)) = q11EdgeS005G009082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P03AtanDown ^ 2) 1 q11EdgeS005G009082P03AtanP1 q11EdgeS005G009082P03AtanP2 q11EdgeS005G009082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2f72d4d9f7f41808 : q11EdgeS005G009082P03AtanP3 = N3.frac (1697435425881471860588940329111559424821250502245958562634298903761) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G009082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P03AtanP3_exact : (q11EdgeS005G009082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G009082P03AtanP3 := by
  have hBridge1 : q11EdgeS005G009082P03AtanP3 = N3.frac (1697435425881471860588940329111559424821250502245958562634298903761) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2f72d4d9f7f41808
  have hBridge2 : q11EdgeS005G009082P03AtanP2 = N3.frac (142296922591598866025831427822140600882953441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b47871bb05b1f2cf
  have hBridge3 : q11EdgeS005G009082P03AtanDown = N3.frac (109219171289) (1099511627776) := by simp only [q11EdgeS005G009082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (109219171289 : Int) * (109219171289 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11928827377055921921521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G009082P03AtanDown * q11EdgeS005G009082P03AtanDown) = N3.frac (11928827377055921921521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P03AtanDown ^ 2) = (q11EdgeS005G009082P03AtanDown * q11EdgeS005G009082P03AtanDown) := pow_two q11EdgeS005G009082P03AtanDown
  have hBridge10 : (q11EdgeS005G009082P03AtanDown ^ 2) = N3.frac (11928827377055921921521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (142296922591598866025831427822140600882953441 : Int) * (11928827377055921921521 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1697435425881471860588940329111559424821250502245958562634298903761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G009082P03AtanP2 * (q11EdgeS005G009082P03AtanDown ^ 2)) = N3.frac (1697435425881471860588940329111559424821250502245958562634298903761) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1697435425881471860588940329111559424821250502245958562634298903761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1697435425881471860588940329111559424821250502245958562634298903761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G009082P03AtanP2 * (q11EdgeS005G009082P03AtanDown ^ 2)) = q11EdgeS005G009082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P03AtanDown ^ 2) 2 q11EdgeS005G009082P03AtanP2 q11EdgeS005G009082P03AtanP3 q11EdgeS005G009082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_773e8b9c361c8c7e : q11EdgeS005G009082P03AtanP4 = N3.frac (20248414179039479738321587622961184727895234860375372359599274331364358291215978973740481) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G009082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P03AtanP4_exact : (q11EdgeS005G009082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G009082P03AtanP4 := by
  have hBridge1 : q11EdgeS005G009082P03AtanP4 = N3.frac (20248414179039479738321587622961184727895234860375372359599274331364358291215978973740481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_773e8b9c361c8c7e
  have hBridge2 : q11EdgeS005G009082P03AtanP3 = N3.frac (1697435425881471860588940329111559424821250502245958562634298903761) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2f72d4d9f7f41808
  have hBridge3 : q11EdgeS005G009082P03AtanDown = N3.frac (109219171289) (1099511627776) := by simp only [q11EdgeS005G009082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (109219171289 : Int) * (109219171289 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11928827377055921921521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G009082P03AtanDown * q11EdgeS005G009082P03AtanDown) = N3.frac (11928827377055921921521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P03AtanDown ^ 2) = (q11EdgeS005G009082P03AtanDown * q11EdgeS005G009082P03AtanDown) := pow_two q11EdgeS005G009082P03AtanDown
  have hBridge10 : (q11EdgeS005G009082P03AtanDown ^ 2) = N3.frac (11928827377055921921521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1697435425881471860588940329111559424821250502245958562634298903761 : Int) * (11928827377055921921521 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (20248414179039479738321587622961184727895234860375372359599274331364358291215978973740481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G009082P03AtanP3 * (q11EdgeS005G009082P03AtanDown ^ 2)) = N3.frac (20248414179039479738321587622961184727895234860375372359599274331364358291215978973740481) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20248414179039479738321587622961184727895234860375372359599274331364358291215978973740481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (20248414179039479738321587622961184727895234860375372359599274331364358291215978973740481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G009082P03AtanP3 * (q11EdgeS005G009082P03AtanDown ^ 2)) = q11EdgeS005G009082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P03AtanDown ^ 2) 3 q11EdgeS005G009082P03AtanP3 q11EdgeS005G009082P03AtanP4 q11EdgeS005G009082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_91c17264cfba6084 : q11EdgeS005G009082P03AtanP5 = N3.frac (241539837400893455694972299895970823629782333500273055363128687359007190156461215995029719485779038298302791601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G009082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P03AtanP5_exact : (q11EdgeS005G009082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G009082P03AtanP5 := by
  have hBridge1 : q11EdgeS005G009082P03AtanP5 = N3.frac (241539837400893455694972299895970823629782333500273055363128687359007190156461215995029719485779038298302791601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_91c17264cfba6084
  have hBridge2 : q11EdgeS005G009082P03AtanP4 = N3.frac (20248414179039479738321587622961184727895234860375372359599274331364358291215978973740481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_773e8b9c361c8c7e
  have hBridge3 : q11EdgeS005G009082P03AtanDown = N3.frac (109219171289) (1099511627776) := by simp only [q11EdgeS005G009082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (109219171289 : Int) * (109219171289 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11928827377055921921521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G009082P03AtanDown * q11EdgeS005G009082P03AtanDown) = N3.frac (11928827377055921921521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P03AtanDown ^ 2) = (q11EdgeS005G009082P03AtanDown * q11EdgeS005G009082P03AtanDown) := pow_two q11EdgeS005G009082P03AtanDown
  have hBridge10 : (q11EdgeS005G009082P03AtanDown ^ 2) = N3.frac (11928827377055921921521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20248414179039479738321587622961184727895234860375372359599274331364358291215978973740481 : Int) * (11928827377055921921521 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (241539837400893455694972299895970823629782333500273055363128687359007190156461215995029719485779038298302791601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G009082P03AtanP4 * (q11EdgeS005G009082P03AtanDown ^ 2)) = N3.frac (241539837400893455694972299895970823629782333500273055363128687359007190156461215995029719485779038298302791601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (241539837400893455694972299895970823629782333500273055363128687359007190156461215995029719485779038298302791601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (241539837400893455694972299895970823629782333500273055363128687359007190156461215995029719485779038298302791601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G009082P03AtanP4 * (q11EdgeS005G009082P03AtanDown ^ 2)) = q11EdgeS005G009082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P03AtanDown ^ 2) 4 q11EdgeS005G009082P03AtanP4 q11EdgeS005G009082P03AtanP5 q11EdgeS005G009082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_aeab5d5aa17ec61f : q11EdgeS005G009082P03AtanP6 = N3.frac (2881287025037413750385649996700367744377237369272131879803440681176286568089753611640625161562545636124672212940799002676406339945121) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G009082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P03AtanP6_exact : (q11EdgeS005G009082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G009082P03AtanP6 := by
  have hBridge1 : q11EdgeS005G009082P03AtanP6 = N3.frac (2881287025037413750385649996700367744377237369272131879803440681176286568089753611640625161562545636124672212940799002676406339945121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_aeab5d5aa17ec61f
  have hBridge2 : q11EdgeS005G009082P03AtanP5 = N3.frac (241539837400893455694972299895970823629782333500273055363128687359007190156461215995029719485779038298302791601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_91c17264cfba6084
  have hBridge3 : q11EdgeS005G009082P03AtanDown = N3.frac (109219171289) (1099511627776) := by simp only [q11EdgeS005G009082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (109219171289 : Int) * (109219171289 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11928827377055921921521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G009082P03AtanDown * q11EdgeS005G009082P03AtanDown) = N3.frac (11928827377055921921521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P03AtanDown ^ 2) = (q11EdgeS005G009082P03AtanDown * q11EdgeS005G009082P03AtanDown) := pow_two q11EdgeS005G009082P03AtanDown
  have hBridge10 : (q11EdgeS005G009082P03AtanDown ^ 2) = N3.frac (11928827377055921921521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (241539837400893455694972299895970823629782333500273055363128687359007190156461215995029719485779038298302791601 : Int) * (11928827377055921921521 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2881287025037413750385649996700367744377237369272131879803440681176286568089753611640625161562545636124672212940799002676406339945121 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G009082P03AtanP5 * (q11EdgeS005G009082P03AtanDown ^ 2)) = N3.frac (2881287025037413750385649996700367744377237369272131879803440681176286568089753611640625161562545636124672212940799002676406339945121) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2881287025037413750385649996700367744377237369272131879803440681176286568089753611640625161562545636124672212940799002676406339945121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2881287025037413750385649996700367744377237369272131879803440681176286568089753611640625161562545636124672212940799002676406339945121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G009082P03AtanP5 * (q11EdgeS005G009082P03AtanDown ^ 2)) = q11EdgeS005G009082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P03AtanDown ^ 2) 5 q11EdgeS005G009082P03AtanP5 q11EdgeS005G009082P03AtanP6 q11EdgeS005G009082P03AtanP5_exact hBridge19
def q11EdgeS005G009082P03AtanSeries : QI := ⟨((15308090489656189167334201675499338682100044416857492654462710601622326516878185335543569788227983712739248519717574981654786174163984388500024646075953108012351 : Rat) / (45045 * 2 ^ 520)), ((15308090489798989144826349463813498683299882325963851484219283540001825977488054185225854183781665497050897494345550531448398162966530397683324508799751647605441 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G009082P03AtanShifted : QI := ⟨((5072100719733288279252413467063412627179920994673059626522636982372371012167932190328770767927922078172395390385232334002881012348796686252608865658898458049014162226118128399 : Rat) / (4295825958251953125 * 2 ^ 520)), ((5072100719746906746373668635874709406413014030428310575164268552375351688130002889658270698142787686500214229805700737840329542655534134414075657066793143395009817009784098033 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G009082P03AtanPositive : QI := ⟨((5072100719733288279252413467063412627179920994673059626522636982372371012167932190328770767927922078172395390385232334002881012348796686252608865658898458049014162226118128399 : Rat) / (4295825958251953125 * 2 ^ 520)), ((5072100719746906746373668635874709406413014030428310575164268552375351688130002889658270698142787686500214229805700737840329542655534134414075657066793143395009817009784098033 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G009082P03AtanValue : QI := ⟨((378218939285 : Rat) / 1099511627776), ((378218939287 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_7fae79979ac91137 : q11EdgeS005G009082P03AtanSeries.lo = N3.frac (15308090489656189167334201675499338682100044416857492654462710601622326516878185335543569788227983712739248519717574981654786174163984388500024646075953108012351) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G009082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_58af81871af818ea : q11EdgeS005G009082P03AtanSeries.hi = N3.frac (15308090489798989144826349463813498683299882325963851484219283540001825977488054185225854183781665497050897494345550531448398162966530397683324508799751647605441) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G009082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P03AtanSeries_exact : atser q11EdgeS005G009082P03AtanRatio = q11EdgeS005G009082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G009082P03AtanRatio q11EdgeS005G009082P03AtanDown q11EdgeS005G009082P03AtanUp q11EdgeS005G009082P03AtanH0 q11EdgeS005G009082P03AtanP6 q11EdgeS005G009082P03AtanSeries
    q11EdgeS005G009082P03AtanDown_exact q11EdgeS005G009082P03AtanUp_exact q11EdgeS005G009082P03AtanH0_exact q11EdgeS005G009082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G009082P03AtanDown = N3.frac (109219171289) (1099511627776) := by simp only [q11EdgeS005G009082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G009082P03AtanUp = N3.frac (54609585645) (549755813888) := by simp only [q11EdgeS005G009082P03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G009082P03AtanH0 = N3.frac (8918239648003849716679770806141064479171811146031955793672466011677748479039694527529230551099866390522006075711339532427573) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_34f48531d043e387
  have hBridge7 : q11EdgeS005G009082P03AtanP6 = N3.frac (2881287025037413750385649996700367744377237369272131879803440681176286568089753611640625161562545636124672212940799002676406339945121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_aeab5d5aa17ec61f
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (109219171289 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G009082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (109219171289 : Int) * (8918239648003849716679770806141064479171811146031955793672466011677748479039694527529230551099866390522006075711339532427573 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (974042743711683529137462008037182534447459614418823572496789007692462685402095622832450957514948174651437147707015494911844265473551597 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G009082P03AtanDown * q11EdgeS005G009082P03AtanH0) = N3.frac (974042743711683529137462008037182534447459614418823572496789007692462685402095622832450957514948174651437147707015494911844265473551597) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (109219171289 : Int) * (2881287025037413750385649996700367744377237369272131879803440681176286568089753611640625161562545636124672212940799002676406339945121 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (314691781120334524036934196797219749482428054867144717034449547408943680685144761235583823831742970718780040584159808689834793481431733358830969 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G009082P03AtanDown * q11EdgeS005G009082P03AtanP6) = N3.frac (314691781120334524036934196797219749482428054867144717034449547408943680685144761235583823831742970718780040584159808689834793481431733358830969) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (314691781120334524036934196797219749482428054867144717034449547408943680685144761235583823831742970718780040584159808689834793481431733358830969 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (314691781120334524036934196797219749482428054867144717034449547408943680685144761235583823831742970718780040584159808689834793481431733358830969 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G009082P03AtanDown * q11EdgeS005G009082P03AtanP6) / (13 : Rat)) = N3.frac (314691781120334524036934196797219749482428054867144717034449547408943680685144761235583823831742970718780040584159808689834793481431733358830969) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((974042743711683529137462008037182534447459614418823572496789007692462685402095622832450957514948174651437147707015494911844265473551597 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (314691781120334524036934196797219749482428054867144717034449547408943680685144761235583823831742970718780040584159808689834793481431733358830969 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15308090489656189167334201675499338682100044416857492654462710601622326516878185335543569788227983712739248519717574981654786174163984388500024646075953108012351 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G009082P03AtanDown * q11EdgeS005G009082P03AtanH0) - ((q11EdgeS005G009082P03AtanDown * q11EdgeS005G009082P03AtanP6) / (13 : Rat))) = N3.frac (15308090489656189167334201675499338682100044416857492654462710601622326516878185335543569788227983712739248519717574981654786174163984388500024646075953108012351) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((974042743711683529137462008037182534447459614418823572496789007692462685402095622832450957514948174651437147707015494911844265473551597 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (314691781120334524036934196797219749482428054867144717034449547408943680685144761235583823831742970718780040584159808689834793481431733358830969 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15308090489658369981377365593750914636083849149721405880882939914511375252241729315250717841423346308638402498504656127336034401638204943618850967988129806627521 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G009082P03AtanDown * q11EdgeS005G009082P03AtanH0) + ((q11EdgeS005G009082P03AtanDown * q11EdgeS005G009082P03AtanP6) / (13 : Rat))) = N3.frac (15308090489658369981377365593750914636083849149721405880882939914511375252241729315250717841423346308638402498504656127336034401638204943618850967988129806627521) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((54609585645 : Int) * 1099511627776 - (109219171289 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G009082P03AtanUp - q11EdgeS005G009082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((15308090489658369981377365593750914636083849149721405880882939914511375252241729315250717841423346308638402498504656127336034401638204943618850967988129806627521 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15308090489798989144826349463813498683299882325963851484219283540001825977488054185225854183781665497050897494345550531448398162966530397683324508799751647605441 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G009082P03AtanDown * q11EdgeS005G009082P03AtanH0) + ((q11EdgeS005G009082P03AtanDown * q11EdgeS005G009082P03AtanP6) / (13 : Rat))) + (q11EdgeS005G009082P03AtanUp - q11EdgeS005G009082P03AtanDown)) = N3.frac (15308090489798989144826349463813498683299882325963851484219283540001825977488054185225854183781665497050897494345550531448398162966530397683324508799751647605441) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G009082P03AtanSeries.lo = N3.frac (15308090489656189167334201675499338682100044416857492654462710601622326516878185335543569788227983712739248519717574981654786174163984388500024646075953108012351) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7fae79979ac91137
  have hBridge52 : q11EdgeS005G009082P03AtanSeries.hi = N3.frac (15308090489798989144826349463813498683299882325963851484219283540001825977488054185225854183781665497050897494345550531448398162966530397683324508799751647605441) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_58af81871af818ea
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (15308090489656189167334201675499338682100044416857492654462710601622326516878185335543569788227983712739248519717574981654786174163984388500024646075953108012351 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (15308090489656189167334201675499338682100044416857492654462710601622326516878185335543569788227983712739248519717574981654786174163984388500024646075953108012351 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G009082P03AtanDown * q11EdgeS005G009082P03AtanH0) - ((q11EdgeS005G009082P03AtanDown * q11EdgeS005G009082P03AtanP6) / (13 : Rat))) = q11EdgeS005G009082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (15308090489798989144826349463813498683299882325963851484219283540001825977488054185225854183781665497050897494345550531448398162966530397683324508799751647605441 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (15308090489798989144826349463813498683299882325963851484219283540001825977488054185225854183781665497050897494345550531448398162966530397683324508799751647605441 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G009082P03AtanDown * q11EdgeS005G009082P03AtanH0) + ((q11EdgeS005G009082P03AtanDown * q11EdgeS005G009082P03AtanP6) / (13 : Rat))) + (q11EdgeS005G009082P03AtanUp - q11EdgeS005G009082P03AtanDown)) = q11EdgeS005G009082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_3f153c7e445c8c15 : q11EdgeS005G009082P03AtanShifted.lo = N3.frac (5072100719733288279252413467063412627179920994673059626522636982372371012167932190328770767927922078172395390385232334002881012348796686252608865658898458049014162226118128399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G009082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f17634d8e7acf8f3 : q11EdgeS005G009082P03AtanShifted.hi = N3.frac (5072100719746906746373668635874709406413014030428310575164268552375351688130002889658270698142787686500214229805700737840329542655534134414075657066793143395009817009784098033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G009082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P03AtanShifted_exact : atanS q11EdgeS005G009082P03AtanReduced = q11EdgeS005G009082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G009082P03AtanReduced q11EdgeS005G009082P03AtanRatio q11EdgeS005G009082P03AtanIndex q11EdgeS005G009082P03AtanSeries q11EdgeS005G009082P03AtanShifted
    q11EdgeS005G009082P03AtanIndex_exact q11EdgeS005G009082P03AtanRatio_exact q11EdgeS005G009082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G009082P03AtanSeries.lo = N3.frac (15308090489656189167334201675499338682100044416857492654462710601622326516878185335543569788227983712739248519717574981654786174163984388500024646075953108012351) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7fae79979ac91137
  have hBridge9 : q11EdgeS005G009082P03AtanSeries.hi = N3.frac (15308090489798989144826349463813498683299882325963851484219283540001825977488054185225854183781665497050897494345550531448398162966530397683324508799751647605441) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_58af81871af818ea
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (15308090489656189167334201675499338682100044416857492654462710601622326516878185335543569788227983712739248519717574981654786174163984388500024646075953108012351 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (5072100719733288279252413467063412627179920994673059626522636982372371012167932190328770767927922078172395390385232334002881012348796686252608865658898458049014162226118128399 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G009082P03AtanSeries.lo) = N3.frac (5072100719733288279252413467063412627179920994673059626522636982372371012167932190328770767927922078172395390385232334002881012348796686252608865658898458049014162226118128399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (15308090489798989144826349463813498683299882325963851484219283540001825977488054185225854183781665497050897494345550531448398162966530397683324508799751647605441 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (5072100719746906746373668635874709406413014030428310575164268552375351688130002889658270698142787686500214229805700737840329542655534134414075657066793143395009817009784098033 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G009082P03AtanSeries.hi) = N3.frac (5072100719746906746373668635874709406413014030428310575164268552375351688130002889658270698142787686500214229805700737840329542655534134414075657066793143395009817009784098033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G009082P03AtanShifted.lo = N3.frac (5072100719733288279252413467063412627179920994673059626522636982372371012167932190328770767927922078172395390385232334002881012348796686252608865658898458049014162226118128399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3f153c7e445c8c15
  have hBridge21 : q11EdgeS005G009082P03AtanShifted.hi = N3.frac (5072100719746906746373668635874709406413014030428310575164268552375351688130002889658270698142787686500214229805700737840329542655534134414075657066793143395009817009784098033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f17634d8e7acf8f3
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (5072100719733288279252413467063412627179920994673059626522636982372371012167932190328770767927922078172395390385232334002881012348796686252608865658898458049014162226118128399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (5072100719733288279252413467063412627179920994673059626522636982372371012167932190328770767927922078172395390385232334002881012348796686252608865658898458049014162226118128399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G009082P03AtanSeries.lo) = q11EdgeS005G009082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (5072100719746906746373668635874709406413014030428310575164268552375351688130002889658270698142787686500214229805700737840329542655534134414075657066793143395009817009784098033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (5072100719746906746373668635874709406413014030428310575164268552375351688130002889658270698142787686500214229805700737840329542655534134414075657066793143395009817009784098033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G009082P03AtanSeries.hi) = q11EdgeS005G009082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G009082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_f3d99cf5f1262950 : q11EdgeS005G009082P03AtanPositive.lo = N3.frac (5072100719733288279252413467063412627179920994673059626522636982372371012167932190328770767927922078172395390385232334002881012348796686252608865658898458049014162226118128399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G009082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f8b541fc576ac22a : q11EdgeS005G009082P03AtanPositive.hi = N3.frac (5072100719746906746373668635874709406413014030428310575164268552375351688130002889658270698142787686500214229805700737840329542655534134414075657066793143395009817009784098033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G009082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P03AtanPositive_exact : atanP q11EdgeS005G009082P03AtanMagnitude = q11EdgeS005G009082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G009082P03AtanMagnitude q11EdgeS005G009082P03AtanReduced q11EdgeS005G009082P03AtanShifted q11EdgeS005G009082P03AtanPositive
    q11EdgeS005G009082P03AtanReduced_exact q11EdgeS005G009082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G009082P03AtanMagnitude = N3.frac (5749276600589071853) (16049103251562500000) := by simp only [q11EdgeS005G009082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (16049103251562500000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (5749276600589071853 : Int) * 1 ≤ (1 : Int) * 16049103251562500000 := by decide +kernel
  have hBridge8 : q11EdgeS005G009082P03AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G009082P03AtanShifted.lo = N3.frac (5072100719733288279252413467063412627179920994673059626522636982372371012167932190328770767927922078172395390385232334002881012348796686252608865658898458049014162226118128399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3f153c7e445c8c15
  have hBridge10 : q11EdgeS005G009082P03AtanShifted.hi = N3.frac (5072100719746906746373668635874709406413014030428310575164268552375351688130002889658270698142787686500214229805700737840329542655534134414075657066793143395009817009784098033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f17634d8e7acf8f3
  have hBridge11 : q11EdgeS005G009082P03AtanPositive.lo = N3.frac (5072100719733288279252413467063412627179920994673059626522636982372371012167932190328770767927922078172395390385232334002881012348796686252608865658898458049014162226118128399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f3d99cf5f1262950
  have hBridge12 : q11EdgeS005G009082P03AtanPositive.hi = N3.frac (5072100719746906746373668635874709406413014030428310575164268552375351688130002889658270698142787686500214229805700737840329542655534134414075657066793143395009817009784098033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f8b541fc576ac22a
  have hInt13 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (5072100719733288279252413467063412627179920994673059626522636982372371012167932190328770767927922078172395390385232334002881012348796686252608865658898458049014162226118128399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (5072100719733288279252413467063412627179920994673059626522636982372371012167932190328770767927922078172395390385232334002881012348796686252608865658898458049014162226118128399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G009082P03AtanShifted.lo = q11EdgeS005G009082P03AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (5072100719746906746373668635874709406413014030428310575164268552375351688130002889658270698142787686500214229805700737840329542655534134414075657066793143395009817009784098033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (5072100719746906746373668635874709406413014030428310575164268552375351688130002889658270698142787686500214229805700737840329542655534134414075657066793143395009817009784098033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G009082P03AtanShifted.hi = q11EdgeS005G009082P03AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G009082P03AtanValue_exact : atanI q11EdgeS005G009082P03AtanArgument = q11EdgeS005G009082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G009082P03AtanArgument q11EdgeS005G009082P03AtanMagnitude q11EdgeS005G009082P03AtanPositive q11EdgeS005G009082P03AtanValue
    q11EdgeS005G009082P03AtanMagnitude_exact q11EdgeS005G009082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G009082P03AtanArgument = N3.frac (5749276600589071853) (16049103251562500000) := by simp only [q11EdgeS005G009082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (16049103251562500000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 16049103251562500000 ≤ (5749276600589071853 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G009082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G009082P03AtanPositive.lo = N3.frac (5072100719733288279252413467063412627179920994673059626522636982372371012167932190328770767927922078172395390385232334002881012348796686252608865658898458049014162226118128399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f3d99cf5f1262950
  have hBridge10 : q11EdgeS005G009082P03AtanPositive.hi = N3.frac (5072100719746906746373668635874709406413014030428310575164268552375351688130002889658270698142787686500214229805700737840329542655534134414075657066793143395009817009784098033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f8b541fc576ac22a
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (378218939285 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (5072100719733288279252413467063412627179920994673059626522636982372371012167932190328770767927922078172395390385232334002881012348796686252608865658898458049014162226118128399 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13820584096849684823741502669810856720517151969660870596435682057351847114829991056188935304999971283585207885825965295176907030044107757437750071507627981316075137647062810624 rfl
  have hInt13 : (5072100719733288279252413467063412627179920994673059626522636982372371012167932190328770767927922078172395390385232334002881012348796686252608865658898458049014162226118128399 : Int) * 1099511627776 < ((378218939285 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 924403896418486229732910319549063660642712126740114747791803910237187571074865476282754825882063992300961182826629044684112102066832995570968281018716210683924862352937189375 rfl
  have hBridge14 : (rdn q11EdgeS005G009082P03AtanPositive.lo) = N3.frac (378218939285) 1099511627776 := root129_rdn_cert (378218939285 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((378218939287 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (5072100719746906746373668635874709406413014030428310575164268552375351688130002889658270698142787686500214229805700737840329542655534134414075657066793143395009817009784098033 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 14049259055886721198229678392455173009862627953588388866655972288691961884298274570342535619718489562537410012862929419495648105803937305091167980936299943927606546583789764607 rfl
  have hInt17 : (5072100719746906746373668635874709406413014030428310575164268552375351688130002889658270698142787686500214229805700737840329542655534134414075657066793143395009817009784098033 : Int) * 1099511627776 ≤ (378218939287 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 695728937381449855244734596904747371297236142812596477571513678897072801606581962129154511163545713348759055789664920365371026307003447917550371590044248072393453416210235392 rfl
  have hBridge18 : (rup q11EdgeS005G009082P03AtanPositive.hi) = N3.frac (378218939287) 1099511627776 := root129_rup_cert (378218939287 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G009082P03AtanValue.lo = N3.frac (378218939285) (1099511627776) := by simp only [q11EdgeS005G009082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G009082P03AtanValue.hi = N3.frac (378218939287) (1099511627776) := by simp only [q11EdgeS005G009082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (378218939285 : Int) * 1099511627776 = (378218939285 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G009082P03AtanPositive.lo) = q11EdgeS005G009082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (378218939287 : Int) * 1099511627776 = (378218939287 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G009082P03AtanPositive.hi) = q11EdgeS005G009082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G009082P03 : EV := ⟨⟨((34475462121 : Rat) / 549755813888), ((17237731067 : Rat) / 274877906944)⟩, ⟨((424544115713 : Rat) / 2199023255552), ((424544115823 : Rat) / 2199023255552)⟩, ⟨((378218939285 : Rat) / 1099511627776), ((378218939287 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G009082P03AtU_exact : edge q11EdgeS005G009082P03U q11EdgeS005G009082Y = q11EdgeS005G009082P03 := by
  refine q11Edge082_exact q11EdgeS005G009082P03U q11EdgeS005G009082Y q11EdgeS005G009082P03LogArgument q11EdgeS005G009082P03AtanArgument q11EdgeS005G009082P03LogValue q11EdgeS005G009082P03AtanValue q11EdgeS005G009082P03
    q11EdgeS005G009082P03LogArgument_exact q11EdgeS005G009082P03AtanArgument_exact q11EdgeS005G009082P03LogValue_exact q11EdgeS005G009082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G009082P03U = N3.frac (17247829801767215559) (42164298178834861250) := by simp only [q11EdgeS005G009082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G009082Y = N3.frac (38517847803750000) (33731438543067889) := by simp only [q11EdgeS005G009082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (42164298178834861250 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 42164298178834861250 ≤ (17247829801767215559 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G009082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (33731438543067889 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 33731438543067889 ≤ (38517847803750000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G009082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G009082P03LogValue.lo = N3.frac (424544115713) (1099511627776) := by simp only [q11EdgeS005G009082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G009082P03LogValue.hi = N3.frac (424544115823) (1099511627776) := by simp only [q11EdgeS005G009082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (424544115713 : Int) * (2199023255552 : Int) = (424544115713 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P03LogValue.lo) = N3.frac (424544115713) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (424544115823 : Int) * (2199023255552 : Int) = (424544115823 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P03LogValue.hi) = N3.frac (424544115823) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G009082P03AtanValue.lo = N3.frac (378218939285) (1099511627776) := by simp only [q11EdgeS005G009082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G009082P03AtanValue.hi = N3.frac (378218939287) (1099511627776) := by simp only [q11EdgeS005G009082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((424544115713 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1774479139839 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P03LogValue.lo) - (1 : Rat)) = N3.frac (-1774479139839) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (42164298178834861250 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (92720272249286701288165212160000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (17247829801767215559 : Int) * (-1774479139839 : Int) * (92720272249286701288165212160000 : Int) = (-30605914190729358547244417555001 : Int) * 42164298178834861250 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G009082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P03LogValue.lo) - (1 : Rat))) = N3.frac (-30605914190729358547244417555001) (92720272249286701288165212160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (2318006806232167532204130304 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (38517847803750000 : Int) * (378218939285 : Int) * (2318006806232167532204130304 : Int) = (910511221242211990332421875 : Int) * 33731438543067889 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G009082Y * q11EdgeS005G009082P03AtanValue.lo) = N3.frac (910511221242211990332421875) (2318006806232167532204130304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (92720272249286701288165212160000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2318006806232167532204130304 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (92720272249286701288165212160000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-30605914190729358547244417555001 : Int) * 2318006806232167532204130304 + (910511221242211990332421875 : Int) * 92720272249286701288165212160000) * (92720272249286701288165212160000 : Int) = (5814534658959121066052457444999 : Int) * 92720272249286701288165212160000 * 2318006806232167532204130304 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G009082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G009082Y * q11EdgeS005G009082P03AtanValue.lo)) = N3.frac (5814534658959121066052457444999) (92720272249286701288165212160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((424544115823 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1774479139729 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P03LogValue.hi) - (1 : Rat)) = N3.frac (-1774479139729) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (42164298178834861250 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (92720272249286701288165212160000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (17247829801767215559 : Int) * (-1774479139729 : Int) * (92720272249286701288165212160000 : Int) = (-30605914188832097269050023843511 : Int) * 42164298178834861250 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G009082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P03LogValue.hi) - (1 : Rat))) = N3.frac (-30605914188832097269050023843511) (92720272249286701288165212160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (2318006806232167532204130304 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (38517847803750000 : Int) * (378218939287 : Int) * (2318006806232167532204130304 : Int) = (910511221247026721307890625 : Int) * 33731438543067889 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G009082Y * q11EdgeS005G009082P03AtanValue.hi) = N3.frac (910511221247026721307890625) (2318006806232167532204130304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (92720272249286701288165212160000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (2318006806232167532204130304 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (92720272249286701288165212160000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-30605914188832097269050023843511 : Int) * 2318006806232167532204130304 + (910511221247026721307890625 : Int) * 92720272249286701288165212160000) * (92720272249286701288165212160000 : Int) = (5814534661048971583265601156489 : Int) * 92720272249286701288165212160000 * 2318006806232167532204130304 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G009082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G009082Y * q11EdgeS005G009082P03AtanValue.hi)) = N3.frac (5814534661048971583265601156489) (92720272249286701288165212160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (92720272249286701288165212160000 : Nat) := by decide +kernel
  have hInt79 : (68950924242 : Int) * 92720272249286701288165212160000 ≤ (5814534658959121066052457444999 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (5814534658959121066052457444999 : Int) * 1099511627776 < ((68950924242 : Int)+1) * 92720272249286701288165212160000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G009082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G009082Y * q11EdgeS005G009082P03AtanValue.lo))) = N3.frac (68950924242) 1099511627776 := root129_rdn_cert (68950924242 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (92720272249286701288165212160000 : Nat) := by decide +kernel
  have hInt83 : ((68950924268 : Int)-1) * 92720272249286701288165212160000 < (5814534661048971583265601156489 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (5814534661048971583265601156489 : Int) * 1099511627776 ≤ (68950924268 : Int) * 92720272249286701288165212160000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G009082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G009082Y * q11EdgeS005G009082P03AtanValue.hi))) = N3.frac (68950924268) 1099511627776 := root129_rup_cert (68950924268 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G009082P03.g.lo = N3.frac (34475462121) (549755813888) := by simp only [q11EdgeS005G009082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (68950924242 : Int) * 549755813888 = (34475462121 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G009082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G009082Y * q11EdgeS005G009082P03AtanValue.lo))) = q11EdgeS005G009082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G009082P03.g.hi = N3.frac (17237731067) (274877906944) := by simp only [q11EdgeS005G009082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (68950924268 : Int) * 274877906944 = (17237731067 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G009082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G009082Y * q11EdgeS005G009082P03AtanValue.hi))) = q11EdgeS005G009082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G009082P03.l.lo = N3.frac (424544115713) (2199023255552) := by simp only [q11EdgeS005G009082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (424544115713 : Int) * 2199023255552 = (424544115713 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P03LogValue.lo) = q11EdgeS005G009082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G009082P03.l.hi = N3.frac (424544115823) (2199023255552) := by simp only [q11EdgeS005G009082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (424544115823 : Int) * 2199023255552 = (424544115823 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P03LogValue.hi) = q11EdgeS005G009082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G009082P03.a.lo = N3.frac (378218939285) (1099511627776) := by simp only [q11EdgeS005G009082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (378218939285 : Int) * 1099511627776 = (378218939285 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G009082P03AtanValue.lo = q11EdgeS005G009082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G009082P03.a.hi = N3.frac (378218939287) (1099511627776) := by simp only [q11EdgeS005G009082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (378218939287 : Int) * 1099511627776 = (378218939287 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G009082P03AtanValue.hi = q11EdgeS005G009082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G009082P03_exact : edge (q11EdgeS005G009082X - pinnedEdge 3) q11EdgeS005G009082Y = q11EdgeS005G009082P03 := by
  rw [q11EdgeS005G009082P03U_exact]
  exact q11EdgeS005G009082P03AtU_exact

end Li2Lean.P0.Q11Data
end
