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

def q11EdgeS005G009082P06U : Rat := ((5744871938816570361 : Rat) / 168657192715339445000)
def q11EdgeS005G009082P06LogArgument : Rat := ((37123618539414619523000852146390463670321 : Rat) / 28445248654619148752787401572908025000000)
def q11EdgeS005G009082P06AtanArgument : Rat := ((1914957312938856787 : Rat) / 64196413006250000000)
theorem q11EdgeS005G009082P06U_exact : q11EdgeS005G009082X - pinnedEdge 6 = q11EdgeS005G009082P06U := by
  have hBridge1 : q11EdgeS005G009082X = N3.frac (174402064654156015361) (168657192715339445000) := by simp only [q11EdgeS005G009082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((174402064654156015361 : Int) * 32 - (32 : Int) * 168657192715339445000) * (168657192715339445000 : Int) = (5744871938816570361 : Int) * 168657192715339445000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G009082X - pinnedEdge 6) = N3.frac (5744871938816570361) (168657192715339445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G009082P06U = N3.frac (5744871938816570361) (168657192715339445000) := by simp only [q11EdgeS005G009082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (5744871938816570361 : Int) * 168657192715339445000 = (5744871938816570361 : Int) * 168657192715339445000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G009082X - pinnedEdge 6) = q11EdgeS005G009082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G009082P06LogArgument_exact : q11EdgeS005G009082P06U ^ 2 + q11EdgeS005G009082Y ^ 2 = q11EdgeS005G009082P06LogArgument := by
  have hBridge1 : q11EdgeS005G009082P06U = N3.frac (5744871938816570361) (168657192715339445000) := by simp only [q11EdgeS005G009082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (28445248654619148752787401572908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (5744871938816570361 : Int) * (5744871938816570361 : Int) * (28445248654619148752787401572908025000000 : Int) = (33003553593402060149289646390463670321 : Int) * 168657192715339445000 * 168657192715339445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082P06U * q11EdgeS005G009082P06U) = N3.frac (33003553593402060149289646390463670321) (28445248654619148752787401572908025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P06U ^ 2) = (q11EdgeS005G009082P06U * q11EdgeS005G009082P06U) := pow_two q11EdgeS005G009082P06U
  have hBridge8 : (q11EdgeS005G009082P06U ^ 2) = N3.frac (33003553593402060149289646390463670321) (28445248654619148752787401572908025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082Y = N3.frac (38517847803750000) (33731438543067889) := by simp only [q11EdgeS005G009082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1137809946184765950111496062916321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (38517847803750000 : Int) * (38517847803750000 : Int) * (1137809946184765950111496062916321 : Int) = (1483624599432848698514062500000000 : Int) * 33731438543067889 * 33731438543067889 := by decide +kernel
  have hBridge14 : (q11EdgeS005G009082Y * q11EdgeS005G009082Y) = N3.frac (1483624599432848698514062500000000) (1137809946184765950111496062916321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G009082Y ^ 2) = (q11EdgeS005G009082Y * q11EdgeS005G009082Y) := pow_two q11EdgeS005G009082Y
  have hBridge16 : (q11EdgeS005G009082Y ^ 2) = N3.frac (1483624599432848698514062500000000) (1137809946184765950111496062916321) := hBridge15.trans hBridge14
  have hInt17 : (28445248654619148752787401572908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1137809946184765950111496062916321 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (28445248654619148752787401572908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((33003553593402060149289646390463670321 : Int) * 1137809946184765950111496062916321 + (1483624599432848698514062500000000 : Int) * 28445248654619148752787401572908025000000) * (28445248654619148752787401572908025000000 : Int) = (37123618539414619523000852146390463670321 : Int) * 28445248654619148752787401572908025000000 * 1137809946184765950111496062916321 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G009082P06U ^ 2) + (q11EdgeS005G009082Y ^ 2)) = N3.frac (37123618539414619523000852146390463670321) (28445248654619148752787401572908025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G009082P06LogArgument = N3.frac (37123618539414619523000852146390463670321) (28445248654619148752787401572908025000000) := by simp only [q11EdgeS005G009082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (28445248654619148752787401572908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (28445248654619148752787401572908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (37123618539414619523000852146390463670321 : Int) * 28445248654619148752787401572908025000000 = (37123618539414619523000852146390463670321 : Int) * 28445248654619148752787401572908025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G009082P06U ^ 2) + (q11EdgeS005G009082Y ^ 2)) = q11EdgeS005G009082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G009082P06AtanArgument_exact : q11EdgeS005G009082P06U / q11EdgeS005G009082Y = q11EdgeS005G009082P06AtanArgument := by
  have hBridge1 : q11EdgeS005G009082P06U = N3.frac (5744871938816570361) (168657192715339445000) := by simp only [q11EdgeS005G009082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082Y = N3.frac (38517847803750000) (33731438543067889) := by simp only [q11EdgeS005G009082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (64196413006250000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (38517847803750000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (5744871938816570361 : Int) * 33731438543067889 * (64196413006250000000 : Int) = (1914957312938856787 : Int) * 168657192715339445000 * (38517847803750000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082P06U / q11EdgeS005G009082Y) = N3.frac (1914957312938856787) (64196413006250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G009082P06AtanArgument = N3.frac (1914957312938856787) (64196413006250000000) := by simp only [q11EdgeS005G009082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (64196413006250000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (64196413006250000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1914957312938856787 : Int) * 64196413006250000000 = (1914957312938856787 : Int) * 64196413006250000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G009082P06U / q11EdgeS005G009082Y) = q11EdgeS005G009082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G009082P06LogK : Int := 0
def q11EdgeS005G009082P06LogDown : Rat := ((1434961977123 : Rat) / 1099511627776)
def q11EdgeS005G009082P06LogUp : Rat := ((358740494281 : Rat) / 274877906944)
def q11EdgeS005G009082P06LogY : Rat := ((335450349347 : Rat) / 2534473604899)
theorem q11EdgeS005G009082P06LogK_exact : logRed q11EdgeS005G009082P06LogArgument = q11EdgeS005G009082P06LogK := by
  have hBridge1 : q11EdgeS005G009082P06LogArgument = N3.frac (37123618539414619523000852146390463670321) (28445248654619148752787401572908025000000) := by simp only [q11EdgeS005G009082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (28445248654619148752787401572908025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (4504525384201599055375375803651105024081 : Int) * 37123618539414619523000852146390463670321 + (-5878812454573327674332270484364241249534 : Int) * 28445248654619148752787401572908025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G009082P06LogArgument.num = (37123618539414619523000852146390463670321 : Int) ∧ q11EdgeS005G009082P06LogArgument.den = (28445248654619148752787401572908025000000 : Nat) := N3.canonical hInt2 (4504525384201599055375375803651105024081) (-5878812454573327674332270484364241249534) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 37123618539414619523000852146390463670321 := by decide +kernel
  have hInt6 : (37123618539414619523000852146390463670321 : Nat) < 2 ^ (134 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 37123618539414619523000852146390463670321 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 28445248654619148752787401572908025000000 := by decide +kernel
  have hInt9 : (28445248654619148752787401572908025000000 : Nat) < 2 ^ (134 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 28445248654619148752787401572908025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (28445248654619148752787401572908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (28445248654619148752787401572908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (37123618539414619523000852146390463670321 : Int) * 1 * (28445248654619148752787401572908025000000 : Int) = (37123618539414619523000852146390463670321 : Int) * 28445248654619148752787401572908025000000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G009082P06LogArgument / pow2z (0 : Int)) = N3.frac (37123618539414619523000852146390463670321) (28445248654619148752787401572908025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (28445248654619148752787401572908025000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (37123618539414619523000852146390463670321 : Int) * 3 ≤ (4 : Int) * 28445248654619148752787401572908025000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G009082P06LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (28445248654619148752787401572908025000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 28445248654619148752787401572908025000000 ≤ (37123618539414619523000852146390463670321 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G009082P06LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (134 : Int) - 134 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G009082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G009082P06LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 37123618539414619523000852146390463670321 : Int) - (Nat.log2 28445248654619148752787401572908025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G009082P06LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G009082P06LogDown_exact : rdn (q11EdgeS005G009082P06LogArgument / pow2z q11EdgeS005G009082P06LogK) = q11EdgeS005G009082P06LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G009082P06LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G009082P06LogK]
  have hBridge8 : pow2z q11EdgeS005G009082P06LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082P06LogArgument = N3.frac (37123618539414619523000852146390463670321) (28445248654619148752787401572908025000000) := by simp only [q11EdgeS005G009082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (28445248654619148752787401572908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (28445248654619148752787401572908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (37123618539414619523000852146390463670321 : Int) * 1 * (28445248654619148752787401572908025000000 : Int) = (37123618539414619523000852146390463670321 : Int) * 28445248654619148752787401572908025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082P06LogArgument / pow2z q11EdgeS005G009082P06LogK) = N3.frac (37123618539414619523000852146390463670321) (28445248654619148752787401572908025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (28445248654619148752787401572908025000000 : Nat) := by decide +kernel
  have hInt17 : (1434961977123 : Int) * 28445248654619148752787401572908025000000 ≤ (37123618539414619523000852146390463670321 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (37123618539414619523000852146390463670321 : Int) * 1099511627776 < ((1434961977123 : Int)+1) * 28445248654619148752787401572908025000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G009082P06LogArgument / pow2z q11EdgeS005G009082P06LogK)) = N3.frac (1434961977123) 1099511627776 := root129_rdn_cert (1434961977123 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G009082P06LogDown = N3.frac (1434961977123) (1099511627776) := by simp only [q11EdgeS005G009082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1434961977123 : Int) * 1099511627776 = (1434961977123 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G009082P06LogArgument / pow2z q11EdgeS005G009082P06LogK)) = q11EdgeS005G009082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G009082P06LogUp_exact : rup (q11EdgeS005G009082P06LogArgument / pow2z q11EdgeS005G009082P06LogK) = q11EdgeS005G009082P06LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G009082P06LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G009082P06LogK]
  have hBridge8 : pow2z q11EdgeS005G009082P06LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082P06LogArgument = N3.frac (37123618539414619523000852146390463670321) (28445248654619148752787401572908025000000) := by simp only [q11EdgeS005G009082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (28445248654619148752787401572908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (28445248654619148752787401572908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (37123618539414619523000852146390463670321 : Int) * 1 * (28445248654619148752787401572908025000000 : Int) = (37123618539414619523000852146390463670321 : Int) * 28445248654619148752787401572908025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082P06LogArgument / pow2z q11EdgeS005G009082P06LogK) = N3.frac (37123618539414619523000852146390463670321) (28445248654619148752787401572908025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (28445248654619148752787401572908025000000 : Nat) := by decide +kernel
  have hInt17 : ((1434961977124 : Int)-1) * 28445248654619148752787401572908025000000 < (37123618539414619523000852146390463670321 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (37123618539414619523000852146390463670321 : Int) * 1099511627776 ≤ (1434961977124 : Int) * 28445248654619148752787401572908025000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G009082P06LogArgument / pow2z q11EdgeS005G009082P06LogK)) = N3.frac (1434961977124) 1099511627776 := root129_rup_cert (1434961977124 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G009082P06LogUp = N3.frac (358740494281) (274877906944) := by simp only [q11EdgeS005G009082P06LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1434961977124 : Int) * 274877906944 = (358740494281 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G009082P06LogArgument / pow2z q11EdgeS005G009082P06LogK)) = q11EdgeS005G009082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G009082P06LogY_exact : logCoordinate q11EdgeS005G009082P06LogDown = q11EdgeS005G009082P06LogY := by
  have hBridge1 : q11EdgeS005G009082P06LogDown = N3.frac (1434961977123) (1099511627776) := by simp only [q11EdgeS005G009082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1434961977123 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (335450349347 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G009082P06LogDown - (1 : Rat)) = N3.frac (335450349347) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1434961977123 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2534473604899 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G009082P06LogDown + (1 : Rat)) = N3.frac (2534473604899) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2534473604899 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2534473604899 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (335450349347 : Int) * 1099511627776 * (2534473604899 : Int) = (335450349347 : Int) * 1099511627776 * (2534473604899 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G009082P06LogDown - (1 : Rat)) / (q11EdgeS005G009082P06LogDown + (1 : Rat))) = N3.frac (335450349347) (2534473604899) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G009082P06LogDown = ((q11EdgeS005G009082P06LogDown - (1 : Rat)) / (q11EdgeS005G009082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G009082P06LogDown = N3.frac (335450349347) (2534473604899) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G009082P06LogY = N3.frac (335450349347) (2534473604899) := by simp only [q11EdgeS005G009082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2534473604899 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2534473604899 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (335450349347 : Int) * 2534473604899 = (335450349347 : Int) * 2534473604899 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G009082P06LogDown = q11EdgeS005G009082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G009082P06LogH0 : Rat := ((38118552004708472535204271864703860386353358281488579833885361287610823526012554399698087192344139868190786396039028672027790668 : Rat) / 37894917462076141192983562453402107140869153849242514495613697481919688157480978359290206053490431286461249352960525528149468465)
def q11EdgeS005G009082P06LogH1 : Rat := ((1987386743466869022329623772727495006716450894144851574872729019289550673178295088752760682106707619267 : Rat) / 5899367077079739449560139681183888666622339535459672140933695977393704684824962977295598758629762375465)
def q11EdgeS005G009082P06LogH2 : Rat := ((186009249765951437152988177458883518964946045526003111039804595543636087068768 : Rat) / 918395770223314512160181620799051435219611877657571394430052145989691473882465)
def q11EdgeS005G009082P06LogH3 : Rat := ((4141400780925889991773743582494458818217436256254495 : Rat) / 28594619719157866214636376540342326045242671512797893)
def q11EdgeS005G009082P06LogH4 : Rat := ((71671863425120275014739892 : Rat) / 635932088939043503323219899)
def q11EdgeS005G009082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G009082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G009082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G009082P06LogP1 : Rat := ((112526936877024343326409 : Rat) / 6423556453929732356800201)
def q11EdgeS005G009082P06LogP2 : Rat := ((12662311522925821073037404092766926655116835281 : Rat) / 41262077516822317770038061385775362258647433640401)
def q11EdgeS005G009082P06LogP3 : Rat := ((1424851129457491849021571402155800688150517130536618829128276470235929 : Rat) / 265049284335732903942332358094964339168719156611131715564228613561238520601)
def q11EdgeS005G009082P06LogP4 : Rat := ((160334133103620026165720995420905354814831181485225670979358014275527436911500280592886348961 : Rat) / 1702559041004253809396865708855379124566331756265417645291109950185773357813842129089638891379440801)
def q11EdgeS005G009082P06LogP5 : Rat := ((18041908874983469850679820267438284174358151875793873581599316008286017330064771155700882130945809255233197901011049 : Rat) / 10936484116039290387585443709495557616412454213345603029037142130424152426401436755927909394946733416006132569396977064401001)
def q11EdgeS005G009082P06LogP6 : Rat := ((2030200741116290196382665907352787571136507521943755656339126587061375635107767423627499899655511441106191291436510000230471178636922493041 : Rat) / 70251123126884187723028520395755170440510462967726137080074677128965035399531213326620969989342123287105556332836503111141354826736989832399101401201)
theorem q11EdgeS005G009082P06LogH6_exact : hsum (q11EdgeS005G009082P06LogY ^ 2) 6 0 = q11EdgeS005G009082P06LogH6 := by
  have hBridge1 : q11EdgeS005G009082P06LogY = N3.frac (335450349347) (2534473604899) := by simp only [q11EdgeS005G009082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2534473604899 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2534473604899 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6423556453929732356800201 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (335450349347 : Int) * (335450349347 : Int) * (6423556453929732356800201 : Int) = (112526936877024343326409 : Int) * 2534473604899 * 2534473604899 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082P06LogY * q11EdgeS005G009082P06LogY) = N3.frac (112526936877024343326409) (6423556453929732356800201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P06LogY ^ 2) = (q11EdgeS005G009082P06LogY * q11EdgeS005G009082P06LogY) := pow_two q11EdgeS005G009082P06LogY
  have hBridge8 : (q11EdgeS005G009082P06LogY ^ 2) = N3.frac (112526936877024343326409) (6423556453929732356800201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082P06LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G009082P06LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G009082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G009082P06LogH5_exact : hsum (q11EdgeS005G009082P06LogY ^ 2) 5 1 = q11EdgeS005G009082P06LogH5 := by
  have hBridge1 : q11EdgeS005G009082P06LogY = N3.frac (335450349347) (2534473604899) := by simp only [q11EdgeS005G009082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2534473604899 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2534473604899 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6423556453929732356800201 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (335450349347 : Int) * (335450349347 : Int) * (6423556453929732356800201 : Int) = (112526936877024343326409 : Int) * 2534473604899 * 2534473604899 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082P06LogY * q11EdgeS005G009082P06LogY) = N3.frac (112526936877024343326409) (6423556453929732356800201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P06LogY ^ 2) = (q11EdgeS005G009082P06LogY * q11EdgeS005G009082P06LogY) := pow_two q11EdgeS005G009082P06LogY
  have hBridge8 : (q11EdgeS005G009082P06LogY ^ 2) = N3.frac (112526936877024343326409) (6423556453929732356800201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082P06LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G009082P06LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G009082P06LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G009082P06LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6423556453929732356800201 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (112526936877024343326409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6423556453929732356800201 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G009082P06LogY ^ 2) * q11EdgeS005G009082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G009082P06LogY ^ 2) * q11EdgeS005G009082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G009082P06LogY ^ 2) * q11EdgeS005G009082P06LogH6)) = q11EdgeS005G009082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G009082P06LogY ^ 2) 5 0 q11EdgeS005G009082P06LogH6 q11EdgeS005G009082P06LogH5 q11EdgeS005G009082P06LogH6_exact hBridge32
theorem q11EdgeS005G009082P06LogH4_exact : hsum (q11EdgeS005G009082P06LogY ^ 2) 4 2 = q11EdgeS005G009082P06LogH4 := by
  have hBridge1 : q11EdgeS005G009082P06LogY = N3.frac (335450349347) (2534473604899) := by simp only [q11EdgeS005G009082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2534473604899 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2534473604899 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6423556453929732356800201 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (335450349347 : Int) * (335450349347 : Int) * (6423556453929732356800201 : Int) = (112526936877024343326409 : Int) * 2534473604899 * 2534473604899 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082P06LogY * q11EdgeS005G009082P06LogY) = N3.frac (112526936877024343326409) (6423556453929732356800201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P06LogY ^ 2) = (q11EdgeS005G009082P06LogY * q11EdgeS005G009082P06LogY) := pow_two q11EdgeS005G009082P06LogY
  have hBridge8 : (q11EdgeS005G009082P06LogY ^ 2) = N3.frac (112526936877024343326409) (6423556453929732356800201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082P06LogH4 = N3.frac (71671863425120275014739892) (635932088939043503323219899) := by simp only [q11EdgeS005G009082P06LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G009082P06LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G009082P06LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6423556453929732356800201 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (70659120993227055924802211 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (112526936877024343326409 : Int) * (1 : Int) * (70659120993227055924802211 : Int) = (112526936877024343326409 : Int) * 6423556453929732356800201 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G009082P06LogY ^ 2) * q11EdgeS005G009082P06LogH5) = N3.frac (112526936877024343326409) (70659120993227055924802211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (70659120993227055924802211 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (635932088939043503323219899 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 70659120993227055924802211 + (112526936877024343326409 : Int) * 9) * (635932088939043503323219899 : Int) = (71671863425120275014739892 : Int) * 9 * 70659120993227055924802211 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G009082P06LogY ^ 2) * q11EdgeS005G009082P06LogH5)) = N3.frac (71671863425120275014739892) (635932088939043503323219899) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (635932088939043503323219899 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (635932088939043503323219899 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (71671863425120275014739892 : Int) * 635932088939043503323219899 = (71671863425120275014739892 : Int) * 635932088939043503323219899 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G009082P06LogY ^ 2) * q11EdgeS005G009082P06LogH5)) = q11EdgeS005G009082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G009082P06LogY ^ 2) 4 1 q11EdgeS005G009082P06LogH5 q11EdgeS005G009082P06LogH4 q11EdgeS005G009082P06LogH5_exact hBridge32
theorem q11EdgeS005G009082P06LogH3_exact : hsum (q11EdgeS005G009082P06LogY ^ 2) 3 3 = q11EdgeS005G009082P06LogH3 := by
  have hBridge1 : q11EdgeS005G009082P06LogY = N3.frac (335450349347) (2534473604899) := by simp only [q11EdgeS005G009082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2534473604899 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2534473604899 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6423556453929732356800201 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (335450349347 : Int) * (335450349347 : Int) * (6423556453929732356800201 : Int) = (112526936877024343326409 : Int) * 2534473604899 * 2534473604899 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082P06LogY * q11EdgeS005G009082P06LogY) = N3.frac (112526936877024343326409) (6423556453929732356800201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P06LogY ^ 2) = (q11EdgeS005G009082P06LogY * q11EdgeS005G009082P06LogY) := pow_two q11EdgeS005G009082P06LogY
  have hBridge8 : (q11EdgeS005G009082P06LogY ^ 2) = N3.frac (112526936877024343326409) (6423556453929732356800201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082P06LogH3 = N3.frac (4141400780925889991773743582494458818217436256254495) (28594619719157866214636376540342326045242671512797893) := by simp only [q11EdgeS005G009082P06LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G009082P06LogH4 = N3.frac (71671863425120275014739892) (635932088939043503323219899) := by simp only [q11EdgeS005G009082P06LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6423556453929732356800201 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (635932088939043503323219899 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4084945674165409459233768077191760863606095930399699 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (112526936877024343326409 : Int) * (71671863425120275014739892 : Int) * (4084945674165409459233768077191760863606095930399699 : Int) = (8065015251497218934282215043242564944477189407828 : Int) * 6423556453929732356800201 * 635932088939043503323219899 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G009082P06LogY ^ 2) * q11EdgeS005G009082P06LogH4) = N3.frac (8065015251497218934282215043242564944477189407828) (4084945674165409459233768077191760863606095930399699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4084945674165409459233768077191760863606095930399699 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (28594619719157866214636376540342326045242671512797893 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4084945674165409459233768077191760863606095930399699 + (8065015251497218934282215043242564944477189407828 : Int) * 7) * (28594619719157866214636376540342326045242671512797893 : Int) = (4141400780925889991773743582494458818217436256254495 : Int) * 7 * 4084945674165409459233768077191760863606095930399699 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G009082P06LogY ^ 2) * q11EdgeS005G009082P06LogH4)) = N3.frac (4141400780925889991773743582494458818217436256254495) (28594619719157866214636376540342326045242671512797893) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (28594619719157866214636376540342326045242671512797893 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (28594619719157866214636376540342326045242671512797893 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4141400780925889991773743582494458818217436256254495 : Int) * 28594619719157866214636376540342326045242671512797893 = (4141400780925889991773743582494458818217436256254495 : Int) * 28594619719157866214636376540342326045242671512797893 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G009082P06LogY ^ 2) * q11EdgeS005G009082P06LogH4)) = q11EdgeS005G009082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G009082P06LogY ^ 2) 3 2 q11EdgeS005G009082P06LogH4 q11EdgeS005G009082P06LogH3 q11EdgeS005G009082P06LogH4_exact hBridge32
theorem q11EdgeS005G009082P06LogH2_exact : hsum (q11EdgeS005G009082P06LogY ^ 2) 2 4 = q11EdgeS005G009082P06LogH2 := by
  have hBridge1 : q11EdgeS005G009082P06LogY = N3.frac (335450349347) (2534473604899) := by simp only [q11EdgeS005G009082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2534473604899 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2534473604899 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6423556453929732356800201 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (335450349347 : Int) * (335450349347 : Int) * (6423556453929732356800201 : Int) = (112526936877024343326409 : Int) * 2534473604899 * 2534473604899 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082P06LogY * q11EdgeS005G009082P06LogY) = N3.frac (112526936877024343326409) (6423556453929732356800201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P06LogY ^ 2) = (q11EdgeS005G009082P06LogY * q11EdgeS005G009082P06LogY) := pow_two q11EdgeS005G009082P06LogY
  have hBridge8 : (q11EdgeS005G009082P06LogY ^ 2) = N3.frac (112526936877024343326409) (6423556453929732356800201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082P06LogH2 = N3.frac (186009249765951437152988177458883518964946045526003111039804595543636087068768) (918395770223314512160181620799051435219611877657571394430052145989691473882465) := by simp only [q11EdgeS005G009082P06LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G009082P06LogH3 = N3.frac (4141400780925889991773743582494458818217436256254495) (28594619719157866214636376540342326045242671512797893) := by simp only [q11EdgeS005G009082P06LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6423556453929732356800201 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (28594619719157866214636376540342326045242671512797893 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (183679154044662902432036324159810287043922375531514278886010429197938294776493 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (112526936877024343326409 : Int) * (4141400780925889991773743582494458818217436256254495 : Int) * (183679154044662902432036324159810287043922375531514278886010429197938294776493 : Int) = (466019144257706944190370659814646384204733998897766430758833269139558458455 : Int) * 6423556453929732356800201 * 28594619719157866214636376540342326045242671512797893 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G009082P06LogY ^ 2) * q11EdgeS005G009082P06LogH3) = N3.frac (466019144257706944190370659814646384204733998897766430758833269139558458455) (183679154044662902432036324159810287043922375531514278886010429197938294776493) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (183679154044662902432036324159810287043922375531514278886010429197938294776493 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (918395770223314512160181620799051435219611877657571394430052145989691473882465 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 183679154044662902432036324159810287043922375531514278886010429197938294776493 + (466019144257706944190370659814646384204733998897766430758833269139558458455 : Int) * 5) * (918395770223314512160181620799051435219611877657571394430052145989691473882465 : Int) = (186009249765951437152988177458883518964946045526003111039804595543636087068768 : Int) * 5 * 183679154044662902432036324159810287043922375531514278886010429197938294776493 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G009082P06LogY ^ 2) * q11EdgeS005G009082P06LogH3)) = N3.frac (186009249765951437152988177458883518964946045526003111039804595543636087068768) (918395770223314512160181620799051435219611877657571394430052145989691473882465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (918395770223314512160181620799051435219611877657571394430052145989691473882465 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (918395770223314512160181620799051435219611877657571394430052145989691473882465 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (186009249765951437152988177458883518964946045526003111039804595543636087068768 : Int) * 918395770223314512160181620799051435219611877657571394430052145989691473882465 = (186009249765951437152988177458883518964946045526003111039804595543636087068768 : Int) * 918395770223314512160181620799051435219611877657571394430052145989691473882465 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G009082P06LogY ^ 2) * q11EdgeS005G009082P06LogH3)) = q11EdgeS005G009082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G009082P06LogY ^ 2) 2 3 q11EdgeS005G009082P06LogH3 q11EdgeS005G009082P06LogH2 q11EdgeS005G009082P06LogH3_exact hBridge32
theorem q11EdgeS005G009082P06LogH1_exact : hsum (q11EdgeS005G009082P06LogY ^ 2) 1 5 = q11EdgeS005G009082P06LogH1 := by
  have hBridge1 : q11EdgeS005G009082P06LogY = N3.frac (335450349347) (2534473604899) := by simp only [q11EdgeS005G009082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2534473604899 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2534473604899 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6423556453929732356800201 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (335450349347 : Int) * (335450349347 : Int) * (6423556453929732356800201 : Int) = (112526936877024343326409 : Int) * 2534473604899 * 2534473604899 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082P06LogY * q11EdgeS005G009082P06LogY) = N3.frac (112526936877024343326409) (6423556453929732356800201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P06LogY ^ 2) = (q11EdgeS005G009082P06LogY * q11EdgeS005G009082P06LogY) := pow_two q11EdgeS005G009082P06LogY
  have hBridge8 : (q11EdgeS005G009082P06LogY ^ 2) = N3.frac (112526936877024343326409) (6423556453929732356800201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082P06LogH1 = N3.frac (1987386743466869022329623772727495006716450894144851574872729019289550673178295088752760682106707619267) (5899367077079739449560139681183888666622339535459672140933695977393704684824962977295598758629762375465) := by simp only [q11EdgeS005G009082P06LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G009082P06LogH2 = N3.frac (186009249765951437152988177458883518964946045526003111039804595543636087068768) (918395770223314512160181620799051435219611877657571394430052145989691473882465) := by simp only [q11EdgeS005G009082P06LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6423556453929732356800201 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (918395770223314512160181620799051435219611877657571394430052145989691473882465 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5899367077079739449560139681183888666622339535459672140933695977393704684824962977295598758629762375465 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (112526936877024343326409 : Int) * (186009249765951437152988177458883518964946045526003111039804595543636087068768 : Int) * (5899367077079739449560139681183888666622339535459672140933695977393704684824962977295598758629762375465 : Int) = (20931051106955872476243878999532117842337715658294194561497026824982444903307429654227762563453494112 : Int) * 6423556453929732356800201 * 918395770223314512160181620799051435219611877657571394430052145989691473882465 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G009082P06LogY ^ 2) * q11EdgeS005G009082P06LogH2) = N3.frac (20931051106955872476243878999532117842337715658294194561497026824982444903307429654227762563453494112) (5899367077079739449560139681183888666622339535459672140933695977393704684824962977295598758629762375465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5899367077079739449560139681183888666622339535459672140933695977393704684824962977295598758629762375465 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (5899367077079739449560139681183888666622339535459672140933695977393704684824962977295598758629762375465 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 5899367077079739449560139681183888666622339535459672140933695977393704684824962977295598758629762375465 + (20931051106955872476243878999532117842337715658294194561497026824982444903307429654227762563453494112 : Int) * 3) * (5899367077079739449560139681183888666622339535459672140933695977393704684824962977295598758629762375465 : Int) = (1987386743466869022329623772727495006716450894144851574872729019289550673178295088752760682106707619267 : Int) * 3 * 5899367077079739449560139681183888666622339535459672140933695977393704684824962977295598758629762375465 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G009082P06LogY ^ 2) * q11EdgeS005G009082P06LogH2)) = N3.frac (1987386743466869022329623772727495006716450894144851574872729019289550673178295088752760682106707619267) (5899367077079739449560139681183888666622339535459672140933695977393704684824962977295598758629762375465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5899367077079739449560139681183888666622339535459672140933695977393704684824962977295598758629762375465 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5899367077079739449560139681183888666622339535459672140933695977393704684824962977295598758629762375465 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1987386743466869022329623772727495006716450894144851574872729019289550673178295088752760682106707619267 : Int) * 5899367077079739449560139681183888666622339535459672140933695977393704684824962977295598758629762375465 = (1987386743466869022329623772727495006716450894144851574872729019289550673178295088752760682106707619267 : Int) * 5899367077079739449560139681183888666622339535459672140933695977393704684824962977295598758629762375465 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G009082P06LogY ^ 2) * q11EdgeS005G009082P06LogH2)) = q11EdgeS005G009082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G009082P06LogY ^ 2) 1 4 q11EdgeS005G009082P06LogH2 q11EdgeS005G009082P06LogH1 q11EdgeS005G009082P06LogH2_exact hBridge32
theorem q11EdgeS005G009082P06LogH0_exact : hsum (q11EdgeS005G009082P06LogY ^ 2) 0 6 = q11EdgeS005G009082P06LogH0 := by
  have hBridge1 : q11EdgeS005G009082P06LogY = N3.frac (335450349347) (2534473604899) := by simp only [q11EdgeS005G009082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2534473604899 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2534473604899 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6423556453929732356800201 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (335450349347 : Int) * (335450349347 : Int) * (6423556453929732356800201 : Int) = (112526936877024343326409 : Int) * 2534473604899 * 2534473604899 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082P06LogY * q11EdgeS005G009082P06LogY) = N3.frac (112526936877024343326409) (6423556453929732356800201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P06LogY ^ 2) = (q11EdgeS005G009082P06LogY * q11EdgeS005G009082P06LogY) := pow_two q11EdgeS005G009082P06LogY
  have hBridge8 : (q11EdgeS005G009082P06LogY ^ 2) = N3.frac (112526936877024343326409) (6423556453929732356800201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082P06LogH0 = N3.frac (38118552004708472535204271864703860386353358281488579833885361287610823526012554399698087192344139868190786396039028672027790668) (37894917462076141192983562453402107140869153849242514495613697481919688157480978359290206053490431286461249352960525528149468465) := by simp only [q11EdgeS005G009082P06LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G009082P06LogH1 = N3.frac (1987386743466869022329623772727495006716450894144851574872729019289550673178295088752760682106707619267) (5899367077079739449560139681183888666622339535459672140933695977393704684824962977295598758629762375465) := by simp only [q11EdgeS005G009082P06LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6423556453929732356800201 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (5899367077079739449560139681183888666622339535459672140933695977393704684824962977295598758629762375465 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (37894917462076141192983562453402107140869153849242514495613697481919688157480978359290206053490431286461249352960525528149468465 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (112526936877024343326409 : Int) * (1987386743466869022329623772727495006716450894144851574872729019289550673178295088752760682106707619267 : Int) * (37894917462076141192983562453402107140869153849242514495613697481919688157480978359290206053490431286461249352960525528149468465 : Int) = (223634542632331342220709411301753245484204432246065338271663805691135368531576040407881138853708581729537043078503143878322203 : Int) * 6423556453929732356800201 * 5899367077079739449560139681183888666622339535459672140933695977393704684824962977295598758629762375465 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G009082P06LogY ^ 2) * q11EdgeS005G009082P06LogH1) = N3.frac (223634542632331342220709411301753245484204432246065338271663805691135368531576040407881138853708581729537043078503143878322203) (37894917462076141192983562453402107140869153849242514495613697481919688157480978359290206053490431286461249352960525528149468465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (37894917462076141192983562453402107140869153849242514495613697481919688157480978359290206053490431286461249352960525528149468465 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (37894917462076141192983562453402107140869153849242514495613697481919688157480978359290206053490431286461249352960525528149468465 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 37894917462076141192983562453402107140869153849242514495613697481919688157480978359290206053490431286461249352960525528149468465 + (223634542632331342220709411301753245484204432246065338271663805691135368531576040407881138853708581729537043078503143878322203 : Int) * 1) * (37894917462076141192983562453402107140869153849242514495613697481919688157480978359290206053490431286461249352960525528149468465 : Int) = (38118552004708472535204271864703860386353358281488579833885361287610823526012554399698087192344139868190786396039028672027790668 : Int) * 1 * 37894917462076141192983562453402107140869153849242514495613697481919688157480978359290206053490431286461249352960525528149468465 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G009082P06LogY ^ 2) * q11EdgeS005G009082P06LogH1)) = N3.frac (38118552004708472535204271864703860386353358281488579833885361287610823526012554399698087192344139868190786396039028672027790668) (37894917462076141192983562453402107140869153849242514495613697481919688157480978359290206053490431286461249352960525528149468465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37894917462076141192983562453402107140869153849242514495613697481919688157480978359290206053490431286461249352960525528149468465 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (37894917462076141192983562453402107140869153849242514495613697481919688157480978359290206053490431286461249352960525528149468465 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (38118552004708472535204271864703860386353358281488579833885361287610823526012554399698087192344139868190786396039028672027790668 : Int) * 37894917462076141192983562453402107140869153849242514495613697481919688157480978359290206053490431286461249352960525528149468465 = (38118552004708472535204271864703860386353358281488579833885361287610823526012554399698087192344139868190786396039028672027790668 : Int) * 37894917462076141192983562453402107140869153849242514495613697481919688157480978359290206053490431286461249352960525528149468465 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G009082P06LogY ^ 2) * q11EdgeS005G009082P06LogH1)) = q11EdgeS005G009082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G009082P06LogY ^ 2) 0 5 q11EdgeS005G009082P06LogH1 q11EdgeS005G009082P06LogH0 q11EdgeS005G009082P06LogH1_exact hBridge32
theorem q11EdgeS005G009082P06LogP0_exact : (q11EdgeS005G009082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G009082P06LogP0 := by
  have hBridge1 : q11EdgeS005G009082P06LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G009082P06LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G009082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G009082P06LogP1_exact : (q11EdgeS005G009082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G009082P06LogP1 := by
  have hBridge1 : q11EdgeS005G009082P06LogP1 = N3.frac (112526936877024343326409) (6423556453929732356800201) := by simp only [q11EdgeS005G009082P06LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082P06LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G009082P06LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082P06LogY = N3.frac (335450349347) (2534473604899) := by simp only [q11EdgeS005G009082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2534473604899 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2534473604899 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6423556453929732356800201 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (335450349347 : Int) * (335450349347 : Int) * (6423556453929732356800201 : Int) = (112526936877024343326409 : Int) * 2534473604899 * 2534473604899 := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082P06LogY * q11EdgeS005G009082P06LogY) = N3.frac (112526936877024343326409) (6423556453929732356800201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P06LogY ^ 2) = (q11EdgeS005G009082P06LogY * q11EdgeS005G009082P06LogY) := pow_two q11EdgeS005G009082P06LogY
  have hBridge10 : (q11EdgeS005G009082P06LogY ^ 2) = N3.frac (112526936877024343326409) (6423556453929732356800201) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6423556453929732356800201 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6423556453929732356800201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (112526936877024343326409 : Int) * (6423556453929732356800201 : Int) = (112526936877024343326409 : Int) * 1 * 6423556453929732356800201 := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082P06LogP0 * (q11EdgeS005G009082P06LogY ^ 2)) = N3.frac (112526936877024343326409) (6423556453929732356800201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6423556453929732356800201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6423556453929732356800201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (112526936877024343326409 : Int) * 6423556453929732356800201 = (112526936877024343326409 : Int) * 6423556453929732356800201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G009082P06LogP0 * (q11EdgeS005G009082P06LogY ^ 2)) = q11EdgeS005G009082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P06LogY ^ 2) 0 q11EdgeS005G009082P06LogP0 q11EdgeS005G009082P06LogP1 q11EdgeS005G009082P06LogP0_exact hBridge19
theorem q11EdgeS005G009082P06LogP2_exact : (q11EdgeS005G009082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G009082P06LogP2 := by
  have hBridge1 : q11EdgeS005G009082P06LogP2 = N3.frac (12662311522925821073037404092766926655116835281) (41262077516822317770038061385775362258647433640401) := by simp only [q11EdgeS005G009082P06LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082P06LogP1 = N3.frac (112526936877024343326409) (6423556453929732356800201) := by simp only [q11EdgeS005G009082P06LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082P06LogY = N3.frac (335450349347) (2534473604899) := by simp only [q11EdgeS005G009082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2534473604899 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2534473604899 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6423556453929732356800201 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (335450349347 : Int) * (335450349347 : Int) * (6423556453929732356800201 : Int) = (112526936877024343326409 : Int) * 2534473604899 * 2534473604899 := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082P06LogY * q11EdgeS005G009082P06LogY) = N3.frac (112526936877024343326409) (6423556453929732356800201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P06LogY ^ 2) = (q11EdgeS005G009082P06LogY * q11EdgeS005G009082P06LogY) := pow_two q11EdgeS005G009082P06LogY
  have hBridge10 : (q11EdgeS005G009082P06LogY ^ 2) = N3.frac (112526936877024343326409) (6423556453929732356800201) := hBridge9.trans hBridge8
  have hInt11 : (6423556453929732356800201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6423556453929732356800201 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (41262077516822317770038061385775362258647433640401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (112526936877024343326409 : Int) * (112526936877024343326409 : Int) * (41262077516822317770038061385775362258647433640401 : Int) = (12662311522925821073037404092766926655116835281 : Int) * 6423556453929732356800201 * 6423556453929732356800201 := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082P06LogP1 * (q11EdgeS005G009082P06LogY ^ 2)) = N3.frac (12662311522925821073037404092766926655116835281) (41262077516822317770038061385775362258647433640401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (41262077516822317770038061385775362258647433640401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (41262077516822317770038061385775362258647433640401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (12662311522925821073037404092766926655116835281 : Int) * 41262077516822317770038061385775362258647433640401 = (12662311522925821073037404092766926655116835281 : Int) * 41262077516822317770038061385775362258647433640401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G009082P06LogP1 * (q11EdgeS005G009082P06LogY ^ 2)) = q11EdgeS005G009082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P06LogY ^ 2) 1 q11EdgeS005G009082P06LogP1 q11EdgeS005G009082P06LogP2 q11EdgeS005G009082P06LogP1_exact hBridge19
theorem q11EdgeS005G009082P06LogP3_exact : (q11EdgeS005G009082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G009082P06LogP3 := by
  have hBridge1 : q11EdgeS005G009082P06LogP3 = N3.frac (1424851129457491849021571402155800688150517130536618829128276470235929) (265049284335732903942332358094964339168719156611131715564228613561238520601) := by simp only [q11EdgeS005G009082P06LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082P06LogP2 = N3.frac (12662311522925821073037404092766926655116835281) (41262077516822317770038061385775362258647433640401) := by simp only [q11EdgeS005G009082P06LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082P06LogY = N3.frac (335450349347) (2534473604899) := by simp only [q11EdgeS005G009082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2534473604899 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2534473604899 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6423556453929732356800201 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (335450349347 : Int) * (335450349347 : Int) * (6423556453929732356800201 : Int) = (112526936877024343326409 : Int) * 2534473604899 * 2534473604899 := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082P06LogY * q11EdgeS005G009082P06LogY) = N3.frac (112526936877024343326409) (6423556453929732356800201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P06LogY ^ 2) = (q11EdgeS005G009082P06LogY * q11EdgeS005G009082P06LogY) := pow_two q11EdgeS005G009082P06LogY
  have hBridge10 : (q11EdgeS005G009082P06LogY ^ 2) = N3.frac (112526936877024343326409) (6423556453929732356800201) := hBridge9.trans hBridge8
  have hInt11 : (41262077516822317770038061385775362258647433640401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6423556453929732356800201 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (265049284335732903942332358094964339168719156611131715564228613561238520601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (12662311522925821073037404092766926655116835281 : Int) * (112526936877024343326409 : Int) * (265049284335732903942332358094964339168719156611131715564228613561238520601 : Int) = (1424851129457491849021571402155800688150517130536618829128276470235929 : Int) * 41262077516822317770038061385775362258647433640401 * 6423556453929732356800201 := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082P06LogP2 * (q11EdgeS005G009082P06LogY ^ 2)) = N3.frac (1424851129457491849021571402155800688150517130536618829128276470235929) (265049284335732903942332358094964339168719156611131715564228613561238520601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (265049284335732903942332358094964339168719156611131715564228613561238520601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (265049284335732903942332358094964339168719156611131715564228613561238520601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1424851129457491849021571402155800688150517130536618829128276470235929 : Int) * 265049284335732903942332358094964339168719156611131715564228613561238520601 = (1424851129457491849021571402155800688150517130536618829128276470235929 : Int) * 265049284335732903942332358094964339168719156611131715564228613561238520601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G009082P06LogP2 * (q11EdgeS005G009082P06LogY ^ 2)) = q11EdgeS005G009082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P06LogY ^ 2) 2 q11EdgeS005G009082P06LogP2 q11EdgeS005G009082P06LogP3 q11EdgeS005G009082P06LogP2_exact hBridge19
theorem q11EdgeS005G009082P06LogP4_exact : (q11EdgeS005G009082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G009082P06LogP4 := by
  have hBridge1 : q11EdgeS005G009082P06LogP4 = N3.frac (160334133103620026165720995420905354814831181485225670979358014275527436911500280592886348961) (1702559041004253809396865708855379124566331756265417645291109950185773357813842129089638891379440801) := by simp only [q11EdgeS005G009082P06LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082P06LogP3 = N3.frac (1424851129457491849021571402155800688150517130536618829128276470235929) (265049284335732903942332358094964339168719156611131715564228613561238520601) := by simp only [q11EdgeS005G009082P06LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082P06LogY = N3.frac (335450349347) (2534473604899) := by simp only [q11EdgeS005G009082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2534473604899 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2534473604899 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6423556453929732356800201 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (335450349347 : Int) * (335450349347 : Int) * (6423556453929732356800201 : Int) = (112526936877024343326409 : Int) * 2534473604899 * 2534473604899 := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082P06LogY * q11EdgeS005G009082P06LogY) = N3.frac (112526936877024343326409) (6423556453929732356800201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P06LogY ^ 2) = (q11EdgeS005G009082P06LogY * q11EdgeS005G009082P06LogY) := pow_two q11EdgeS005G009082P06LogY
  have hBridge10 : (q11EdgeS005G009082P06LogY ^ 2) = N3.frac (112526936877024343326409) (6423556453929732356800201) := hBridge9.trans hBridge8
  have hInt11 : (265049284335732903942332358094964339168719156611131715564228613561238520601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6423556453929732356800201 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1702559041004253809396865708855379124566331756265417645291109950185773357813842129089638891379440801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1424851129457491849021571402155800688150517130536618829128276470235929 : Int) * (112526936877024343326409 : Int) * (1702559041004253809396865708855379124566331756265417645291109950185773357813842129089638891379440801 : Int) = (160334133103620026165720995420905354814831181485225670979358014275527436911500280592886348961 : Int) * 265049284335732903942332358094964339168719156611131715564228613561238520601 * 6423556453929732356800201 := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082P06LogP3 * (q11EdgeS005G009082P06LogY ^ 2)) = N3.frac (160334133103620026165720995420905354814831181485225670979358014275527436911500280592886348961) (1702559041004253809396865708855379124566331756265417645291109950185773357813842129089638891379440801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1702559041004253809396865708855379124566331756265417645291109950185773357813842129089638891379440801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1702559041004253809396865708855379124566331756265417645291109950185773357813842129089638891379440801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (160334133103620026165720995420905354814831181485225670979358014275527436911500280592886348961 : Int) * 1702559041004253809396865708855379124566331756265417645291109950185773357813842129089638891379440801 = (160334133103620026165720995420905354814831181485225670979358014275527436911500280592886348961 : Int) * 1702559041004253809396865708855379124566331756265417645291109950185773357813842129089638891379440801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G009082P06LogP3 * (q11EdgeS005G009082P06LogY ^ 2)) = q11EdgeS005G009082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P06LogY ^ 2) 3 q11EdgeS005G009082P06LogP3 q11EdgeS005G009082P06LogP4 q11EdgeS005G009082P06LogP3_exact hBridge19
theorem q11EdgeS005G009082P06LogP5_exact : (q11EdgeS005G009082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G009082P06LogP5 := by
  have hBridge1 : q11EdgeS005G009082P06LogP5 = N3.frac (18041908874983469850679820267438284174358151875793873581599316008286017330064771155700882130945809255233197901011049) (10936484116039290387585443709495557616412454213345603029037142130424152426401436755927909394946733416006132569396977064401001) := by simp only [q11EdgeS005G009082P06LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082P06LogP4 = N3.frac (160334133103620026165720995420905354814831181485225670979358014275527436911500280592886348961) (1702559041004253809396865708855379124566331756265417645291109950185773357813842129089638891379440801) := by simp only [q11EdgeS005G009082P06LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082P06LogY = N3.frac (335450349347) (2534473604899) := by simp only [q11EdgeS005G009082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2534473604899 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2534473604899 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6423556453929732356800201 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (335450349347 : Int) * (335450349347 : Int) * (6423556453929732356800201 : Int) = (112526936877024343326409 : Int) * 2534473604899 * 2534473604899 := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082P06LogY * q11EdgeS005G009082P06LogY) = N3.frac (112526936877024343326409) (6423556453929732356800201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P06LogY ^ 2) = (q11EdgeS005G009082P06LogY * q11EdgeS005G009082P06LogY) := pow_two q11EdgeS005G009082P06LogY
  have hBridge10 : (q11EdgeS005G009082P06LogY ^ 2) = N3.frac (112526936877024343326409) (6423556453929732356800201) := hBridge9.trans hBridge8
  have hInt11 : (1702559041004253809396865708855379124566331756265417645291109950185773357813842129089638891379440801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6423556453929732356800201 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (10936484116039290387585443709495557616412454213345603029037142130424152426401436755927909394946733416006132569396977064401001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (160334133103620026165720995420905354814831181485225670979358014275527436911500280592886348961 : Int) * (112526936877024343326409 : Int) * (10936484116039290387585443709495557616412454213345603029037142130424152426401436755927909394946733416006132569396977064401001 : Int) = (18041908874983469850679820267438284174358151875793873581599316008286017330064771155700882130945809255233197901011049 : Int) * 1702559041004253809396865708855379124566331756265417645291109950185773357813842129089638891379440801 * 6423556453929732356800201 := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082P06LogP4 * (q11EdgeS005G009082P06LogY ^ 2)) = N3.frac (18041908874983469850679820267438284174358151875793873581599316008286017330064771155700882130945809255233197901011049) (10936484116039290387585443709495557616412454213345603029037142130424152426401436755927909394946733416006132569396977064401001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10936484116039290387585443709495557616412454213345603029037142130424152426401436755927909394946733416006132569396977064401001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (10936484116039290387585443709495557616412454213345603029037142130424152426401436755927909394946733416006132569396977064401001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (18041908874983469850679820267438284174358151875793873581599316008286017330064771155700882130945809255233197901011049 : Int) * 10936484116039290387585443709495557616412454213345603029037142130424152426401436755927909394946733416006132569396977064401001 = (18041908874983469850679820267438284174358151875793873581599316008286017330064771155700882130945809255233197901011049 : Int) * 10936484116039290387585443709495557616412454213345603029037142130424152426401436755927909394946733416006132569396977064401001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G009082P06LogP4 * (q11EdgeS005G009082P06LogY ^ 2)) = q11EdgeS005G009082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P06LogY ^ 2) 4 q11EdgeS005G009082P06LogP4 q11EdgeS005G009082P06LogP5 q11EdgeS005G009082P06LogP4_exact hBridge19
theorem q11EdgeS005G009082P06LogP6_exact : (q11EdgeS005G009082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G009082P06LogP6 := by
  have hBridge1 : q11EdgeS005G009082P06LogP6 = N3.frac (2030200741116290196382665907352787571136507521943755656339126587061375635107767423627499899655511441106191291436510000230471178636922493041) (70251123126884187723028520395755170440510462967726137080074677128965035399531213326620969989342123287105556332836503111141354826736989832399101401201) := by simp only [q11EdgeS005G009082P06LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082P06LogP5 = N3.frac (18041908874983469850679820267438284174358151875793873581599316008286017330064771155700882130945809255233197901011049) (10936484116039290387585443709495557616412454213345603029037142130424152426401436755927909394946733416006132569396977064401001) := by simp only [q11EdgeS005G009082P06LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082P06LogY = N3.frac (335450349347) (2534473604899) := by simp only [q11EdgeS005G009082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2534473604899 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2534473604899 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6423556453929732356800201 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (335450349347 : Int) * (335450349347 : Int) * (6423556453929732356800201 : Int) = (112526936877024343326409 : Int) * 2534473604899 * 2534473604899 := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082P06LogY * q11EdgeS005G009082P06LogY) = N3.frac (112526936877024343326409) (6423556453929732356800201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P06LogY ^ 2) = (q11EdgeS005G009082P06LogY * q11EdgeS005G009082P06LogY) := pow_two q11EdgeS005G009082P06LogY
  have hBridge10 : (q11EdgeS005G009082P06LogY ^ 2) = N3.frac (112526936877024343326409) (6423556453929732356800201) := hBridge9.trans hBridge8
  have hInt11 : (10936484116039290387585443709495557616412454213345603029037142130424152426401436755927909394946733416006132569396977064401001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6423556453929732356800201 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (70251123126884187723028520395755170440510462967726137080074677128965035399531213326620969989342123287105556332836503111141354826736989832399101401201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (18041908874983469850679820267438284174358151875793873581599316008286017330064771155700882130945809255233197901011049 : Int) * (112526936877024343326409 : Int) * (70251123126884187723028520395755170440510462967726137080074677128965035399531213326620969989342123287105556332836503111141354826736989832399101401201 : Int) = (2030200741116290196382665907352787571136507521943755656339126587061375635107767423627499899655511441106191291436510000230471178636922493041 : Int) * 10936484116039290387585443709495557616412454213345603029037142130424152426401436755927909394946733416006132569396977064401001 * 6423556453929732356800201 := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082P06LogP5 * (q11EdgeS005G009082P06LogY ^ 2)) = N3.frac (2030200741116290196382665907352787571136507521943755656339126587061375635107767423627499899655511441106191291436510000230471178636922493041) (70251123126884187723028520395755170440510462967726137080074677128965035399531213326620969989342123287105556332836503111141354826736989832399101401201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (70251123126884187723028520395755170440510462967726137080074677128965035399531213326620969989342123287105556332836503111141354826736989832399101401201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (70251123126884187723028520395755170440510462967726137080074677128965035399531213326620969989342123287105556332836503111141354826736989832399101401201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2030200741116290196382665907352787571136507521943755656339126587061375635107767423627499899655511441106191291436510000230471178636922493041 : Int) * 70251123126884187723028520395755170440510462967726137080074677128965035399531213326620969989342123287105556332836503111141354826736989832399101401201 = (2030200741116290196382665907352787571136507521943755656339126587061375635107767423627499899655511441106191291436510000230471178636922493041 : Int) * 70251123126884187723028520395755170440510462967726137080074677128965035399531213326620969989342123287105556332836503111141354826736989832399101401201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G009082P06LogP5 * (q11EdgeS005G009082P06LogY ^ 2)) = q11EdgeS005G009082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P06LogY ^ 2) 5 q11EdgeS005G009082P06LogP5 q11EdgeS005G009082P06LogP6 q11EdgeS005G009082P06LogP5_exact hBridge19
def q11EdgeS005G009082P06LogPositive : QI := ⟨((73192357549 : Rat) / 274877906944), ((292769430215 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G009082P06LogPositive_exact : logPos q11EdgeS005G009082P06LogArgument q11EdgeS005G009082P06LogK = q11EdgeS005G009082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G009082P06LogArgument q11EdgeS005G009082P06LogK q11EdgeS005G009082P06LogDown q11EdgeS005G009082P06LogUp q11EdgeS005G009082P06LogY q11EdgeS005G009082P06LogH0 q11EdgeS005G009082P06LogP6 q11EdgeS005G009082P06LogPositive
    q11EdgeS005G009082P06LogDown_exact q11EdgeS005G009082P06LogUp_exact q11EdgeS005G009082P06LogY_exact q11EdgeS005G009082P06LogH0_exact q11EdgeS005G009082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G009082P06LogDown = N3.frac (1434961977123) (1099511627776) := by simp only [q11EdgeS005G009082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G009082P06LogUp = N3.frac (358740494281) (274877906944) := by simp only [q11EdgeS005G009082P06LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G009082P06LogY = N3.frac (335450349347) (2534473604899) := by simp only [q11EdgeS005G009082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G009082P06LogH0 = N3.frac (38118552004708472535204271864703860386353358281488579833885361287610823526012554399698087192344139868190786396039028672027790668) (37894917462076141192983562453402107140869153849242514495613697481919688157480978359290206053490431286461249352960525528149468465) := by simp only [q11EdgeS005G009082P06LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G009082P06LogP6 = N3.frac (2030200741116290196382665907352787571136507521943755656339126587061375635107767423627499899655511441106191291436510000230471178636922493041) (70251123126884187723028520395755170440510462967726137080074677128965035399531213326620969989342123287105556332836503111141354826736989832399101401201) := by simp only [q11EdgeS005G009082P06LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1434961977123 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G009082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2534473604899 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2534473604899 ≤ (335450349347 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G009082P06LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2534473604899 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (37894917462076141192983562453402107140869153849242514495613697481919688157480978359290206053490431286461249352960525528149468465 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (96043668067458181690200359976525343192121274368361517694189310580323430919292734437291654963294405404199696780469194373374499240979270010035 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (335450349347 : Int) * (38118552004708472535204271864703860386353358281488579833885361287610823526012554399698087192344139868190786396039028672027790668 : Int) * (96043668067458181690200359976525343192121274368361517694189310580323430919292734437291654963294405404199696780469194373374499240979270010035 : Int) = (12786881586581244300825027753021673085301748426911999668467743672278360494779277715286565219999508102632829829397947265078271866473186493796 : Int) * 2534473604899 * 37894917462076141192983562453402107140869153849242514495613697481919688157480978359290206053490431286461249352960525528149468465 := by decide +kernel
  have hBridge21 : (q11EdgeS005G009082P06LogY * q11EdgeS005G009082P06LogH0) = N3.frac (12786881586581244300825027753021673085301748426911999668467743672278360494779277715286565219999508102632829829397947265078271866473186493796) (96043668067458181690200359976525343192121274368361517694189310580323430919292734437291654963294405404199696780469194373374499240979270010035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (96043668067458181690200359976525343192121274368361517694189310580323430919292734437291654963294405404199696780469194373374499240979270010035 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (96043668067458181690200359976525343192121274368361517694189310580323430919292734437291654963294405404199696780469194373374499240979270010035 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (12786881586581244300825027753021673085301748426911999668467743672278360494779277715286565219999508102632829829397947265078271866473186493796 : Int) * (96043668067458181690200359976525343192121274368361517694189310580323430919292734437291654963294405404199696780469194373374499240979270010035 : Int) = (25573763173162488601650055506043346170603496853823999336935487344556720989558555430573130439999016205265659658795894530156543732946372987592 : Int) * 1 * 96043668067458181690200359976525343192121274368361517694189310580323430919292734437291654963294405404199696780469194373374499240979270010035 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G009082P06LogY * q11EdgeS005G009082P06LogH0)) = N3.frac (25573763173162488601650055506043346170603496853823999336935487344556720989558555430573130439999016205265659658795894530156543732946372987592) (96043668067458181690200359976525343192121274368361517694189310580323430919292734437291654963294405404199696780469194373374499240979270010035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2534473604899 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (70251123126884187723028520395755170440510462967726137080074677128965035399531213326620969989342123287105556332836503111141354826736989832399101401201 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (178049617279597676240065532645219752963778718903540304538320700767171520797977020974592439731496024816901314922417050726071658418078972169868460353990140558083699 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (335450349347 : Int) * (2030200741116290196382665907352787571136507521943755656339126587061375635107767423627499899655511441106191291436510000230471178636922493041 : Int) * (178049617279597676240065532645219752963778718903540304538320700767171520797977020974592439731496024816901314922417050726071658418078972169868460353990140558083699 : Int) = (681031547851997853129196514316679326712021062061526103404167288734594266927294580249070983335648757873027284836986369047770607388170493563565626394227 : Int) * 2534473604899 * 70251123126884187723028520395755170440510462967726137080074677128965035399531213326620969989342123287105556332836503111141354826736989832399101401201 := by decide +kernel
  have hBridge31 : (q11EdgeS005G009082P06LogY * q11EdgeS005G009082P06LogP6) = N3.frac (681031547851997853129196514316679326712021062061526103404167288734594266927294580249070983335648757873027284836986369047770607388170493563565626394227) (178049617279597676240065532645219752963778718903540304538320700767171520797977020974592439731496024816901314922417050726071658418078972169868460353990140558083699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2534473604899 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2534473604899 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (6423556453929732356800201 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (335450349347 : Int) * (335450349347 : Int) * (6423556453929732356800201 : Int) = (112526936877024343326409 : Int) * 2534473604899 * 2534473604899 := by decide +kernel
  have hBridge36 : (q11EdgeS005G009082P06LogY * q11EdgeS005G009082P06LogY) = N3.frac (112526936877024343326409) (6423556453929732356800201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G009082P06LogY ^ 2) = (q11EdgeS005G009082P06LogY * q11EdgeS005G009082P06LogY) := pow_two q11EdgeS005G009082P06LogY
  have hBridge38 : (q11EdgeS005G009082P06LogY ^ 2) = N3.frac (112526936877024343326409) (6423556453929732356800201) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (6423556453929732356800201 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (6423556453929732356800201 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 6423556453929732356800201 - (112526936877024343326409 : Int) * 1) * (6423556453929732356800201 : Int) = (6311029517052708013473792 : Int) * 1 * 6423556453929732356800201 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G009082P06LogY ^ 2)) = N3.frac (6311029517052708013473792) (6423556453929732356800201) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (178049617279597676240065532645219752963778718903540304538320700767171520797977020974592439731496024816901314922417050726071658418078972169868460353990140558083699 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (6423556453929732356800201 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (174930569725755036871738936148449482640589653916358659198733681658632430688675601320912352782329120789604249920701865973259565594533240842382582234890760521515008 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (6311029517052708013473792 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (681031547851997853129196514316679326712021062061526103404167288734594266927294580249070983335648757873027284836986369047770607388170493563565626394227 : Int) * 6423556453929732356800201 * (174930569725755036871738936148449482640589653916358659198733681658632430688675601320912352782329120789604249920701865973259565594533240842382582234890760521515008 : Int) = (681031547851997853129196514316679326712021062061526103404167288734594266927294580249070983335648757873027284836986369047770607388170493563565626394227 : Int) * 178049617279597676240065532645219752963778718903540304538320700767171520797977020974592439731496024816901314922417050726071658418078972169868460353990140558083699 * (6311029517052708013473792 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G009082P06LogY * q11EdgeS005G009082P06LogP6) / ((1 : Rat) - (q11EdgeS005G009082P06LogY ^ 2))) = N3.frac (681031547851997853129196514316679326712021062061526103404167288734594266927294580249070983335648757873027284836986369047770607388170493563565626394227) (174930569725755036871738936148449482640589653916358659198733681658632430688675601320912352782329120789604249920701865973259565594533240842382582234890760521515008) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (174930569725755036871738936148449482640589653916358659198733681658632430688675601320912352782329120789604249920701865973259565594533240842382582234890760521515008 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (87465284862877518435869468074224741320294826958179329599366840829316215344337800660456176391164560394802124960350932986629782797266620421191291117445380260757504 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (681031547851997853129196514316679326712021062061526103404167288734594266927294580249070983335648757873027284836986369047770607388170493563565626394227 : Int) * (87465284862877518435869468074224741320294826958179329599366840829316215344337800660456176391164560394802124960350932986629782797266620421191291117445380260757504 : Int) = (681031547851997853129196514316679326712021062061526103404167288734594266927294580249070983335648757873027284836986369047770607388170493563565626394227 : Int) * 1 * 174930569725755036871738936148449482640589653916358659198733681658632430688675601320912352782329120789604249920701865973259565594533240842382582234890760521515008 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G009082P06LogY * q11EdgeS005G009082P06LogP6) / ((1 : Rat) - (q11EdgeS005G009082P06LogY ^ 2)))) = N3.frac (681031547851997853129196514316679326712021062061526103404167288734594266927294580249070983335648757873027284836986369047770607388170493563565626394227) (87465284862877518435869468074224741320294826958179329599366840829316215344337800660456176391164560394802124960350932986629782797266620421191291117445380260757504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G009082P06LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G009082P06LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G009082P06LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G009082P06LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((358740494281 : Int) * 1099511627776 - (1434961977123 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G009082P06LogUp - q11EdgeS005G009082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1434961977123 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1434961977123 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1434961977123 : Int) = (1 : Int) * 1099511627776 * (1434961977123 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G009082P06LogUp - q11EdgeS005G009082P06LogDown) / q11EdgeS005G009082P06LogDown) = N3.frac (1) (1434961977123) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (96043668067458181690200359976525343192121274368361517694189310580323430919292734437291654963294405404199696780469194373374499240979270010035 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (87465284862877518435869468074224741320294826958179329599366840829316215344337800660456176391164560394802124960350932986629782797266620421191291117445380260757504 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (101022404016623533793429235625729576224940525136697125687268701157860228722710159762826883731795067255996454329205327599557399130842946586475941240649414201174917120 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((25573763173162488601650055506043346170603496853823999336935487344556720989558555430573130439999016205265659658795894530156543732946372987592 : Int) * 87465284862877518435869468074224741320294826958179329599366840829316215344337800660456176391164560394802124960350932986629782797266620421191291117445380260757504 - (681031547851997853129196514316679326712021062061526103404167288734594266927294580249070983335648757873027284836986369047770607388170493563565626394227 : Int) * 96043668067458181690200359976525343192121274368361517694189310580323430919292734437291654963294405404199696780469194373374499240979270010035) * (101022404016623533793429235625729576224940525136697125687268701157860228722710159762826883731795067255996454329205327599557399130842946586475941240649414201174917120 : Int) = (26899462373870740238246970697134953744421539330104757762863549916302783912645053900254793691296620509853521920773221152998515931021203242321283392786911022386865959 : Int) * 96043668067458181690200359976525343192121274368361517694189310580323430919292734437291654963294405404199696780469194373374499240979270010035 * 87465284862877518435869468074224741320294826958179329599366840829316215344337800660456176391164560394802124960350932986629782797266620421191291117445380260757504 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G009082P06LogY * q11EdgeS005G009082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G009082P06LogY * q11EdgeS005G009082P06LogP6) / ((1 : Rat) - (q11EdgeS005G009082P06LogY ^ 2))))) = N3.frac (26899462373870740238246970697134953744421539330104757762863549916302783912645053900254793691296620509853521920773221152998515931021203242321283392786911022386865959) (101022404016623533793429235625729576224940525136697125687268701157860228722710159762826883731795067255996454329205327599557399130842946586475941240649414201174917120) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G009082P06LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (101022404016623533793429235625729576224940525136697125687268701157860228722710159762826883731795067255996454329205327599557399130842946586475941240649414201174917120 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (101022404016623533793429235625729576224940525136697125687268701157860228722710159762826883731795067255996454329205327599557399130842946586475941240649414201174917120 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((26899462373870740238246970697134953744421539330104757762863549916302783912645053900254793691296620509853521920773221152998515931021203242321283392786911022386865959 : Int) * 1 + (0 : Int) * 101022404016623533793429235625729576224940525136697125687268701157860228722710159762826883731795067255996454329205327599557399130842946586475941240649414201174917120) * (101022404016623533793429235625729576224940525136697125687268701157860228722710159762826883731795067255996454329205327599557399130842946586475941240649414201174917120 : Int) = (26899462373870740238246970697134953744421539330104757762863549916302783912645053900254793691296620509853521920773221152998515931021203242321283392786911022386865959 : Int) * 101022404016623533793429235625729576224940525136697125687268701157860228722710159762826883731795067255996454329205327599557399130842946586475941240649414201174917120 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G009082P06LogY * q11EdgeS005G009082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G009082P06LogY * q11EdgeS005G009082P06LogP6) / ((1 : Rat) - (q11EdgeS005G009082P06LogY ^ 2))))) + ((q11EdgeS005G009082P06LogK : Rat) * L2.lo)) = N3.frac (26899462373870740238246970697134953744421539330104757762863549916302783912645053900254793691296620509853521920773221152998515931021203242321283392786911022386865959) (101022404016623533793429235625729576224940525136697125687268701157860228722710159762826883731795067255996454329205327599557399130842946586475941240649414201174917120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (96043668067458181690200359976525343192121274368361517694189310580323430919292734437291654963294405404199696780469194373374499240979270010035 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (87465284862877518435869468074224741320294826958179329599366840829316215344337800660456176391164560394802124960350932986629782797266620421191291117445380260757504 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (101022404016623533793429235625729576224940525136697125687268701157860228722710159762826883731795067255996454329205327599557399130842946586475941240649414201174917120 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((25573763173162488601650055506043346170603496853823999336935487344556720989558555430573130439999016205265659658795894530156543732946372987592 : Int) * 87465284862877518435869468074224741320294826958179329599366840829316215344337800660456176391164560394802124960350932986629782797266620421191291117445380260757504 + (681031547851997853129196514316679326712021062061526103404167288734594266927294580249070983335648757873027284836986369047770607388170493563565626394227 : Int) * 96043668067458181690200359976525343192121274368361517694189310580323430919292734437291654963294405404199696780469194373374499240979270010035) * (101022404016623533793429235625729576224940525136697125687268701157860228722710159762826883731795067255996454329205327599557399130842946586475941240649414201174917120 : Int) = (26899462375443923113785085737863397692493068574809526416225675215166410349621966656856844171671974481358870551459914180971954443521553345387957232918747619357530329 : Int) * 96043668067458181690200359976525343192121274368361517694189310580323430919292734437291654963294405404199696780469194373374499240979270010035 * 87465284862877518435869468074224741320294826958179329599366840829316215344337800660456176391164560394802124960350932986629782797266620421191291117445380260757504 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G009082P06LogY * q11EdgeS005G009082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G009082P06LogY * q11EdgeS005G009082P06LogP6) / ((1 : Rat) - (q11EdgeS005G009082P06LogY ^ 2))))) = N3.frac (26899462375443923113785085737863397692493068574809526416225675215166410349621966656856844171671974481358870551459914180971954443521553345387957232918747619357530329) (101022404016623533793429235625729576224940525136697125687268701157860228722710159762826883731795067255996454329205327599557399130842946586475941240649414201174917120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (101022404016623533793429235625729576224940525136697125687268701157860228722710159762826883731795067255996454329205327599557399130842946586475941240649414201174917120 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1434961977123 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (101022404016623533793429235625729576224940525136697125687268701157860228722710159762826883731795067255996454329205327599557399130842946586475941240649414201174917120 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((26899462375443923113785085737863397692493068574809526416225675215166410349621966656856844171671974481358870551459914180971954443521553345387957232918747619357530329 : Int) * 1434961977123 + (1 : Int) * 101022404016623533793429235625729576224940525136697125687268701157860228722710159762826883731795067255996454329205327599557399130842946586475941240649414201174917120) * (101022404016623533793429235625729576224940525136697125687268701157860228722710159762826883731795067255996454329205327599557399130842946586475941240649414201174917120 : Int) = (26899462375514323866994704922880065263656648935637317284411779667535727626323880413341260600021172240655905738938237954194393983808548236037622562020751487827351769 : Int) * 101022404016623533793429235625729576224940525136697125687268701157860228722710159762826883731795067255996454329205327599557399130842946586475941240649414201174917120 * 1434961977123 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G009082P06LogY * q11EdgeS005G009082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G009082P06LogY * q11EdgeS005G009082P06LogP6) / ((1 : Rat) - (q11EdgeS005G009082P06LogY ^ 2))))) + ((q11EdgeS005G009082P06LogUp - q11EdgeS005G009082P06LogDown) / q11EdgeS005G009082P06LogDown)) = N3.frac (26899462375514323866994704922880065263656648935637317284411779667535727626323880413341260600021172240655905738938237954194393983808548236037622562020751487827351769) (101022404016623533793429235625729576224940525136697125687268701157860228722710159762826883731795067255996454329205327599557399130842946586475941240649414201174917120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G009082P06LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (101022404016623533793429235625729576224940525136697125687268701157860228722710159762826883731795067255996454329205327599557399130842946586475941240649414201174917120 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (101022404016623533793429235625729576224940525136697125687268701157860228722710159762826883731795067255996454329205327599557399130842946586475941240649414201174917120 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((26899462375514323866994704922880065263656648935637317284411779667535727626323880413341260600021172240655905738938237954194393983808548236037622562020751487827351769 : Int) * 1 + (0 : Int) * 101022404016623533793429235625729576224940525136697125687268701157860228722710159762826883731795067255996454329205327599557399130842946586475941240649414201174917120) * (101022404016623533793429235625729576224940525136697125687268701157860228722710159762826883731795067255996454329205327599557399130842946586475941240649414201174917120 : Int) = (26899462375514323866994704922880065263656648935637317284411779667535727626323880413341260600021172240655905738938237954194393983808548236037622562020751487827351769 : Int) * 101022404016623533793429235625729576224940525136697125687268701157860228722710159762826883731795067255996454329205327599557399130842946586475941240649414201174917120 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G009082P06LogY * q11EdgeS005G009082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G009082P06LogY * q11EdgeS005G009082P06LogP6) / ((1 : Rat) - (q11EdgeS005G009082P06LogY ^ 2))))) + ((q11EdgeS005G009082P06LogUp - q11EdgeS005G009082P06LogDown) / q11EdgeS005G009082P06LogDown)) + ((q11EdgeS005G009082P06LogK : Rat) * L2.hi)) = N3.frac (26899462375514323866994704922880065263656648935637317284411779667535727626323880413341260600021172240655905738938237954194393983808548236037622562020751487827351769) (101022404016623533793429235625729576224940525136697125687268701157860228722710159762826883731795067255996454329205327599557399130842946586475941240649414201174917120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (101022404016623533793429235625729576224940525136697125687268701157860228722710159762826883731795067255996454329205327599557399130842946586475941240649414201174917120 : Nat) := by decide +kernel
  have hInt113 : (292769430196 : Int) * 101022404016623533793429235625729576224940525136697125687268701157860228722710159762826883731795067255996454329205327599557399130842946586475941240649414201174917120 ≤ (26899462373870740238246970697134953744421539330104757762863549916302783912645053900254793691296620509853521920773221152998515931021203242321283392786911022386865959 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (26899462373870740238246970697134953744421539330104757762863549916302783912645053900254793691296620509853521920773221152998515931021203242321283392786911022386865959 : Int) * 1099511627776 < ((292769430196 : Int)+1) * 101022404016623533793429235625729576224940525136697125687268701157860228722710159762826883731795067255996454329205327599557399130842946586475941240649414201174917120 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G009082P06LogY * q11EdgeS005G009082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G009082P06LogY * q11EdgeS005G009082P06LogP6) / ((1 : Rat) - (q11EdgeS005G009082P06LogY ^ 2))))) + ((q11EdgeS005G009082P06LogK : Rat) * L2.lo))) = N3.frac (292769430196) 1099511627776 := root129_rdn_cert (292769430196 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (101022404016623533793429235625729576224940525136697125687268701157860228722710159762826883731795067255996454329205327599557399130842946586475941240649414201174917120 : Nat) := by decide +kernel
  have hInt117 : ((292769430215 : Int)-1) * 101022404016623533793429235625729576224940525136697125687268701157860228722710159762826883731795067255996454329205327599557399130842946586475941240649414201174917120 < (26899462375514323866994704922880065263656648935637317284411779667535727626323880413341260600021172240655905738938237954194393983808548236037622562020751487827351769 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (26899462375514323866994704922880065263656648935637317284411779667535727626323880413341260600021172240655905738938237954194393983808548236037622562020751487827351769 : Int) * 1099511627776 ≤ (292769430215 : Int) * 101022404016623533793429235625729576224940525136697125687268701157860228722710159762826883731795067255996454329205327599557399130842946586475941240649414201174917120 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G009082P06LogY * q11EdgeS005G009082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G009082P06LogY * q11EdgeS005G009082P06LogP6) / ((1 : Rat) - (q11EdgeS005G009082P06LogY ^ 2))))) + ((q11EdgeS005G009082P06LogUp - q11EdgeS005G009082P06LogDown) / q11EdgeS005G009082P06LogDown)) + ((q11EdgeS005G009082P06LogK : Rat) * L2.hi))) = N3.frac (292769430215) 1099511627776 := root129_rup_cert (292769430215 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G009082P06LogPositive.lo = N3.frac (73192357549) (274877906944) := by simp only [q11EdgeS005G009082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G009082P06LogPositive.hi = N3.frac (292769430215) (1099511627776) := by simp only [q11EdgeS005G009082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (292769430196 : Int) * 274877906944 = (73192357549 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G009082P06LogY * q11EdgeS005G009082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G009082P06LogY * q11EdgeS005G009082P06LogP6) / ((1 : Rat) - (q11EdgeS005G009082P06LogY ^ 2))))) + ((q11EdgeS005G009082P06LogK : Rat) * L2.lo))) = q11EdgeS005G009082P06LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (292769430215 : Int) * 1099511627776 = (292769430215 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G009082P06LogY * q11EdgeS005G009082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G009082P06LogY * q11EdgeS005G009082P06LogP6) / ((1 : Rat) - (q11EdgeS005G009082P06LogY ^ 2))))) + ((q11EdgeS005G009082P06LogUp - q11EdgeS005G009082P06LogDown) / q11EdgeS005G009082P06LogDown)) + ((q11EdgeS005G009082P06LogK : Rat) * L2.hi))) = q11EdgeS005G009082P06LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G009082P06LogValue : QI := ⟨((73192357549 : Rat) / 274877906944), ((292769430215 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G009082P06LogValue_exact : logI q11EdgeS005G009082P06LogArgument = q11EdgeS005G009082P06LogValue := by
  refine q11LogI082_exact q11EdgeS005G009082P06LogArgument q11EdgeS005G009082P06LogK q11EdgeS005G009082P06LogPositive q11EdgeS005G009082P06LogValue q11EdgeS005G009082P06LogK_exact q11EdgeS005G009082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G009082P06LogArgument = N3.frac (37123618539414619523000852146390463670321) (28445248654619148752787401572908025000000) := by simp only [q11EdgeS005G009082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (28445248654619148752787401572908025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 28445248654619148752787401572908025000000 < (37123618539414619523000852146390463670321 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G009082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G009082P06LogPositive.lo = N3.frac (73192357549) (274877906944) := by simp only [q11EdgeS005G009082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G009082P06LogPositive.hi = N3.frac (292769430215) (1099511627776) := by simp only [q11EdgeS005G009082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G009082P06LogValue.lo = N3.frac (73192357549) (274877906944) := by simp only [q11EdgeS005G009082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G009082P06LogValue.hi = N3.frac (292769430215) (1099511627776) := by simp only [q11EdgeS005G009082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (73192357549 : Int) * 274877906944 = (73192357549 : Int) * 274877906944 := by decide +kernel
  have hBridge16 : q11EdgeS005G009082P06LogPositive.lo = q11EdgeS005G009082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (292769430215 : Int) * 1099511627776 = (292769430215 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G009082P06LogPositive.hi = q11EdgeS005G009082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G009082P06AtanMagnitude : Rat := ((1914957312938856787 : Rat) / 64196413006250000000)
def q11EdgeS005G009082P06AtanReduced : Rat := ((1914957312938856787 : Rat) / 64196413006250000000)
def q11EdgeS005G009082P06AtanRatio : Rat := ((1914957312938856787 : Rat) / 64196413006250000000)
def q11EdgeS005G009082P06AtanDown : Rat := ((256234847 : Rat) / 8589934592)
def q11EdgeS005G009082P06AtanUp : Rat := ((32798060417 : Rat) / 1099511627776)
def q11EdgeS005G009082P06AtanIndex : Nat := 0
theorem q11EdgeS005G009082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G009082P06AtanArgument = q11EdgeS005G009082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS005G009082P06AtanArgument = N3.frac (1914957312938856787) (64196413006250000000) := by simp only [q11EdgeS005G009082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (64196413006250000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 64196413006250000000 ≤ (1914957312938856787 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G009082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G009082P06AtanMagnitude = N3.frac (1914957312938856787) (64196413006250000000) := by simp only [q11EdgeS005G009082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (64196413006250000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (64196413006250000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1914957312938856787 : Int) * 64196413006250000000 = (1914957312938856787 : Int) * 64196413006250000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G009082P06AtanArgument = q11EdgeS005G009082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G009082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS005G009082P06AtanMagnitude = q11EdgeS005G009082P06AtanReduced := by
  have hBridge1 : q11EdgeS005G009082P06AtanMagnitude = N3.frac (1914957312938856787) (64196413006250000000) := by simp only [q11EdgeS005G009082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (64196413006250000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (1914957312938856787 : Int) * 1 ≤ (1 : Int) * 64196413006250000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G009082P06AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G009082P06AtanReduced = N3.frac (1914957312938856787) (64196413006250000000) := by simp only [q11EdgeS005G009082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (64196413006250000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (64196413006250000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1914957312938856787 : Int) * 64196413006250000000 = (1914957312938856787 : Int) * 64196413006250000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G009082P06AtanMagnitude = q11EdgeS005G009082P06AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G009082P06AtanIndex_exact : atIdx q11EdgeS005G009082P06AtanReduced = q11EdgeS005G009082P06AtanIndex := by
  have hBridge1 : q11EdgeS005G009082P06AtanReduced = N3.frac (1914957312938856787) (64196413006250000000) := by simp only [q11EdgeS005G009082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (64196413006250000000 : Int) := by decide +kernel
  have hInt11 : 0 < (8 : Int) := by decide +kernel
  have hInt12 : (1914957312938856787 : Int) * 8 < (1 : Int) * 64196413006250000000 := by decide +kernel
  have hBridge13 : q11EdgeS005G009082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS005G009082P06AtanIndex]
theorem q11EdgeS005G009082P06AtanRatio_exact : (q11EdgeS005G009082P06AtanReduced - (q11EdgeS005G009082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS005G009082P06AtanReduced * ((q11EdgeS005G009082P06AtanIndex : Rat) / 4)) = q11EdgeS005G009082P06AtanRatio := by
  have hBridge1 : q11EdgeS005G009082P06AtanReduced = N3.frac (1914957312938856787) (64196413006250000000) := by simp only [q11EdgeS005G009082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS005G009082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS005G009082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS005G009082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G009082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (64196413006250000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (64196413006250000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((1914957312938856787 : Int) * 1 - (0 : Int) * 64196413006250000000) * (64196413006250000000 : Int) = (1914957312938856787 : Int) * 64196413006250000000 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeS005G009082P06AtanReduced - ((q11EdgeS005G009082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (1914957312938856787) (64196413006250000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (64196413006250000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1914957312938856787 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 64196413006250000000 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeS005G009082P06AtanReduced * ((q11EdgeS005G009082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G009082P06AtanReduced * ((q11EdgeS005G009082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (64196413006250000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (64196413006250000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1914957312938856787 : Int) * 1 * (64196413006250000000 : Int) = (1914957312938856787 : Int) * 64196413006250000000 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G009082P06AtanReduced - ((q11EdgeS005G009082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G009082P06AtanReduced * ((q11EdgeS005G009082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1914957312938856787) (64196413006250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G009082P06AtanRatio = N3.frac (1914957312938856787) (64196413006250000000) := by simp only [q11EdgeS005G009082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (64196413006250000000 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (64196413006250000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (1914957312938856787 : Int) * 64196413006250000000 = (1914957312938856787 : Int) * 64196413006250000000 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G009082P06AtanReduced - ((q11EdgeS005G009082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G009082P06AtanReduced * ((q11EdgeS005G009082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G009082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G009082P06AtanDown_exact : rdn q11EdgeS005G009082P06AtanRatio = q11EdgeS005G009082P06AtanDown := by
  have hBridge1 : q11EdgeS005G009082P06AtanRatio = N3.frac (1914957312938856787) (64196413006250000000) := by simp only [q11EdgeS005G009082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (64196413006250000000 : Nat) := by decide +kernel
  have hInt3 : (32798060416 : Int) * 64196413006250000000 ≤ (1914957312938856787 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (1914957312938856787 : Int) * 1099511627776 < ((32798060416 : Int)+1) * 64196413006250000000 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G009082P06AtanRatio) = N3.frac (32798060416) 1099511627776 := root129_rdn_cert (32798060416 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G009082P06AtanDown = N3.frac (256234847) (8589934592) := by simp only [q11EdgeS005G009082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (32798060416 : Int) * 8589934592 = (256234847 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G009082P06AtanRatio) = q11EdgeS005G009082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G009082P06AtanUp_exact : rup q11EdgeS005G009082P06AtanRatio = q11EdgeS005G009082P06AtanUp := by
  have hBridge1 : q11EdgeS005G009082P06AtanRatio = N3.frac (1914957312938856787) (64196413006250000000) := by simp only [q11EdgeS005G009082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (64196413006250000000 : Nat) := by decide +kernel
  have hInt3 : ((32798060417 : Int)-1) * 64196413006250000000 < (1914957312938856787 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (1914957312938856787 : Int) * 1099511627776 ≤ (32798060417 : Int) * 64196413006250000000 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G009082P06AtanRatio) = N3.frac (32798060417) 1099511627776 := root129_rup_cert (32798060417 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G009082P06AtanUp = N3.frac (32798060417) (1099511627776) := by simp only [q11EdgeS005G009082P06AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (32798060417 : Int) * 1099511627776 = (32798060417 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G009082P06AtanRatio) = q11EdgeS005G009082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G009082P06AtanH0 : Rat := ((688779732682802836027165372953785623817394458862132561453089758513167415302871299722779284946776960047 : Rat) / (315 * 2 ^ 330))
def q11EdgeS005G009082P06AtanH1 : Rat := ((3110830700897575326828541365262939526567218645949353061097789995183081598175667857 : Rat) / (315 * 2 ^ 264))
def q11EdgeS005G009082P06AtanH2 : Rat := ((25293199312014095993024326831932288886783671646854389987702447 : Rat) / (315 * 2 ^ 198))
def q11EdgeS005G009082P06AtanH3 : Rat := ((48966773468134147501061868526712595490205 : Rat) / (63 * 2 ^ 132))
def q11EdgeS005G009082P06AtanH4 : Rat := ((73733257506533295493 : Rat) / (9 * 2 ^ 66))
def q11EdgeS005G009082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G009082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G009082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G009082P06AtanP1 : Rat := ((65656296817113409 : Rat) / (1 * 2 ^ 66))
def q11EdgeS005G009082P06AtanP2 : Rat := ((4310749311736896361420451167601281 : Rat) / (1 * 2 ^ 132))
def q11EdgeS005G009082P06AtanP3 : Rat := ((283027836315565007084483219273536251191889070676929 : Rat) / (1 * 2 ^ 198))
def q11EdgeS005G009082P06AtanP4 : Rat := ((18582559628640125686086249951567435378878731320014162485651392840961 : Rat) / (1 * 2 ^ 264))
def q11EdgeS005G009082P06AtanP5 : Rat := ((1220062050599704815626789041896496767147886147474127322841865838108939530331837546049 : Rat) / (1 * 2 ^ 330))
def q11EdgeS005G009082P06AtanP6 : Rat := ((80104756129470258244473183154834858854794987234549412956654020726529176947405797151613452990292871041 : Rat) / (1 * 2 ^ 396))
theorem q11EdgeS005G009082P06AtanH6_exact : hsum (-q11EdgeS005G009082P06AtanDown ^ 2) 6 0 = q11EdgeS005G009082P06AtanH6 := by
  have hBridge1 : q11EdgeS005G009082P06AtanDown = N3.frac (256234847) (8589934592) := by simp only [q11EdgeS005G009082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (256234847 : Int) * (256234847 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (65656296817113409 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS005G009082P06AtanDown * q11EdgeS005G009082P06AtanDown) = N3.frac (65656296817113409) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P06AtanDown ^ 2) = (q11EdgeS005G009082P06AtanDown * q11EdgeS005G009082P06AtanDown) := pow_two q11EdgeS005G009082P06AtanDown
  have hBridge8 : (q11EdgeS005G009082P06AtanDown ^ 2) = N3.frac (65656296817113409) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082P06AtanDown ^ 2)) = N3.frac (-65656296817113409) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (65656296817113409) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082P06AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G009082P06AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G009082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G009082P06AtanH5_exact : hsum (-q11EdgeS005G009082P06AtanDown ^ 2) 5 1 = q11EdgeS005G009082P06AtanH5 := by
  have hBridge1 : q11EdgeS005G009082P06AtanDown = N3.frac (256234847) (8589934592) := by simp only [q11EdgeS005G009082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (256234847 : Int) * (256234847 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (65656296817113409 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS005G009082P06AtanDown * q11EdgeS005G009082P06AtanDown) = N3.frac (65656296817113409) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P06AtanDown ^ 2) = (q11EdgeS005G009082P06AtanDown * q11EdgeS005G009082P06AtanDown) := pow_two q11EdgeS005G009082P06AtanDown
  have hBridge8 : (q11EdgeS005G009082P06AtanDown ^ 2) = N3.frac (65656296817113409) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082P06AtanDown ^ 2)) = N3.frac (-65656296817113409) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (65656296817113409) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082P06AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G009082P06AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G009082P06AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G009082P06AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-65656296817113409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G009082P06AtanDown ^ 2)) * q11EdgeS005G009082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G009082P06AtanDown ^ 2)) * q11EdgeS005G009082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G009082P06AtanDown ^ 2)) * q11EdgeS005G009082P06AtanH6)) = q11EdgeS005G009082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G009082P06AtanDown ^ 2) 5 0 q11EdgeS005G009082P06AtanH6 q11EdgeS005G009082P06AtanH5 q11EdgeS005G009082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d74fa9b8a1200928 : q11EdgeS005G009082P06AtanH4 = N3.frac (73733257506533295493) (((9 * 2 ^ 66 : Nat) : Int)) := by simp only [q11EdgeS005G009082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P06AtanH4_exact : hsum (-q11EdgeS005G009082P06AtanDown ^ 2) 4 2 = q11EdgeS005G009082P06AtanH4 := by
  have hBridge1 : q11EdgeS005G009082P06AtanDown = N3.frac (256234847) (8589934592) := by simp only [q11EdgeS005G009082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (256234847 : Int) * (256234847 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (65656296817113409 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS005G009082P06AtanDown * q11EdgeS005G009082P06AtanDown) = N3.frac (65656296817113409) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P06AtanDown ^ 2) = (q11EdgeS005G009082P06AtanDown * q11EdgeS005G009082P06AtanDown) := pow_two q11EdgeS005G009082P06AtanDown
  have hBridge8 : (q11EdgeS005G009082P06AtanDown ^ 2) = N3.frac (65656296817113409) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082P06AtanDown ^ 2)) = N3.frac (-65656296817113409) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (65656296817113409) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082P06AtanH4 = N3.frac (73733257506533295493) (((9 * 2 ^ 66 : Nat) : Int)) := root158SharedFracBridge_d74fa9b8a1200928
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G009082P06AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G009082P06AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-65656296817113409 : Int) * (1 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (-5968754256101219 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G009082P06AtanDown ^ 2)) * q11EdgeS005G009082P06AtanH5) = N3.frac (-5968754256101219) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 66 : Nat) : Int) + (-5968754256101219 : Int) * 9) * (((9 * 2 ^ 66 : Nat) : Int) : Int) = (73733257506533295493 : Int) * 9 * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G009082P06AtanDown ^ 2)) * q11EdgeS005G009082P06AtanH5)) = N3.frac (73733257506533295493) (((9 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (73733257506533295493 : Int) * ((9 * 2 ^ 66 : Nat) : Int) = (73733257506533295493 : Int) * ((9 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G009082P06AtanDown ^ 2)) * q11EdgeS005G009082P06AtanH5)) = q11EdgeS005G009082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G009082P06AtanDown ^ 2) 4 1 q11EdgeS005G009082P06AtanH5 q11EdgeS005G009082P06AtanH4 q11EdgeS005G009082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_be86fe3b36236868 : q11EdgeS005G009082P06AtanH3 = N3.frac (48966773468134147501061868526712595490205) (((63 * 2 ^ 132 : Nat) : Int)) := by simp only [q11EdgeS005G009082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P06AtanH3_exact : hsum (-q11EdgeS005G009082P06AtanDown ^ 2) 3 3 = q11EdgeS005G009082P06AtanH3 := by
  have hBridge1 : q11EdgeS005G009082P06AtanDown = N3.frac (256234847) (8589934592) := by simp only [q11EdgeS005G009082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (256234847 : Int) * (256234847 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (65656296817113409 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS005G009082P06AtanDown * q11EdgeS005G009082P06AtanDown) = N3.frac (65656296817113409) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P06AtanDown ^ 2) = (q11EdgeS005G009082P06AtanDown * q11EdgeS005G009082P06AtanDown) := pow_two q11EdgeS005G009082P06AtanDown
  have hBridge8 : (q11EdgeS005G009082P06AtanDown ^ 2) = N3.frac (65656296817113409) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082P06AtanDown ^ 2)) = N3.frac (-65656296817113409) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (65656296817113409) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082P06AtanH3 = N3.frac (48966773468134147501061868526712595490205) (((63 * 2 ^ 132 : Nat) : Int)) := root158SharedFracBridge_be86fe3b36236868
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G009082P06AtanH4 = N3.frac (73733257506533295493) (((9 * 2 ^ 66 : Nat) : Int)) := root158SharedFracBridge_d74fa9b8a1200928
  have hInt20 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-65656296817113409 : Int) * (73733257506533295493 : Int) * (((9 * 2 ^ 132 : Nat) : Int) : Int) = (-4841052640141605380582134780289565637 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * ((9 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G009082P06AtanDown ^ 2)) * q11EdgeS005G009082P06AtanH4) = N3.frac (-4841052640141605380582134780289565637) (((9 * 2 ^ 132 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((9 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 132 : Nat) : Int) + (-4841052640141605380582134780289565637 : Int) * 7) * (((63 * 2 ^ 132 : Nat) : Int) : Int) = (48966773468134147501061868526712595490205 : Int) * 7 * ((9 * 2 ^ 132 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G009082P06AtanDown ^ 2)) * q11EdgeS005G009082P06AtanH4)) = N3.frac (48966773468134147501061868526712595490205) (((63 * 2 ^ 132 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (48966773468134147501061868526712595490205 : Int) * ((63 * 2 ^ 132 : Nat) : Int) = (48966773468134147501061868526712595490205 : Int) * ((63 * 2 ^ 132 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G009082P06AtanDown ^ 2)) * q11EdgeS005G009082P06AtanH4)) = q11EdgeS005G009082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G009082P06AtanDown ^ 2) 3 2 q11EdgeS005G009082P06AtanH4 q11EdgeS005G009082P06AtanH3 q11EdgeS005G009082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_221cbd58419e06ba : q11EdgeS005G009082P06AtanH2 = N3.frac (25293199312014095993024326831932288886783671646854389987702447) (((315 * 2 ^ 198 : Nat) : Int)) := by simp only [q11EdgeS005G009082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P06AtanH2_exact : hsum (-q11EdgeS005G009082P06AtanDown ^ 2) 2 4 = q11EdgeS005G009082P06AtanH2 := by
  have hBridge1 : q11EdgeS005G009082P06AtanDown = N3.frac (256234847) (8589934592) := by simp only [q11EdgeS005G009082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (256234847 : Int) * (256234847 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (65656296817113409 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS005G009082P06AtanDown * q11EdgeS005G009082P06AtanDown) = N3.frac (65656296817113409) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P06AtanDown ^ 2) = (q11EdgeS005G009082P06AtanDown * q11EdgeS005G009082P06AtanDown) := pow_two q11EdgeS005G009082P06AtanDown
  have hBridge8 : (q11EdgeS005G009082P06AtanDown ^ 2) = N3.frac (65656296817113409) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082P06AtanDown ^ 2)) = N3.frac (-65656296817113409) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (65656296817113409) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082P06AtanH2 = N3.frac (25293199312014095993024326831932288886783671646854389987702447) (((315 * 2 ^ 198 : Nat) : Int)) := root158SharedFracBridge_221cbd58419e06ba
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G009082P06AtanH3 = N3.frac (48966773468134147501061868526712595490205) (((63 * 2 ^ 132 : Nat) : Int)) := root158SharedFracBridge_be86fe3b36236868
  have hInt20 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-65656296817113409 : Int) * (48966773468134147501061868526712595490205 : Int) * (((63 * 2 ^ 198 : Nat) : Int) : Int) = (-3214977013000169352315224488204420588205101044919433658845 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * ((63 * 2 ^ 132 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G009082P06AtanDown ^ 2)) * q11EdgeS005G009082P06AtanH3) = N3.frac (-3214977013000169352315224488204420588205101044919433658845) (((63 * 2 ^ 198 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((63 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 198 : Nat) : Int) + (-3214977013000169352315224488204420588205101044919433658845 : Int) * 5) * (((315 * 2 ^ 198 : Nat) : Int) : Int) = (25293199312014095993024326831932288886783671646854389987702447 : Int) * 5 * ((63 * 2 ^ 198 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G009082P06AtanDown ^ 2)) * q11EdgeS005G009082P06AtanH3)) = N3.frac (25293199312014095993024326831932288886783671646854389987702447) (((315 * 2 ^ 198 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (25293199312014095993024326831932288886783671646854389987702447 : Int) * ((315 * 2 ^ 198 : Nat) : Int) = (25293199312014095993024326831932288886783671646854389987702447 : Int) * ((315 * 2 ^ 198 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G009082P06AtanDown ^ 2)) * q11EdgeS005G009082P06AtanH3)) = q11EdgeS005G009082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G009082P06AtanDown ^ 2) 2 3 q11EdgeS005G009082P06AtanH3 q11EdgeS005G009082P06AtanH2 q11EdgeS005G009082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_3a754761c71b0e20 : q11EdgeS005G009082P06AtanH1 = N3.frac (3110830700897575326828541365262939526567218645949353061097789995183081598175667857) (((315 * 2 ^ 264 : Nat) : Int)) := by simp only [q11EdgeS005G009082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P06AtanH1_exact : hsum (-q11EdgeS005G009082P06AtanDown ^ 2) 1 5 = q11EdgeS005G009082P06AtanH1 := by
  have hBridge1 : q11EdgeS005G009082P06AtanDown = N3.frac (256234847) (8589934592) := by simp only [q11EdgeS005G009082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (256234847 : Int) * (256234847 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (65656296817113409 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS005G009082P06AtanDown * q11EdgeS005G009082P06AtanDown) = N3.frac (65656296817113409) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P06AtanDown ^ 2) = (q11EdgeS005G009082P06AtanDown * q11EdgeS005G009082P06AtanDown) := pow_two q11EdgeS005G009082P06AtanDown
  have hBridge8 : (q11EdgeS005G009082P06AtanDown ^ 2) = N3.frac (65656296817113409) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082P06AtanDown ^ 2)) = N3.frac (-65656296817113409) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (65656296817113409) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082P06AtanH1 = N3.frac (3110830700897575326828541365262939526567218645949353061097789995183081598175667857) (((315 * 2 ^ 264 : Nat) : Int)) := root158SharedFracBridge_3a754761c71b0e20
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G009082P06AtanH2 = N3.frac (25293199312014095993024326831932288886783671646854389987702447) (((315 * 2 ^ 198 : Nat) : Int)) := root158SharedFracBridge_221cbd58419e06ba
  have hInt20 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-65656296817113409 : Int) * (25293199312014095993024326831932288886783671646854389987702447 : Int) * (((315 * 2 ^ 264 : Nat) : Int) : Int) = (-1660657801484006157046711770591436528678541863065300282829862949623326545811823 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * ((315 * 2 ^ 198 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G009082P06AtanDown ^ 2)) * q11EdgeS005G009082P06AtanH2) = N3.frac (-1660657801484006157046711770591436528678541863065300282829862949623326545811823) (((315 * 2 ^ 264 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((315 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 264 : Nat) : Int) + (-1660657801484006157046711770591436528678541863065300282829862949623326545811823 : Int) * 3) * (((315 * 2 ^ 264 : Nat) : Int) : Int) = (3110830700897575326828541365262939526567218645949353061097789995183081598175667857 : Int) * 3 * ((315 * 2 ^ 264 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G009082P06AtanDown ^ 2)) * q11EdgeS005G009082P06AtanH2)) = N3.frac (3110830700897575326828541365262939526567218645949353061097789995183081598175667857) (((315 * 2 ^ 264 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (3110830700897575326828541365262939526567218645949353061097789995183081598175667857 : Int) * ((315 * 2 ^ 264 : Nat) : Int) = (3110830700897575326828541365262939526567218645949353061097789995183081598175667857 : Int) * ((315 * 2 ^ 264 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G009082P06AtanDown ^ 2)) * q11EdgeS005G009082P06AtanH2)) = q11EdgeS005G009082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G009082P06AtanDown ^ 2) 1 4 q11EdgeS005G009082P06AtanH2 q11EdgeS005G009082P06AtanH1 q11EdgeS005G009082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_491df50dad814ebc : q11EdgeS005G009082P06AtanH0 = N3.frac (688779732682802836027165372953785623817394458862132561453089758513167415302871299722779284946776960047) (((315 * 2 ^ 330 : Nat) : Int)) := by simp only [q11EdgeS005G009082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P06AtanH0_exact : hsum (-q11EdgeS005G009082P06AtanDown ^ 2) 0 6 = q11EdgeS005G009082P06AtanH0 := by
  have hBridge1 : q11EdgeS005G009082P06AtanDown = N3.frac (256234847) (8589934592) := by simp only [q11EdgeS005G009082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (256234847 : Int) * (256234847 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (65656296817113409 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS005G009082P06AtanDown * q11EdgeS005G009082P06AtanDown) = N3.frac (65656296817113409) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P06AtanDown ^ 2) = (q11EdgeS005G009082P06AtanDown * q11EdgeS005G009082P06AtanDown) := pow_two q11EdgeS005G009082P06AtanDown
  have hBridge8 : (q11EdgeS005G009082P06AtanDown ^ 2) = N3.frac (65656296817113409) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082P06AtanDown ^ 2)) = N3.frac (-65656296817113409) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (65656296817113409) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082P06AtanH0 = N3.frac (688779732682802836027165372953785623817394458862132561453089758513167415302871299722779284946776960047) (((315 * 2 ^ 330 : Nat) : Int)) := root158SharedFracBridge_491df50dad814ebc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G009082P06AtanH1 = N3.frac (3110830700897575326828541365262939526567218645949353061097789995183081598175667857) (((315 * 2 ^ 264 : Nat) : Int)) := root158SharedFracBridge_3a754761c71b0e20
  have hInt20 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-65656296817113409 : Int) * (3110830700897575326828541365262939526567218645949353061097789995183081598175667857 : Int) * (((315 * 2 ^ 330 : Nat) : Int) : Int) = (-204245623845920150172828588265106268853911869229356021027982505967779444932116092627365815484994513 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * ((315 * 2 ^ 264 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G009082P06AtanDown ^ 2)) * q11EdgeS005G009082P06AtanH1) = N3.frac (-204245623845920150172828588265106268853911869229356021027982505967779444932116092627365815484994513) (((315 * 2 ^ 330 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((315 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 330 : Nat) : Int) + (-204245623845920150172828588265106268853911869229356021027982505967779444932116092627365815484994513 : Int) * 1) * (((315 * 2 ^ 330 : Nat) : Int) : Int) = (688779732682802836027165372953785623817394458862132561453089758513167415302871299722779284946776960047 : Int) * 1 * ((315 * 2 ^ 330 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G009082P06AtanDown ^ 2)) * q11EdgeS005G009082P06AtanH1)) = N3.frac (688779732682802836027165372953785623817394458862132561453089758513167415302871299722779284946776960047) (((315 * 2 ^ 330 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (688779732682802836027165372953785623817394458862132561453089758513167415302871299722779284946776960047 : Int) * ((315 * 2 ^ 330 : Nat) : Int) = (688779732682802836027165372953785623817394458862132561453089758513167415302871299722779284946776960047 : Int) * ((315 * 2 ^ 330 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G009082P06AtanDown ^ 2)) * q11EdgeS005G009082P06AtanH1)) = q11EdgeS005G009082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G009082P06AtanDown ^ 2) 0 5 q11EdgeS005G009082P06AtanH1 q11EdgeS005G009082P06AtanH0 q11EdgeS005G009082P06AtanH1_exact hBridge33
theorem q11EdgeS005G009082P06AtanP0_exact : (q11EdgeS005G009082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G009082P06AtanP0 := by
  have hBridge1 : q11EdgeS005G009082P06AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G009082P06AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G009082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_cd6eb12a72096ef5 : q11EdgeS005G009082P06AtanP1 = N3.frac (65656296817113409) (((1 * 2 ^ 66 : Nat) : Int)) := by simp only [q11EdgeS005G009082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P06AtanP1_exact : (q11EdgeS005G009082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G009082P06AtanP1 := by
  have hBridge1 : q11EdgeS005G009082P06AtanP1 = N3.frac (65656296817113409) (((1 * 2 ^ 66 : Nat) : Int)) := root158SharedFracBridge_cd6eb12a72096ef5
  have hBridge2 : q11EdgeS005G009082P06AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G009082P06AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082P06AtanDown = N3.frac (256234847) (8589934592) := by simp only [q11EdgeS005G009082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (256234847 : Int) * (256234847 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (65656296817113409 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge8 : (q11EdgeS005G009082P06AtanDown * q11EdgeS005G009082P06AtanDown) = N3.frac (65656296817113409) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P06AtanDown ^ 2) = (q11EdgeS005G009082P06AtanDown * q11EdgeS005G009082P06AtanDown) := pow_two q11EdgeS005G009082P06AtanDown
  have hBridge10 : (q11EdgeS005G009082P06AtanDown ^ 2) = N3.frac (65656296817113409) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (65656296817113409 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (65656296817113409 : Int) * 1 * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G009082P06AtanP0 * (q11EdgeS005G009082P06AtanDown ^ 2)) = N3.frac (65656296817113409) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (65656296817113409 : Int) * ((1 * 2 ^ 66 : Nat) : Int) = (65656296817113409 : Int) * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G009082P06AtanP0 * (q11EdgeS005G009082P06AtanDown ^ 2)) = q11EdgeS005G009082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P06AtanDown ^ 2) 0 q11EdgeS005G009082P06AtanP0 q11EdgeS005G009082P06AtanP1 q11EdgeS005G009082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2a08ba93e787b55c : q11EdgeS005G009082P06AtanP2 = N3.frac (4310749311736896361420451167601281) (((1 * 2 ^ 132 : Nat) : Int)) := by simp only [q11EdgeS005G009082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P06AtanP2_exact : (q11EdgeS005G009082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G009082P06AtanP2 := by
  have hBridge1 : q11EdgeS005G009082P06AtanP2 = N3.frac (4310749311736896361420451167601281) (((1 * 2 ^ 132 : Nat) : Int)) := root158SharedFracBridge_2a08ba93e787b55c
  have hBridge2 : q11EdgeS005G009082P06AtanP1 = N3.frac (65656296817113409) (((1 * 2 ^ 66 : Nat) : Int)) := root158SharedFracBridge_cd6eb12a72096ef5
  have hBridge3 : q11EdgeS005G009082P06AtanDown = N3.frac (256234847) (8589934592) := by simp only [q11EdgeS005G009082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (256234847 : Int) * (256234847 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (65656296817113409 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge8 : (q11EdgeS005G009082P06AtanDown * q11EdgeS005G009082P06AtanDown) = N3.frac (65656296817113409) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P06AtanDown ^ 2) = (q11EdgeS005G009082P06AtanDown * q11EdgeS005G009082P06AtanDown) := pow_two q11EdgeS005G009082P06AtanDown
  have hBridge10 : (q11EdgeS005G009082P06AtanDown ^ 2) = N3.frac (65656296817113409) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (65656296817113409 : Int) * (65656296817113409 : Int) * (((1 * 2 ^ 132 : Nat) : Int) : Int) = (4310749311736896361420451167601281 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G009082P06AtanP1 * (q11EdgeS005G009082P06AtanDown ^ 2)) = N3.frac (4310749311736896361420451167601281) (((1 * 2 ^ 132 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4310749311736896361420451167601281 : Int) * ((1 * 2 ^ 132 : Nat) : Int) = (4310749311736896361420451167601281 : Int) * ((1 * 2 ^ 132 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G009082P06AtanP1 * (q11EdgeS005G009082P06AtanDown ^ 2)) = q11EdgeS005G009082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P06AtanDown ^ 2) 1 q11EdgeS005G009082P06AtanP1 q11EdgeS005G009082P06AtanP2 q11EdgeS005G009082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_79ccdc52153e726c : q11EdgeS005G009082P06AtanP3 = N3.frac (283027836315565007084483219273536251191889070676929) (((1 * 2 ^ 198 : Nat) : Int)) := by simp only [q11EdgeS005G009082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P06AtanP3_exact : (q11EdgeS005G009082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G009082P06AtanP3 := by
  have hBridge1 : q11EdgeS005G009082P06AtanP3 = N3.frac (283027836315565007084483219273536251191889070676929) (((1 * 2 ^ 198 : Nat) : Int)) := root158SharedFracBridge_79ccdc52153e726c
  have hBridge2 : q11EdgeS005G009082P06AtanP2 = N3.frac (4310749311736896361420451167601281) (((1 * 2 ^ 132 : Nat) : Int)) := root158SharedFracBridge_2a08ba93e787b55c
  have hBridge3 : q11EdgeS005G009082P06AtanDown = N3.frac (256234847) (8589934592) := by simp only [q11EdgeS005G009082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (256234847 : Int) * (256234847 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (65656296817113409 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge8 : (q11EdgeS005G009082P06AtanDown * q11EdgeS005G009082P06AtanDown) = N3.frac (65656296817113409) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P06AtanDown ^ 2) = (q11EdgeS005G009082P06AtanDown * q11EdgeS005G009082P06AtanDown) := pow_two q11EdgeS005G009082P06AtanDown
  have hBridge10 : (q11EdgeS005G009082P06AtanDown ^ 2) = N3.frac (65656296817113409) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4310749311736896361420451167601281 : Int) * (65656296817113409 : Int) * (((1 * 2 ^ 198 : Nat) : Int) : Int) = (283027836315565007084483219273536251191889070676929 : Int) * ((1 * 2 ^ 132 : Nat) : Int) * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G009082P06AtanP2 * (q11EdgeS005G009082P06AtanDown ^ 2)) = N3.frac (283027836315565007084483219273536251191889070676929) (((1 * 2 ^ 198 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (283027836315565007084483219273536251191889070676929 : Int) * ((1 * 2 ^ 198 : Nat) : Int) = (283027836315565007084483219273536251191889070676929 : Int) * ((1 * 2 ^ 198 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G009082P06AtanP2 * (q11EdgeS005G009082P06AtanDown ^ 2)) = q11EdgeS005G009082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P06AtanDown ^ 2) 2 q11EdgeS005G009082P06AtanP2 q11EdgeS005G009082P06AtanP3 q11EdgeS005G009082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_30cb7471c8bd115e : q11EdgeS005G009082P06AtanP4 = N3.frac (18582559628640125686086249951567435378878731320014162485651392840961) (((1 * 2 ^ 264 : Nat) : Int)) := by simp only [q11EdgeS005G009082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P06AtanP4_exact : (q11EdgeS005G009082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G009082P06AtanP4 := by
  have hBridge1 : q11EdgeS005G009082P06AtanP4 = N3.frac (18582559628640125686086249951567435378878731320014162485651392840961) (((1 * 2 ^ 264 : Nat) : Int)) := root158SharedFracBridge_30cb7471c8bd115e
  have hBridge2 : q11EdgeS005G009082P06AtanP3 = N3.frac (283027836315565007084483219273536251191889070676929) (((1 * 2 ^ 198 : Nat) : Int)) := root158SharedFracBridge_79ccdc52153e726c
  have hBridge3 : q11EdgeS005G009082P06AtanDown = N3.frac (256234847) (8589934592) := by simp only [q11EdgeS005G009082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (256234847 : Int) * (256234847 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (65656296817113409 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge8 : (q11EdgeS005G009082P06AtanDown * q11EdgeS005G009082P06AtanDown) = N3.frac (65656296817113409) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P06AtanDown ^ 2) = (q11EdgeS005G009082P06AtanDown * q11EdgeS005G009082P06AtanDown) := pow_two q11EdgeS005G009082P06AtanDown
  have hBridge10 : (q11EdgeS005G009082P06AtanDown ^ 2) = N3.frac (65656296817113409) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (283027836315565007084483219273536251191889070676929 : Int) * (65656296817113409 : Int) * (((1 * 2 ^ 264 : Nat) : Int) : Int) = (18582559628640125686086249951567435378878731320014162485651392840961 : Int) * ((1 * 2 ^ 198 : Nat) : Int) * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G009082P06AtanP3 * (q11EdgeS005G009082P06AtanDown ^ 2)) = N3.frac (18582559628640125686086249951567435378878731320014162485651392840961) (((1 * 2 ^ 264 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18582559628640125686086249951567435378878731320014162485651392840961 : Int) * ((1 * 2 ^ 264 : Nat) : Int) = (18582559628640125686086249951567435378878731320014162485651392840961 : Int) * ((1 * 2 ^ 264 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G009082P06AtanP3 * (q11EdgeS005G009082P06AtanDown ^ 2)) = q11EdgeS005G009082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P06AtanDown ^ 2) 3 q11EdgeS005G009082P06AtanP3 q11EdgeS005G009082P06AtanP4 q11EdgeS005G009082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_43edb1cad2cfb9e8 : q11EdgeS005G009082P06AtanP5 = N3.frac (1220062050599704815626789041896496767147886147474127322841865838108939530331837546049) (((1 * 2 ^ 330 : Nat) : Int)) := by simp only [q11EdgeS005G009082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P06AtanP5_exact : (q11EdgeS005G009082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G009082P06AtanP5 := by
  have hBridge1 : q11EdgeS005G009082P06AtanP5 = N3.frac (1220062050599704815626789041896496767147886147474127322841865838108939530331837546049) (((1 * 2 ^ 330 : Nat) : Int)) := root158SharedFracBridge_43edb1cad2cfb9e8
  have hBridge2 : q11EdgeS005G009082P06AtanP4 = N3.frac (18582559628640125686086249951567435378878731320014162485651392840961) (((1 * 2 ^ 264 : Nat) : Int)) := root158SharedFracBridge_30cb7471c8bd115e
  have hBridge3 : q11EdgeS005G009082P06AtanDown = N3.frac (256234847) (8589934592) := by simp only [q11EdgeS005G009082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (256234847 : Int) * (256234847 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (65656296817113409 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge8 : (q11EdgeS005G009082P06AtanDown * q11EdgeS005G009082P06AtanDown) = N3.frac (65656296817113409) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P06AtanDown ^ 2) = (q11EdgeS005G009082P06AtanDown * q11EdgeS005G009082P06AtanDown) := pow_two q11EdgeS005G009082P06AtanDown
  have hBridge10 : (q11EdgeS005G009082P06AtanDown ^ 2) = N3.frac (65656296817113409) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18582559628640125686086249951567435378878731320014162485651392840961 : Int) * (65656296817113409 : Int) * (((1 * 2 ^ 330 : Nat) : Int) : Int) = (1220062050599704815626789041896496767147886147474127322841865838108939530331837546049 : Int) * ((1 * 2 ^ 264 : Nat) : Int) * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G009082P06AtanP4 * (q11EdgeS005G009082P06AtanDown ^ 2)) = N3.frac (1220062050599704815626789041896496767147886147474127322841865838108939530331837546049) (((1 * 2 ^ 330 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1220062050599704815626789041896496767147886147474127322841865838108939530331837546049 : Int) * ((1 * 2 ^ 330 : Nat) : Int) = (1220062050599704815626789041896496767147886147474127322841865838108939530331837546049 : Int) * ((1 * 2 ^ 330 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G009082P06AtanP4 * (q11EdgeS005G009082P06AtanDown ^ 2)) = q11EdgeS005G009082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P06AtanDown ^ 2) 4 q11EdgeS005G009082P06AtanP4 q11EdgeS005G009082P06AtanP5 q11EdgeS005G009082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_08829e66c4d4acde : q11EdgeS005G009082P06AtanP6 = N3.frac (80104756129470258244473183154834858854794987234549412956654020726529176947405797151613452990292871041) (((1 * 2 ^ 396 : Nat) : Int)) := by simp only [q11EdgeS005G009082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P06AtanP6_exact : (q11EdgeS005G009082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G009082P06AtanP6 := by
  have hBridge1 : q11EdgeS005G009082P06AtanP6 = N3.frac (80104756129470258244473183154834858854794987234549412956654020726529176947405797151613452990292871041) (((1 * 2 ^ 396 : Nat) : Int)) := root158SharedFracBridge_08829e66c4d4acde
  have hBridge2 : q11EdgeS005G009082P06AtanP5 = N3.frac (1220062050599704815626789041896496767147886147474127322841865838108939530331837546049) (((1 * 2 ^ 330 : Nat) : Int)) := root158SharedFracBridge_43edb1cad2cfb9e8
  have hBridge3 : q11EdgeS005G009082P06AtanDown = N3.frac (256234847) (8589934592) := by simp only [q11EdgeS005G009082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (256234847 : Int) * (256234847 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (65656296817113409 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge8 : (q11EdgeS005G009082P06AtanDown * q11EdgeS005G009082P06AtanDown) = N3.frac (65656296817113409) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P06AtanDown ^ 2) = (q11EdgeS005G009082P06AtanDown * q11EdgeS005G009082P06AtanDown) := pow_two q11EdgeS005G009082P06AtanDown
  have hBridge10 : (q11EdgeS005G009082P06AtanDown ^ 2) = N3.frac (65656296817113409) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1220062050599704815626789041896496767147886147474127322841865838108939530331837546049 : Int) * (65656296817113409 : Int) * (((1 * 2 ^ 396 : Nat) : Int) : Int) = (80104756129470258244473183154834858854794987234549412956654020726529176947405797151613452990292871041 : Int) * ((1 * 2 ^ 330 : Nat) : Int) * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G009082P06AtanP5 * (q11EdgeS005G009082P06AtanDown ^ 2)) = N3.frac (80104756129470258244473183154834858854794987234549412956654020726529176947405797151613452990292871041) (((1 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (80104756129470258244473183154834858854794987234549412956654020726529176947405797151613452990292871041 : Int) * ((1 * 2 ^ 396 : Nat) : Int) = (80104756129470258244473183154834858854794987234549412956654020726529176947405797151613452990292871041 : Int) * ((1 * 2 ^ 396 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G009082P06AtanP5 * (q11EdgeS005G009082P06AtanDown ^ 2)) = q11EdgeS005G009082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P06AtanDown ^ 2) 5 q11EdgeS005G009082P06AtanP5 q11EdgeS005G009082P06AtanP6 q11EdgeS005G009082P06AtanP5_exact hBridge19
def q11EdgeS005G009082P06AtanSeries : QI := ⟨((169294019930549486350939009568568135517948974541483961414656707317520740453575332617380876753328445999149633988968362947569256201883 : Rat) / (4095 * 2 ^ 429)), ((169294019935712725255845688980953668934435330743709325491081242374248069645287170196980001704425475881625479960508576846139321778533 : Rat) / (4095 * 2 ^ 429))⟩
def q11EdgeS005G009082P06AtanShifted : QI := ⟨((169294019930549486350939009568568135517948974541483961414656707317520740453575332617380876753328445999149633988968362947569256201883 : Rat) / (4095 * 2 ^ 429)), ((169294019935712725255845688980953668934435330743709325491081242374248069645287170196980001704425475881625479960508576846139321778533 : Rat) / (4095 * 2 ^ 429))⟩
def q11EdgeS005G009082P06AtanPositive : QI := ⟨((169294019930549486350939009568568135517948974541483961414656707317520740453575332617380876753328445999149633988968362947569256201883 : Rat) / (4095 * 2 ^ 429)), ((169294019935712725255845688980953668934435330743709325491081242374248069645287170196980001704425475881625479960508576846139321778533 : Rat) / (4095 * 2 ^ 429))⟩
def q11EdgeS005G009082P06AtanValue : QI := ⟨((16394168803 : Rat) / 549755813888), ((4098542201 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_82832fa4b9389d49 : q11EdgeS005G009082P06AtanSeries.lo = N3.frac (169294019930549486350939009568568135517948974541483961414656707317520740453575332617380876753328445999149633988968362947569256201883) (((4095 * 2 ^ 429 : Nat) : Int)) := by simp only [q11EdgeS005G009082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3c03505d191e4c08 : q11EdgeS005G009082P06AtanSeries.hi = N3.frac (169294019935712725255845688980953668934435330743709325491081242374248069645287170196980001704425475881625479960508576846139321778533) (((4095 * 2 ^ 429 : Nat) : Int)) := by simp only [q11EdgeS005G009082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P06AtanSeries_exact : atser q11EdgeS005G009082P06AtanRatio = q11EdgeS005G009082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G009082P06AtanRatio q11EdgeS005G009082P06AtanDown q11EdgeS005G009082P06AtanUp q11EdgeS005G009082P06AtanH0 q11EdgeS005G009082P06AtanP6 q11EdgeS005G009082P06AtanSeries
    q11EdgeS005G009082P06AtanDown_exact q11EdgeS005G009082P06AtanUp_exact q11EdgeS005G009082P06AtanH0_exact q11EdgeS005G009082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G009082P06AtanDown = N3.frac (256234847) (8589934592) := by simp only [q11EdgeS005G009082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G009082P06AtanUp = N3.frac (32798060417) (1099511627776) := by simp only [q11EdgeS005G009082P06AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G009082P06AtanH0 = N3.frac (688779732682802836027165372953785623817394458862132561453089758513167415302871299722779284946776960047) (((315 * 2 ^ 330 : Nat) : Int)) := root158SharedFracBridge_491df50dad814ebc
  have hBridge7 : q11EdgeS005G009082P06AtanP6 = N3.frac (80104756129470258244473183154834858854794987234549412956654020726529176947405797151613452990292871041) (((1 * 2 ^ 396 : Nat) : Int)) := root158SharedFracBridge_08829e66c4d4acde
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (8589934592 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 8589934592 ≤ (256234847 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G009082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((315 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 363 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 363 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (256234847 : Int) * (688779732682802836027165372953785623817394458862132561453089758513167415302871299722779284946776960047 : Int) * (((315 * 2 ^ 363 : Nat) : Int) : Int) = (176489369420678884220586807182511197389649625105186330977650551949888400145516686145157492493106797500768157809 : Int) * 8589934592 * ((315 * 2 ^ 330 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G009082P06AtanDown * q11EdgeS005G009082P06AtanH0) = N3.frac (176489369420678884220586807182511197389649625105186330977650551949888400145516686145157492493106797500768157809) (((315 * 2 ^ 363 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (256234847 : Int) * (80104756129470258244473183154834858854794987234549412956654020726529176947405797151613452990292871041 : Int) * (((1 * 2 ^ 429 : Nat) : Int) : Int) = (20525629930807123812323074681282087368924988770411721942888060632797032496154451480056708930109386296381365727 : Int) * 8589934592 * ((1 * 2 ^ 396 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G009082P06AtanDown * q11EdgeS005G009082P06AtanP6) = N3.frac (20525629930807123812323074681282087368924988770411721942888060632797032496154451480056708930109386296381365727) (((1 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (20525629930807123812323074681282087368924988770411721942888060632797032496154451480056708930109386296381365727 : Int) * 1 * (((13 * 2 ^ 429 : Nat) : Int) : Int) = (20525629930807123812323074681282087368924988770411721942888060632797032496154451480056708930109386296381365727 : Int) * ((1 * 2 ^ 429 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G009082P06AtanDown * q11EdgeS005G009082P06AtanP6) / (13 : Rat)) = N3.frac (20525629930807123812323074681282087368924988770411721942888060632797032496154451480056708930109386296381365727) (((13 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((315 * 2 ^ 363 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 363 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt30 : (((13 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((4095 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : ((176489369420678884220586807182511197389649625105186330977650551949888400145516686145157492493106797500768157809 : Int) * ((13 * 2 ^ 429 : Nat) : Int) - (20525629930807123812323074681282087368924988770411721942888060632797032496154451480056708930109386296381365727 : Int) * ((315 * 2 ^ 363 : Nat) : Int)) * (((4095 * 2 ^ 429 : Nat) : Int) : Int) = (169294019930549486350939009568568135517948974541483961414656707317520740453575332617380876753328445999149633988968362947569256201883 : Int) * ((315 * 2 ^ 363 : Nat) : Int) * ((13 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G009082P06AtanDown * q11EdgeS005G009082P06AtanH0) - ((q11EdgeS005G009082P06AtanDown * q11EdgeS005G009082P06AtanP6) / (13 : Rat))) = N3.frac (169294019930549486350939009568568135517948974541483961414656707317520740453575332617380876753328445999149633988968362947569256201883) (((4095 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((315 * 2 ^ 363 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 363 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt35 : (((13 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((4095 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt37 : ((176489369420678884220586807182511197389649625105186330977650551949888400145516686145157492493106797500768157809 : Int) * ((13 * 2 ^ 429 : Nat) : Int) + (20525629930807123812323074681282087368924988770411721942888060632797032496154451480056708930109386296381365727 : Int) * ((315 * 2 ^ 363 : Nat) : Int)) * (((4095 * 2 ^ 429 : Nat) : Int) : Int) = (169294019930549486363870156424976623519712511590691676457079450242880125277594810816043007225905750431585360614937276314289516609893 : Int) * ((315 * 2 ^ 363 : Nat) : Int) * ((13 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G009082P06AtanDown * q11EdgeS005G009082P06AtanH0) + ((q11EdgeS005G009082P06AtanDown * q11EdgeS005G009082P06AtanP6) / (13 : Rat))) = N3.frac (169294019930549486363870156424976623519712511590691676457079450242880125277594810816043007225905750431585360614937276314289516609893) (((4095 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((32798060417 : Int) * 8589934592 - (256234847 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 8589934592 := by decide +kernel
  have hBridge43 : (q11EdgeS005G009082P06AtanUp - q11EdgeS005G009082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((4095 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((4095 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt47 : ((169294019930549486363870156424976623519712511590691676457079450242880125277594810816043007225905750431585360614937276314289516609893 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 429 : Nat) : Int)) * (((4095 * 2 ^ 429 : Nat) : Int) : Int) = (169294019935712725255845688980953668934435330743709325491081242374248069645287170196980001704425475881625479960508576846139321778533 : Int) * ((4095 * 2 ^ 429 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G009082P06AtanDown * q11EdgeS005G009082P06AtanH0) + ((q11EdgeS005G009082P06AtanDown * q11EdgeS005G009082P06AtanP6) / (13 : Rat))) + (q11EdgeS005G009082P06AtanUp - q11EdgeS005G009082P06AtanDown)) = N3.frac (169294019935712725255845688980953668934435330743709325491081242374248069645287170196980001704425475881625479960508576846139321778533) (((4095 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G009082P06AtanSeries.lo = N3.frac (169294019930549486350939009568568135517948974541483961414656707317520740453575332617380876753328445999149633988968362947569256201883) (((4095 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_82832fa4b9389d49
  have hBridge52 : q11EdgeS005G009082P06AtanSeries.hi = N3.frac (169294019935712725255845688980953668934435330743709325491081242374248069645287170196980001704425475881625479960508576846139321778533) (((4095 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_3c03505d191e4c08
  have hInt53 : (((4095 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt54 : (((4095 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (169294019930549486350939009568568135517948974541483961414656707317520740453575332617380876753328445999149633988968362947569256201883 : Int) * ((4095 * 2 ^ 429 : Nat) : Int) = (169294019930549486350939009568568135517948974541483961414656707317520740453575332617380876753328445999149633988968362947569256201883 : Int) * ((4095 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G009082P06AtanDown * q11EdgeS005G009082P06AtanH0) - ((q11EdgeS005G009082P06AtanDown * q11EdgeS005G009082P06AtanP6) / (13 : Rat))) = q11EdgeS005G009082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((4095 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt58 : (((4095 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (169294019935712725255845688980953668934435330743709325491081242374248069645287170196980001704425475881625479960508576846139321778533 : Int) * ((4095 * 2 ^ 429 : Nat) : Int) = (169294019935712725255845688980953668934435330743709325491081242374248069645287170196980001704425475881625479960508576846139321778533 : Int) * ((4095 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G009082P06AtanDown * q11EdgeS005G009082P06AtanH0) + ((q11EdgeS005G009082P06AtanDown * q11EdgeS005G009082P06AtanP6) / (13 : Rat))) + (q11EdgeS005G009082P06AtanUp - q11EdgeS005G009082P06AtanDown)) = q11EdgeS005G009082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_39f89e997374f57f : q11EdgeS005G009082P06AtanShifted.lo = N3.frac (169294019930549486350939009568568135517948974541483961414656707317520740453575332617380876753328445999149633988968362947569256201883) (((4095 * 2 ^ 429 : Nat) : Int)) := by simp only [q11EdgeS005G009082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_657b4d0685b97c45 : q11EdgeS005G009082P06AtanShifted.hi = N3.frac (169294019935712725255845688980953668934435330743709325491081242374248069645287170196980001704425475881625479960508576846139321778533) (((4095 * 2 ^ 429 : Nat) : Int)) := by simp only [q11EdgeS005G009082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P06AtanShifted_exact : atanS q11EdgeS005G009082P06AtanReduced = q11EdgeS005G009082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G009082P06AtanReduced q11EdgeS005G009082P06AtanRatio q11EdgeS005G009082P06AtanIndex q11EdgeS005G009082P06AtanSeries q11EdgeS005G009082P06AtanShifted
    q11EdgeS005G009082P06AtanIndex_exact q11EdgeS005G009082P06AtanRatio_exact q11EdgeS005G009082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G009082P06AtanSeries.lo = N3.frac (169294019930549486350939009568568135517948974541483961414656707317520740453575332617380876753328445999149633988968362947569256201883) (((4095 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_82832fa4b9389d49
  have hBridge5 : q11EdgeS005G009082P06AtanSeries.hi = N3.frac (169294019935712725255845688980953668934435330743709325491081242374248069645287170196980001704425475881625479960508576846139321778533) (((4095 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_3c03505d191e4c08
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (((4095 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt8 : (((4095 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt9 : ((0 : Int) * ((4095 * 2 ^ 429 : Nat) : Int) + (169294019930549486350939009568568135517948974541483961414656707317520740453575332617380876753328445999149633988968362947569256201883 : Int) * 1) * (((4095 * 2 ^ 429 : Nat) : Int) : Int) = (169294019930549486350939009568568135517948974541483961414656707317520740453575332617380876753328445999149633988968362947569256201883 : Int) * 1 * ((4095 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS005G009082P06AtanSeries.lo) = N3.frac (169294019930549486350939009568568135517948974541483961414656707317520740453575332617380876753328445999149633988968362947569256201883) (((4095 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((4095 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt13 : (((4095 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt14 : ((0 : Int) * ((4095 * 2 ^ 429 : Nat) : Int) + (169294019935712725255845688980953668934435330743709325491081242374248069645287170196980001704425475881625479960508576846139321778533 : Int) * 1) * (((4095 * 2 ^ 429 : Nat) : Int) : Int) = (169294019935712725255845688980953668934435330743709325491081242374248069645287170196980001704425475881625479960508576846139321778533 : Int) * 1 * ((4095 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS005G009082P06AtanSeries.hi) = N3.frac (169294019935712725255845688980953668934435330743709325491081242374248069645287170196980001704425475881625479960508576846139321778533) (((4095 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS005G009082P06AtanShifted.lo = N3.frac (169294019930549486350939009568568135517948974541483961414656707317520740453575332617380876753328445999149633988968362947569256201883) (((4095 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_39f89e997374f57f
  have hBridge17 : q11EdgeS005G009082P06AtanShifted.hi = N3.frac (169294019935712725255845688980953668934435330743709325491081242374248069645287170196980001704425475881625479960508576846139321778533) (((4095 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_657b4d0685b97c45
  have hInt18 : (((4095 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt19 : (((4095 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt20 : (169294019930549486350939009568568135517948974541483961414656707317520740453575332617380876753328445999149633988968362947569256201883 : Int) * ((4095 * 2 ^ 429 : Nat) : Int) = (169294019930549486350939009568568135517948974541483961414656707317520740453575332617380876753328445999149633988968362947569256201883 : Int) * ((4095 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS005G009082P06AtanSeries.lo) = q11EdgeS005G009082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((4095 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt23 : (((4095 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt24 : (169294019935712725255845688980953668934435330743709325491081242374248069645287170196980001704425475881625479960508576846139321778533 : Int) * ((4095 * 2 ^ 429 : Nat) : Int) = (169294019935712725255845688980953668934435330743709325491081242374248069645287170196980001704425475881625479960508576846139321778533 : Int) * ((4095 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS005G009082P06AtanSeries.hi) = q11EdgeS005G009082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS005G009082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_df97a3e8df34e3cc : q11EdgeS005G009082P06AtanPositive.lo = N3.frac (169294019930549486350939009568568135517948974541483961414656707317520740453575332617380876753328445999149633988968362947569256201883) (((4095 * 2 ^ 429 : Nat) : Int)) := by simp only [q11EdgeS005G009082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1930ba5d6d1abf76 : q11EdgeS005G009082P06AtanPositive.hi = N3.frac (169294019935712725255845688980953668934435330743709325491081242374248069645287170196980001704425475881625479960508576846139321778533) (((4095 * 2 ^ 429 : Nat) : Int)) := by simp only [q11EdgeS005G009082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P06AtanPositive_exact : atanP q11EdgeS005G009082P06AtanMagnitude = q11EdgeS005G009082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G009082P06AtanMagnitude q11EdgeS005G009082P06AtanReduced q11EdgeS005G009082P06AtanShifted q11EdgeS005G009082P06AtanPositive
    q11EdgeS005G009082P06AtanReduced_exact q11EdgeS005G009082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G009082P06AtanMagnitude = N3.frac (1914957312938856787) (64196413006250000000) := by simp only [q11EdgeS005G009082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (64196413006250000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (1914957312938856787 : Int) * 1 ≤ (1 : Int) * 64196413006250000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G009082P06AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G009082P06AtanShifted.lo = N3.frac (169294019930549486350939009568568135517948974541483961414656707317520740453575332617380876753328445999149633988968362947569256201883) (((4095 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_39f89e997374f57f
  have hBridge10 : q11EdgeS005G009082P06AtanShifted.hi = N3.frac (169294019935712725255845688980953668934435330743709325491081242374248069645287170196980001704425475881625479960508576846139321778533) (((4095 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_657b4d0685b97c45
  have hBridge11 : q11EdgeS005G009082P06AtanPositive.lo = N3.frac (169294019930549486350939009568568135517948974541483961414656707317520740453575332617380876753328445999149633988968362947569256201883) (((4095 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_df97a3e8df34e3cc
  have hBridge12 : q11EdgeS005G009082P06AtanPositive.hi = N3.frac (169294019935712725255845688980953668934435330743709325491081242374248069645287170196980001704425475881625479960508576846139321778533) (((4095 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_1930ba5d6d1abf76
  have hInt13 : (((4095 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt14 : (((4095 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt15 : (169294019930549486350939009568568135517948974541483961414656707317520740453575332617380876753328445999149633988968362947569256201883 : Int) * ((4095 * 2 ^ 429 : Nat) : Int) = (169294019930549486350939009568568135517948974541483961414656707317520740453575332617380876753328445999149633988968362947569256201883 : Int) * ((4095 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G009082P06AtanShifted.lo = q11EdgeS005G009082P06AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4095 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt18 : (((4095 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt19 : (169294019935712725255845688980953668934435330743709325491081242374248069645287170196980001704425475881625479960508576846139321778533 : Int) * ((4095 * 2 ^ 429 : Nat) : Int) = (169294019935712725255845688980953668934435330743709325491081242374248069645287170196980001704425475881625479960508576846139321778533 : Int) * ((4095 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G009082P06AtanShifted.hi = q11EdgeS005G009082P06AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G009082P06AtanValue_exact : atanI q11EdgeS005G009082P06AtanArgument = q11EdgeS005G009082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G009082P06AtanArgument q11EdgeS005G009082P06AtanMagnitude q11EdgeS005G009082P06AtanPositive q11EdgeS005G009082P06AtanValue
    q11EdgeS005G009082P06AtanMagnitude_exact q11EdgeS005G009082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G009082P06AtanArgument = N3.frac (1914957312938856787) (64196413006250000000) := by simp only [q11EdgeS005G009082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (64196413006250000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 64196413006250000000 ≤ (1914957312938856787 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G009082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G009082P06AtanPositive.lo = N3.frac (169294019930549486350939009568568135517948974541483961414656707317520740453575332617380876753328445999149633988968362947569256201883) (((4095 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_df97a3e8df34e3cc
  have hBridge10 : q11EdgeS005G009082P06AtanPositive.hi = N3.frac (169294019935712725255845688980953668934435330743709325491081242374248069645287170196980001704425475881625479960508576846139321778533) (((4095 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_1930ba5d6d1abf76
  have hInt11 : 0 < ((4095 * 2 ^ 429) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4095 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt12 : (32788337606 : Int) * ((4095 * 2 ^ 429 : Nat) : Int) ≤ (169294019930549486350939009568568135517948974541483961414656707317520740453575332617380876753328445999149633988968362947569256201883 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 28983801519860560028961799310018128135043962640781807709875900449060058791286956047707230044022290075050236897209980239599126970368 rfl
  have hInt13 : (169294019930549486350939009568568135517948974541483961414656707317520740453575332617380876753328445999149633988968362947569256201883 : Int) * 1099511627776 < ((32788337606 : Int)+1) * ((4095 * 2 ^ 429 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5648057397192507864957841242722945754651060949191202629951681040859377068940731507126640366454203496079358267546263833080225461174271 rfl
  have hBridge14 : (rdn q11EdgeS005G009082P06AtanPositive.lo) = N3.frac (32788337606) 1099511627776 := root129_rdn_cert (32788337606 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4095 * 2 ^ 429) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4095 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt16 : ((32788337608 : Int)-1) * ((4095 * 2 ^ 429 : Nat) : Int) < (169294019935712725255845688980953668934435330743709325491081242374248069645287170196980001704425475881625479960508576846139321778533 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 28983815737806889129163779312010307752702540072572776294561178104707836132430337399271356545727885091474485913727927889280135856127 rfl
  have hInt17 : (169294019935712725255845688980953668934435330743709325491081242374248069645287170196980001704425475881625479960508576846139321778533 : Int) * 1099511627776 ≤ (32788337608 : Int) * ((4095 * 2 ^ 429 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5648057382974561535857639262720953575033402371759411661366995763203729291599588125775076239952497901062934018529745885430544452288512 rfl
  have hBridge18 : (rup q11EdgeS005G009082P06AtanPositive.hi) = N3.frac (32788337608) 1099511627776 := root129_rup_cert (32788337608 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G009082P06AtanValue.lo = N3.frac (16394168803) (549755813888) := by simp only [q11EdgeS005G009082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G009082P06AtanValue.hi = N3.frac (4098542201) (137438953472) := by simp only [q11EdgeS005G009082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (32788337606 : Int) * 549755813888 = (16394168803 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G009082P06AtanPositive.lo) = q11EdgeS005G009082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (32788337608 : Int) * 137438953472 = (4098542201 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G009082P06AtanPositive.hi) = q11EdgeS005G009082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G009082P06 : EV := ⟨⟨((310944689 : Rat) / 68719476736), ((1243778757 : Rat) / 274877906944)⟩, ⟨((73192357549 : Rat) / 549755813888), ((292769430215 : Rat) / 2199023255552)⟩, ⟨((16394168803 : Rat) / 549755813888), ((4098542201 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS005G009082P06AtU_exact : edge q11EdgeS005G009082P06U q11EdgeS005G009082Y = q11EdgeS005G009082P06 := by
  refine q11Edge082_exact q11EdgeS005G009082P06U q11EdgeS005G009082Y q11EdgeS005G009082P06LogArgument q11EdgeS005G009082P06AtanArgument q11EdgeS005G009082P06LogValue q11EdgeS005G009082P06AtanValue q11EdgeS005G009082P06
    q11EdgeS005G009082P06LogArgument_exact q11EdgeS005G009082P06AtanArgument_exact q11EdgeS005G009082P06LogValue_exact q11EdgeS005G009082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G009082P06U = N3.frac (5744871938816570361) (168657192715339445000) := by simp only [q11EdgeS005G009082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (168657192715339445000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 168657192715339445000 ≤ (5744871938816570361 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G009082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (33731438543067889 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 33731438543067889 ≤ (38517847803750000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G009082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G009082P06LogValue.lo = N3.frac (73192357549) (274877906944) := by simp only [q11EdgeS005G009082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G009082P06LogValue.hi = N3.frac (292769430215) (1099511627776) := by simp only [q11EdgeS005G009082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (73192357549 : Int) * (549755813888 : Int) = (73192357549 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P06LogValue.lo) = N3.frac (73192357549) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (292769430215 : Int) * (2199023255552 : Int) = (292769430215 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P06LogValue.hi) = N3.frac (292769430215) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G009082P06AtanValue.lo = N3.frac (16394168803) (549755813888) := by simp only [q11EdgeS005G009082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G009082P06AtanValue.hi = N3.frac (4098542201) (137438953472) := by simp only [q11EdgeS005G009082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((73192357549 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-476563456339 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P06LogValue.lo) - (1 : Rat)) = N3.frac (-476563456339) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (92720272249286701288165212160000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (5744871938816570361 : Int) * (-476563456339 : Int) * (92720272249286701288165212160000 : Int) = (-2737796027387356908564144968379 : Int) * 168657192715339445000 * 549755813888 := by decide +kernel
  have hBridge47 : (q11EdgeS005G009082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P06LogValue.lo) - (1 : Rat))) = N3.frac (-2737796027387356908564144968379) (92720272249286701288165212160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (1159003403116083766102065152 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (38517847803750000 : Int) * (16394168803 : Int) * (1159003403116083766102065152 : Int) = (39466756176433769775703125 : Int) * 33731438543067889 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G009082Y * q11EdgeS005G009082P06AtanValue.lo) = N3.frac (39466756176433769775703125) (1159003403116083766102065152) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (92720272249286701288165212160000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1159003403116083766102065152 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (92720272249286701288165212160000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-2737796027387356908564144968379 : Int) * 1159003403116083766102065152 + (39466756176433769775703125 : Int) * 92720272249286701288165212160000) * (92720272249286701288165212160000 : Int) = (419544466727344673492105031621 : Int) * 92720272249286701288165212160000 * 1159003403116083766102065152 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G009082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G009082Y * q11EdgeS005G009082P06AtanValue.lo)) = N3.frac (419544466727344673492105031621) (92720272249286701288165212160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((292769430215 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1906253825337 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1906253825337) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (370881088997146805152660848640000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (5744871938816570361 : Int) * (-1906253825337 : Int) * (370881088997146805152660848640000 : Int) = (-10951184109440275067419065036657 : Int) * 168657192715339445000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G009082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P06LogValue.hi) - (1 : Rat))) = N3.frac (-10951184109440275067419065036657) (370881088997146805152660848640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (22288526983001610886578176 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (38517847803750000 : Int) * (4098542201 : Int) * (22288526983001610886578176 : Int) = (758976080362329524296875 : Int) * 33731438543067889 * 137438953472 := by decide +kernel
  have hBridge72 : (q11EdgeS005G009082Y * q11EdgeS005G009082P06AtanValue.hi) = N3.frac (758976080362329524296875) (22288526983001610886578176) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (370881088997146805152660848640000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (22288526983001610886578176 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (370881088997146805152660848640000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-10951184109440275067419065036657 : Int) * 22288526983001610886578176 + (758976080362329524296875 : Int) * 370881088997146805152660848640000) * (370881088997146805152660848640000 : Int) = (1678177867788888216880934963343 : Int) * 370881088997146805152660848640000 * 22288526983001610886578176 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G009082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G009082Y * q11EdgeS005G009082P06AtanValue.hi)) = N3.frac (1678177867788888216880934963343) (370881088997146805152660848640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (92720272249286701288165212160000 : Nat) := by decide +kernel
  have hInt79 : (4975115024 : Int) * 92720272249286701288165212160000 ≤ (419544466727344673492105031621 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (419544466727344673492105031621 : Int) * 1099511627776 < ((4975115024 : Int)+1) * 92720272249286701288165212160000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G009082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G009082Y * q11EdgeS005G009082P06AtanValue.lo))) = N3.frac (4975115024) 1099511627776 := root129_rdn_cert (4975115024 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (370881088997146805152660848640000 : Nat) := by decide +kernel
  have hInt83 : ((4975115028 : Int)-1) * 370881088997146805152660848640000 < (1678177867788888216880934963343 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (1678177867788888216880934963343 : Int) * 1099511627776 ≤ (4975115028 : Int) * 370881088997146805152660848640000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G009082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G009082Y * q11EdgeS005G009082P06AtanValue.hi))) = N3.frac (4975115028) 1099511627776 := root129_rup_cert (4975115028 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G009082P06.g.lo = N3.frac (310944689) (68719476736) := by simp only [q11EdgeS005G009082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (4975115024 : Int) * 68719476736 = (310944689 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G009082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G009082Y * q11EdgeS005G009082P06AtanValue.lo))) = q11EdgeS005G009082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G009082P06.g.hi = N3.frac (1243778757) (274877906944) := by simp only [q11EdgeS005G009082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (4975115028 : Int) * 274877906944 = (1243778757 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G009082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G009082Y * q11EdgeS005G009082P06AtanValue.hi))) = q11EdgeS005G009082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G009082P06.l.lo = N3.frac (73192357549) (549755813888) := by simp only [q11EdgeS005G009082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (73192357549 : Int) * 549755813888 = (73192357549 : Int) * 549755813888 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P06LogValue.lo) = q11EdgeS005G009082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G009082P06.l.hi = N3.frac (292769430215) (2199023255552) := by simp only [q11EdgeS005G009082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (292769430215 : Int) * 2199023255552 = (292769430215 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P06LogValue.hi) = q11EdgeS005G009082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G009082P06.a.lo = N3.frac (16394168803) (549755813888) := by simp only [q11EdgeS005G009082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (16394168803 : Int) * 549755813888 = (16394168803 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G009082P06AtanValue.lo = q11EdgeS005G009082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G009082P06.a.hi = N3.frac (4098542201) (137438953472) := by simp only [q11EdgeS005G009082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (4098542201 : Int) * 137438953472 = (4098542201 : Int) * 137438953472 := by decide +kernel
  have hBridge115 : q11EdgeS005G009082P06AtanValue.hi = q11EdgeS005G009082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G009082P06_exact : edge (q11EdgeS005G009082X - pinnedEdge 6) q11EdgeS005G009082Y = q11EdgeS005G009082P06 := by
  rw [q11EdgeS005G009082P06U_exact]
  exact q11EdgeS005G009082P06AtU_exact

end Li2Lean.P0.Q11Data
end
