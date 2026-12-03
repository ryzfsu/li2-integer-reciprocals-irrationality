/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G012.Coordinates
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

def q11EdgeS005G012082P07U : Rat := ((-27710169655783680133 : Rat) / 100044978949014805625)
def q11EdgeS005G012082P07LogArgument : Rat := ((13259971387372960816737546489030858897689 : Rat) / 10008997812908815601483903795456531640625)
def q11EdgeS005G012082P07AtanArgument : Rat := ((-27710169655783680133 : Rat) / 111768143426562500000)
theorem q11EdgeS005G012082P07U_exact : q11EdgeS005G012082X - pinnedEdge 7 = q11EdgeS005G012082P07U := by
  have hBridge1 : q11EdgeS005G012082X = N3.frac (678723453294863809561) (800359831592118445000) := by simp only [q11EdgeS005G012082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (100044978949014805625 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((678723453294863809561 : Int) * 32 - (36 : Int) * 800359831592118445000) * (100044978949014805625 : Int) = (-27710169655783680133 : Int) * 800359831592118445000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G012082X - pinnedEdge 7) = N3.frac (-27710169655783680133) (100044978949014805625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G012082P07U = N3.frac (-27710169655783680133) (100044978949014805625) := by simp only [q11EdgeS005G012082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (100044978949014805625 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (100044978949014805625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-27710169655783680133 : Int) * 100044978949014805625 = (-27710169655783680133 : Int) * 100044978949014805625 := by decide +kernel
  have hBridge12 : (q11EdgeS005G012082X - pinnedEdge 7) = q11EdgeS005G012082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G012082P07LogArgument_exact : q11EdgeS005G012082P07U ^ 2 + q11EdgeS005G012082Y ^ 2 = q11EdgeS005G012082P07LogArgument := by
  have hBridge1 : q11EdgeS005G012082P07U = N3.frac (-27710169655783680133) (100044978949014805625) := by simp only [q11EdgeS005G012082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (100044978949014805625 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (100044978949014805625 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (10008997812908815601483903795456531640625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-27710169655783680133 : Int) * (-27710169655783680133 : Int) * (10008997812908815601483903795456531640625 : Int) = (767853502352314637906980082780858897689 : Int) * 100044978949014805625 * 100044978949014805625 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082P07U * q11EdgeS005G012082P07U) = N3.frac (767853502352314637906980082780858897689) (10008997812908815601483903795456531640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P07U ^ 2) = (q11EdgeS005G012082P07U * q11EdgeS005G012082P07U) := pow_two q11EdgeS005G012082P07U
  have hBridge8 : (q11EdgeS005G012082P07U ^ 2) = N3.frac (767853502352314637906980082780858897689) (10008997812908815601483903795456531640625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082Y = N3.frac (178829029482500000) (160071966318423689) := by simp only [q11EdgeS005G012082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (160071966318423689 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (160071966318423689 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (25623034401046567939798793716368721 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (178829029482500000 : Int) * (178829029482500000 : Int) * (25623034401046567939798793716368721 : Int) = (31979821785652854217806250000000000 : Int) * 160071966318423689 * 160071966318423689 := by decide +kernel
  have hBridge14 : (q11EdgeS005G012082Y * q11EdgeS005G012082Y) = N3.frac (31979821785652854217806250000000000) (25623034401046567939798793716368721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G012082Y ^ 2) = (q11EdgeS005G012082Y * q11EdgeS005G012082Y) := pow_two q11EdgeS005G012082Y
  have hBridge16 : (q11EdgeS005G012082Y ^ 2) = N3.frac (31979821785652854217806250000000000) (25623034401046567939798793716368721) := hBridge15.trans hBridge14
  have hInt17 : (10008997812908815601483903795456531640625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (25623034401046567939798793716368721 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (10008997812908815601483903795456531640625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((767853502352314637906980082780858897689 : Int) * 25623034401046567939798793716368721 + (31979821785652854217806250000000000 : Int) * 10008997812908815601483903795456531640625) * (10008997812908815601483903795456531640625 : Int) = (13259971387372960816737546489030858897689 : Int) * 10008997812908815601483903795456531640625 * 25623034401046567939798793716368721 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G012082P07U ^ 2) + (q11EdgeS005G012082Y ^ 2)) = N3.frac (13259971387372960816737546489030858897689) (10008997812908815601483903795456531640625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G012082P07LogArgument = N3.frac (13259971387372960816737546489030858897689) (10008997812908815601483903795456531640625) := by simp only [q11EdgeS005G012082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (10008997812908815601483903795456531640625 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (10008997812908815601483903795456531640625 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (13259971387372960816737546489030858897689 : Int) * 10008997812908815601483903795456531640625 = (13259971387372960816737546489030858897689 : Int) * 10008997812908815601483903795456531640625 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G012082P07U ^ 2) + (q11EdgeS005G012082Y ^ 2)) = q11EdgeS005G012082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G012082P07AtanArgument_exact : q11EdgeS005G012082P07U / q11EdgeS005G012082Y = q11EdgeS005G012082P07AtanArgument := by
  have hBridge1 : q11EdgeS005G012082P07U = N3.frac (-27710169655783680133) (100044978949014805625) := by simp only [q11EdgeS005G012082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082Y = N3.frac (178829029482500000) (160071966318423689) := by simp only [q11EdgeS005G012082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (100044978949014805625 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (160071966318423689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (111768143426562500000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (178829029482500000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-27710169655783680133 : Int) * 160071966318423689 * (111768143426562500000 : Int) = (-27710169655783680133 : Int) * 100044978949014805625 * (178829029482500000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082P07U / q11EdgeS005G012082Y) = N3.frac (-27710169655783680133) (111768143426562500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G012082P07AtanArgument = N3.frac (-27710169655783680133) (111768143426562500000) := by simp only [q11EdgeS005G012082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (111768143426562500000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (111768143426562500000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-27710169655783680133 : Int) * 111768143426562500000 = (-27710169655783680133 : Int) * 111768143426562500000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G012082P07U / q11EdgeS005G012082Y) = q11EdgeS005G012082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G012082P07LogK : Int := 0
def q11EdgeS005G012082P07LogDown : Rat := ((182079827033 : Rat) / 137438953472)
def q11EdgeS005G012082P07LogUp : Rat := ((1456638616265 : Rat) / 1099511627776)
def q11EdgeS005G012082P07LogY : Rat := ((44640873561 : Rat) / 319518780505)
theorem q11EdgeS005G012082P07LogK_exact : logRed q11EdgeS005G012082P07LogArgument = q11EdgeS005G012082P07LogK := by
  have hBridge1 : q11EdgeS005G012082P07LogArgument = N3.frac (13259971387372960816737546489030858897689) (10008997812908815601483903795456531640625) := by simp only [q11EdgeS005G012082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (10008997812908815601483903795456531640625 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-3117333252428383879667521280611198796541 : Int) * 13259971387372960816737546489030858897689 + (4129859003345477139838848255211730869654 : Int) * 10008997812908815601483903795456531640625 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G012082P07LogArgument.num = (13259971387372960816737546489030858897689 : Int) ∧ q11EdgeS005G012082P07LogArgument.den = (10008997812908815601483903795456531640625 : Nat) := N3.canonical hInt2 (-3117333252428383879667521280611198796541) (4129859003345477139838848255211730869654) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 13259971387372960816737546489030858897689 := by decide +kernel
  have hInt6 : (13259971387372960816737546489030858897689 : Nat) < 2 ^ (133 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 13259971387372960816737546489030858897689 = 133 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 10008997812908815601483903795456531640625 := by decide +kernel
  have hInt9 : (10008997812908815601483903795456531640625 : Nat) < 2 ^ (132 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 10008997812908815601483903795456531640625 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (10008997812908815601483903795456531640625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (20017995625817631202967807590913063281250 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (13259971387372960816737546489030858897689 : Int) * 1 * (20017995625817631202967807590913063281250 : Int) = (13259971387372960816737546489030858897689 : Int) * 10008997812908815601483903795456531640625 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G012082P07LogArgument / pow2z (1 : Int)) = N3.frac (13259971387372960816737546489030858897689) (20017995625817631202967807590913063281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (20017995625817631202967807590913063281250 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (13259971387372960816737546489030858897689 : Int) * 3 ≤ (4 : Int) * 20017995625817631202967807590913063281250 := by decide +kernel
  have hBridge42 : (q11EdgeS005G012082P07LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (20017995625817631202967807590913063281250 : Int) := by decide +kernel
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : (13259971387372960816737546489030858897689 : Int) * 3 < (2 : Int) * 20017995625817631202967807590913063281250 := by decide +kernel
  have hBridge46 : (q11EdgeS005G012082P07LogArgument / pow2z (1 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (133 : Int) - 132 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G012082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G012082P07LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 13259971387372960816737546489030858897689 : Int) - (Nat.log2 10008997812908815601483903795456531640625 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS005G012082P07LogArgument 1 he hBridge42 hBridge46
theorem q11EdgeS005G012082P07LogDown_exact : rdn (q11EdgeS005G012082P07LogArgument / pow2z q11EdgeS005G012082P07LogK) = q11EdgeS005G012082P07LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G012082P07LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G012082P07LogK]
  have hBridge8 : pow2z q11EdgeS005G012082P07LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082P07LogArgument = N3.frac (13259971387372960816737546489030858897689) (10008997812908815601483903795456531640625) := by simp only [q11EdgeS005G012082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (10008997812908815601483903795456531640625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (10008997812908815601483903795456531640625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (13259971387372960816737546489030858897689 : Int) * 1 * (10008997812908815601483903795456531640625 : Int) = (13259971387372960816737546489030858897689 : Int) * 10008997812908815601483903795456531640625 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082P07LogArgument / pow2z q11EdgeS005G012082P07LogK) = N3.frac (13259971387372960816737546489030858897689) (10008997812908815601483903795456531640625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (10008997812908815601483903795456531640625 : Nat) := by decide +kernel
  have hInt17 : (1456638616264 : Int) * 10008997812908815601483903795456531640625 ≤ (13259971387372960816737546489030858897689 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (13259971387372960816737546489030858897689 : Int) * 1099511627776 < ((1456638616264 : Int)+1) * 10008997812908815601483903795456531640625 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G012082P07LogArgument / pow2z q11EdgeS005G012082P07LogK)) = N3.frac (1456638616264) 1099511627776 := root129_rdn_cert (1456638616264 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G012082P07LogDown = N3.frac (182079827033) (137438953472) := by simp only [q11EdgeS005G012082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1456638616264 : Int) * 137438953472 = (182079827033 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G012082P07LogArgument / pow2z q11EdgeS005G012082P07LogK)) = q11EdgeS005G012082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G012082P07LogUp_exact : rup (q11EdgeS005G012082P07LogArgument / pow2z q11EdgeS005G012082P07LogK) = q11EdgeS005G012082P07LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G012082P07LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G012082P07LogK]
  have hBridge8 : pow2z q11EdgeS005G012082P07LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082P07LogArgument = N3.frac (13259971387372960816737546489030858897689) (10008997812908815601483903795456531640625) := by simp only [q11EdgeS005G012082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (10008997812908815601483903795456531640625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (10008997812908815601483903795456531640625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (13259971387372960816737546489030858897689 : Int) * 1 * (10008997812908815601483903795456531640625 : Int) = (13259971387372960816737546489030858897689 : Int) * 10008997812908815601483903795456531640625 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082P07LogArgument / pow2z q11EdgeS005G012082P07LogK) = N3.frac (13259971387372960816737546489030858897689) (10008997812908815601483903795456531640625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (10008997812908815601483903795456531640625 : Nat) := by decide +kernel
  have hInt17 : ((1456638616265 : Int)-1) * 10008997812908815601483903795456531640625 < (13259971387372960816737546489030858897689 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (13259971387372960816737546489030858897689 : Int) * 1099511627776 ≤ (1456638616265 : Int) * 10008997812908815601483903795456531640625 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G012082P07LogArgument / pow2z q11EdgeS005G012082P07LogK)) = N3.frac (1456638616265) 1099511627776 := root129_rup_cert (1456638616265 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G012082P07LogUp = N3.frac (1456638616265) (1099511627776) := by simp only [q11EdgeS005G012082P07LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1456638616265 : Int) * 1099511627776 = (1456638616265 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G012082P07LogArgument / pow2z q11EdgeS005G012082P07LogK)) = q11EdgeS005G012082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G012082P07LogY_exact : logCoordinate q11EdgeS005G012082P07LogDown = q11EdgeS005G012082P07LogY := by
  have hBridge1 : q11EdgeS005G012082P07LogDown = N3.frac (182079827033) (137438953472) := by simp only [q11EdgeS005G012082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((182079827033 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (44640873561 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G012082P07LogDown - (1 : Rat)) = N3.frac (44640873561) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((182079827033 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (319518780505 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G012082P07LogDown + (1 : Rat)) = N3.frac (319518780505) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (319518780505 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (319518780505 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (44640873561 : Int) * 137438953472 * (319518780505 : Int) = (44640873561 : Int) * 137438953472 * (319518780505 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G012082P07LogDown - (1 : Rat)) / (q11EdgeS005G012082P07LogDown + (1 : Rat))) = N3.frac (44640873561) (319518780505) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G012082P07LogDown = ((q11EdgeS005G012082P07LogDown - (1 : Rat)) / (q11EdgeS005G012082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G012082P07LogDown = N3.frac (44640873561) (319518780505) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G012082P07LogY = N3.frac (44640873561) (319518780505) := by simp only [q11EdgeS005G012082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (319518780505 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (319518780505 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (44640873561 : Int) * 319518780505 = (44640873561 : Int) * 319518780505 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G012082P07LogDown = q11EdgeS005G012082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G012082P07LogH0 : Rat := ((859616175579742050078926618524531727643238431226716412379415850249958439152325003684937617575527817046383258997805532 : Rat) / 853993617519731748993875611422398041487097997805325798820350835086297052641849987461400550834700457641746553486328125)
def q11EdgeS005G012082P07LogH1 : Rat := ((8464276353270300647416510178781753193217517700922323000476794514566673231055851368210764931501 : Rat) / 25094763070363640275589041453587576091104016630613954247870403612404068392001452746700402734375)
def q11EdgeS005G012082P07LogH2 : Rat := ((16618986900724301204327385654012243561619576445842457856824194322544352 : Rat) / 81934925850912630048089852792911762997141336305984224758617232316828125)
def q11EdgeS005G012082P07LogH3 : Rat := ((116419533646632136608829603009000859537623456087 : Rat) / 802557735496954823542895204085347004309936798125)
def q11EdgeS005G012082P07LogH4 : Rat := ((1140950030380028747991764 : Rat) / 10107132858444834437447475)
def q11EdgeS005G012082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G012082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G012082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G012082P07LogP1 : Rat := ((1992807592289188820721 : Rat) / 102092251095402368055025)
def q11EdgeS005G012082P07LogP2 : Rat := ((3971282099885433818992301601694002678959841 : Rat) / 10422827733726686020037600053056454601427750625)
def q11EdgeS005G012082P07LogP3 : Rat := ((7914001119773845231917697556729443672270957898539483177707665361 : Rat) / 1064089946115748442182985101206646272690147224753041879982041978140625)
def q11EdgeS005G012082P07LogP4 : Rat := ((15771081516870460752210660187048133745798055594564281710947794196414318133829690745281 : Rat) / 108635337966942165695190655643236260134649422643350451289482266720363932432906721847187890625)
def q11EdgeS005G012082P07LogP5 : Rat := ((31428730985431150732901962815533376411315078363696998612010354916085413153456344260049648695435939985767601 : Rat) / 11090826201554957779141241706784390149183090880588646737926634221899961722621428408589617543307798151191513681640625)
def q11EdgeS005G012082P07LogP6 : Rat := ((62631413723781676224257782402682521522592692852253922574390935025763982617887869425550664218917192212437502799911054057159260321 : Rat) / 1132287413424616423197551178791357379077166869720618354044898868985467190869766102575750621734548251137330165666192799299101790332275390625)
theorem q11EdgeS005G012082P07LogH6_exact : hsum (q11EdgeS005G012082P07LogY ^ 2) 6 0 = q11EdgeS005G012082P07LogH6 := by
  have hBridge1 : q11EdgeS005G012082P07LogY = N3.frac (44640873561) (319518780505) := by simp only [q11EdgeS005G012082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (319518780505 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (319518780505 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (102092251095402368055025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (44640873561 : Int) * (44640873561 : Int) * (102092251095402368055025 : Int) = (1992807592289188820721 : Int) * 319518780505 * 319518780505 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082P07LogY * q11EdgeS005G012082P07LogY) = N3.frac (1992807592289188820721) (102092251095402368055025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P07LogY ^ 2) = (q11EdgeS005G012082P07LogY * q11EdgeS005G012082P07LogY) := pow_two q11EdgeS005G012082P07LogY
  have hBridge8 : (q11EdgeS005G012082P07LogY ^ 2) = N3.frac (1992807592289188820721) (102092251095402368055025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082P07LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G012082P07LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G012082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G012082P07LogH5_exact : hsum (q11EdgeS005G012082P07LogY ^ 2) 5 1 = q11EdgeS005G012082P07LogH5 := by
  have hBridge1 : q11EdgeS005G012082P07LogY = N3.frac (44640873561) (319518780505) := by simp only [q11EdgeS005G012082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (319518780505 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (319518780505 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (102092251095402368055025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (44640873561 : Int) * (44640873561 : Int) * (102092251095402368055025 : Int) = (1992807592289188820721 : Int) * 319518780505 * 319518780505 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082P07LogY * q11EdgeS005G012082P07LogY) = N3.frac (1992807592289188820721) (102092251095402368055025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P07LogY ^ 2) = (q11EdgeS005G012082P07LogY * q11EdgeS005G012082P07LogY) := pow_two q11EdgeS005G012082P07LogY
  have hBridge8 : (q11EdgeS005G012082P07LogY ^ 2) = N3.frac (1992807592289188820721) (102092251095402368055025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082P07LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G012082P07LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G012082P07LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G012082P07LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (102092251095402368055025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1992807592289188820721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 102092251095402368055025 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G012082P07LogY ^ 2) * q11EdgeS005G012082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G012082P07LogY ^ 2) * q11EdgeS005G012082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G012082P07LogY ^ 2) * q11EdgeS005G012082P07LogH6)) = q11EdgeS005G012082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G012082P07LogY ^ 2) 5 0 q11EdgeS005G012082P07LogH6 q11EdgeS005G012082P07LogH5 q11EdgeS005G012082P07LogH6_exact hBridge32
theorem q11EdgeS005G012082P07LogH4_exact : hsum (q11EdgeS005G012082P07LogY ^ 2) 4 2 = q11EdgeS005G012082P07LogH4 := by
  have hBridge1 : q11EdgeS005G012082P07LogY = N3.frac (44640873561) (319518780505) := by simp only [q11EdgeS005G012082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (319518780505 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (319518780505 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (102092251095402368055025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (44640873561 : Int) * (44640873561 : Int) * (102092251095402368055025 : Int) = (1992807592289188820721 : Int) * 319518780505 * 319518780505 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082P07LogY * q11EdgeS005G012082P07LogY) = N3.frac (1992807592289188820721) (102092251095402368055025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P07LogY ^ 2) = (q11EdgeS005G012082P07LogY * q11EdgeS005G012082P07LogY) := pow_two q11EdgeS005G012082P07LogY
  have hBridge8 : (q11EdgeS005G012082P07LogY ^ 2) = N3.frac (1992807592289188820721) (102092251095402368055025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082P07LogH4 = N3.frac (1140950030380028747991764) (10107132858444834437447475) := by simp only [q11EdgeS005G012082P07LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G012082P07LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G012082P07LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (102092251095402368055025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1123014762049426048605275 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1992807592289188820721 : Int) * (1 : Int) * (1123014762049426048605275 : Int) = (1992807592289188820721 : Int) * 102092251095402368055025 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G012082P07LogY ^ 2) * q11EdgeS005G012082P07LogH5) = N3.frac (1992807592289188820721) (1123014762049426048605275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1123014762049426048605275 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (10107132858444834437447475 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1123014762049426048605275 + (1992807592289188820721 : Int) * 9) * (10107132858444834437447475 : Int) = (1140950030380028747991764 : Int) * 9 * 1123014762049426048605275 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G012082P07LogY ^ 2) * q11EdgeS005G012082P07LogH5)) = N3.frac (1140950030380028747991764) (10107132858444834437447475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10107132858444834437447475 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (10107132858444834437447475 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1140950030380028747991764 : Int) * 10107132858444834437447475 = (1140950030380028747991764 : Int) * 10107132858444834437447475 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G012082P07LogY ^ 2) * q11EdgeS005G012082P07LogH5)) = q11EdgeS005G012082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G012082P07LogY ^ 2) 4 1 q11EdgeS005G012082P07LogH5 q11EdgeS005G012082P07LogH4 q11EdgeS005G012082P07LogH5_exact hBridge32
theorem q11EdgeS005G012082P07LogH3_exact : hsum (q11EdgeS005G012082P07LogY ^ 2) 3 3 = q11EdgeS005G012082P07LogH3 := by
  have hBridge1 : q11EdgeS005G012082P07LogY = N3.frac (44640873561) (319518780505) := by simp only [q11EdgeS005G012082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (319518780505 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (319518780505 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (102092251095402368055025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (44640873561 : Int) * (44640873561 : Int) * (102092251095402368055025 : Int) = (1992807592289188820721 : Int) * 319518780505 * 319518780505 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082P07LogY * q11EdgeS005G012082P07LogY) = N3.frac (1992807592289188820721) (102092251095402368055025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P07LogY ^ 2) = (q11EdgeS005G012082P07LogY * q11EdgeS005G012082P07LogY) := pow_two q11EdgeS005G012082P07LogY
  have hBridge8 : (q11EdgeS005G012082P07LogY ^ 2) = N3.frac (1992807592289188820721) (102092251095402368055025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082P07LogH3 = N3.frac (116419533646632136608829603009000859537623456087) (802557735496954823542895204085347004309936798125) := by simp only [q11EdgeS005G012082P07LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G012082P07LogH4 = N3.frac (1140950030380028747991764) (10107132858444834437447475) := by simp only [q11EdgeS005G012082P07LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (102092251095402368055025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (10107132858444834437447475 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (114651105070993546220413600583621000615705256875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1992807592289188820721 : Int) * (1140950030380028747991764 : Int) * (114651105070993546220413600583621000615705256875 : Int) = (252632653662655769773714632197122703131171316 : Int) * 102092251095402368055025 * 10107132858444834437447475 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G012082P07LogY ^ 2) * q11EdgeS005G012082P07LogH4) = N3.frac (252632653662655769773714632197122703131171316) (114651105070993546220413600583621000615705256875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (114651105070993546220413600583621000615705256875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (802557735496954823542895204085347004309936798125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 114651105070993546220413600583621000615705256875 + (252632653662655769773714632197122703131171316 : Int) * 7) * (802557735496954823542895204085347004309936798125 : Int) = (116419533646632136608829603009000859537623456087 : Int) * 7 * 114651105070993546220413600583621000615705256875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G012082P07LogY ^ 2) * q11EdgeS005G012082P07LogH4)) = N3.frac (116419533646632136608829603009000859537623456087) (802557735496954823542895204085347004309936798125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (802557735496954823542895204085347004309936798125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (802557735496954823542895204085347004309936798125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (116419533646632136608829603009000859537623456087 : Int) * 802557735496954823542895204085347004309936798125 = (116419533646632136608829603009000859537623456087 : Int) * 802557735496954823542895204085347004309936798125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G012082P07LogY ^ 2) * q11EdgeS005G012082P07LogH4)) = q11EdgeS005G012082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G012082P07LogY ^ 2) 3 2 q11EdgeS005G012082P07LogH4 q11EdgeS005G012082P07LogH3 q11EdgeS005G012082P07LogH4_exact hBridge32
theorem q11EdgeS005G012082P07LogH2_exact : hsum (q11EdgeS005G012082P07LogY ^ 2) 2 4 = q11EdgeS005G012082P07LogH2 := by
  have hBridge1 : q11EdgeS005G012082P07LogY = N3.frac (44640873561) (319518780505) := by simp only [q11EdgeS005G012082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (319518780505 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (319518780505 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (102092251095402368055025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (44640873561 : Int) * (44640873561 : Int) * (102092251095402368055025 : Int) = (1992807592289188820721 : Int) * 319518780505 * 319518780505 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082P07LogY * q11EdgeS005G012082P07LogY) = N3.frac (1992807592289188820721) (102092251095402368055025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P07LogY ^ 2) = (q11EdgeS005G012082P07LogY * q11EdgeS005G012082P07LogY) := pow_two q11EdgeS005G012082P07LogY
  have hBridge8 : (q11EdgeS005G012082P07LogY ^ 2) = N3.frac (1992807592289188820721) (102092251095402368055025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082P07LogH2 = N3.frac (16618986900724301204327385654012243561619576445842457856824194322544352) (81934925850912630048089852792911762997141336305984224758617232316828125) := by simp only [q11EdgeS005G012082P07LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G012082P07LogH3 = N3.frac (116419533646632136608829603009000859537623456087) (802557735496954823542895204085347004309936798125) := by simp only [q11EdgeS005G012082P07LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (102092251095402368055025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (802557735496954823542895204085347004309936798125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (81934925850912630048089852792911762997141336305984224758617232316828125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1992807592289188820721 : Int) * (116419533646632136608829603009000859537623456087 : Int) * (81934925850912630048089852792911762997141336305984224758617232316828125 : Int) = (232001730541775194709415095429890962191309184645612905100747859178727 : Int) * 102092251095402368055025 * 802557735496954823542895204085347004309936798125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G012082P07LogY ^ 2) * q11EdgeS005G012082P07LogH3) = N3.frac (232001730541775194709415095429890962191309184645612905100747859178727) (81934925850912630048089852792911762997141336305984224758617232316828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (81934925850912630048089852792911762997141336305984224758617232316828125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (81934925850912630048089852792911762997141336305984224758617232316828125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 81934925850912630048089852792911762997141336305984224758617232316828125 + (232001730541775194709415095429890962191309184645612905100747859178727 : Int) * 5) * (81934925850912630048089852792911762997141336305984224758617232316828125 : Int) = (16618986900724301204327385654012243561619576445842457856824194322544352 : Int) * 5 * 81934925850912630048089852792911762997141336305984224758617232316828125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G012082P07LogY ^ 2) * q11EdgeS005G012082P07LogH3)) = N3.frac (16618986900724301204327385654012243561619576445842457856824194322544352) (81934925850912630048089852792911762997141336305984224758617232316828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (81934925850912630048089852792911762997141336305984224758617232316828125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (81934925850912630048089852792911762997141336305984224758617232316828125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (16618986900724301204327385654012243561619576445842457856824194322544352 : Int) * 81934925850912630048089852792911762997141336305984224758617232316828125 = (16618986900724301204327385654012243561619576445842457856824194322544352 : Int) * 81934925850912630048089852792911762997141336305984224758617232316828125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G012082P07LogY ^ 2) * q11EdgeS005G012082P07LogH3)) = q11EdgeS005G012082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G012082P07LogY ^ 2) 2 3 q11EdgeS005G012082P07LogH3 q11EdgeS005G012082P07LogH2 q11EdgeS005G012082P07LogH3_exact hBridge32
theorem q11EdgeS005G012082P07LogH1_exact : hsum (q11EdgeS005G012082P07LogY ^ 2) 1 5 = q11EdgeS005G012082P07LogH1 := by
  have hBridge1 : q11EdgeS005G012082P07LogY = N3.frac (44640873561) (319518780505) := by simp only [q11EdgeS005G012082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (319518780505 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (319518780505 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (102092251095402368055025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (44640873561 : Int) * (44640873561 : Int) * (102092251095402368055025 : Int) = (1992807592289188820721 : Int) * 319518780505 * 319518780505 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082P07LogY * q11EdgeS005G012082P07LogY) = N3.frac (1992807592289188820721) (102092251095402368055025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P07LogY ^ 2) = (q11EdgeS005G012082P07LogY * q11EdgeS005G012082P07LogY) := pow_two q11EdgeS005G012082P07LogY
  have hBridge8 : (q11EdgeS005G012082P07LogY ^ 2) = N3.frac (1992807592289188820721) (102092251095402368055025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082P07LogH1 = N3.frac (8464276353270300647416510178781753193217517700922323000476794514566673231055851368210764931501) (25094763070363640275589041453587576091104016630613954247870403612404068392001452746700402734375) := by simp only [q11EdgeS005G012082P07LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G012082P07LogH2 = N3.frac (16618986900724301204327385654012243561619576445842457856824194322544352) (81934925850912630048089852792911762997141336305984224758617232316828125) := by simp only [q11EdgeS005G012082P07LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (102092251095402368055025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (81934925850912630048089852792911762997141336305984224758617232316828125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (8364921023454546758529680484529192030368005543537984749290134537468022797333817582233467578125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1992807592289188820721 : Int) * (16618986900724301204327385654012243561619576445842457856824194322544352 : Int) * (8364921023454546758529680484529192030368005543537984749290134537468022797333817582233467578125 : Int) = (33118443271917962962276564750853720949837385794779417062219992366216811240677928659099117792 : Int) * 102092251095402368055025 * 81934925850912630048089852792911762997141336305984224758617232316828125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G012082P07LogY ^ 2) * q11EdgeS005G012082P07LogH2) = N3.frac (33118443271917962962276564750853720949837385794779417062219992366216811240677928659099117792) (8364921023454546758529680484529192030368005543537984749290134537468022797333817582233467578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (8364921023454546758529680484529192030368005543537984749290134537468022797333817582233467578125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (25094763070363640275589041453587576091104016630613954247870403612404068392001452746700402734375 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 8364921023454546758529680484529192030368005543537984749290134537468022797333817582233467578125 + (33118443271917962962276564750853720949837385794779417062219992366216811240677928659099117792 : Int) * 3) * (25094763070363640275589041453587576091104016630613954247870403612404068392001452746700402734375 : Int) = (8464276353270300647416510178781753193217517700922323000476794514566673231055851368210764931501 : Int) * 3 * 8364921023454546758529680484529192030368005543537984749290134537468022797333817582233467578125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G012082P07LogY ^ 2) * q11EdgeS005G012082P07LogH2)) = N3.frac (8464276353270300647416510178781753193217517700922323000476794514566673231055851368210764931501) (25094763070363640275589041453587576091104016630613954247870403612404068392001452746700402734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (25094763070363640275589041453587576091104016630613954247870403612404068392001452746700402734375 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (25094763070363640275589041453587576091104016630613954247870403612404068392001452746700402734375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8464276353270300647416510178781753193217517700922323000476794514566673231055851368210764931501 : Int) * 25094763070363640275589041453587576091104016630613954247870403612404068392001452746700402734375 = (8464276353270300647416510178781753193217517700922323000476794514566673231055851368210764931501 : Int) * 25094763070363640275589041453587576091104016630613954247870403612404068392001452746700402734375 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G012082P07LogY ^ 2) * q11EdgeS005G012082P07LogH2)) = q11EdgeS005G012082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G012082P07LogY ^ 2) 1 4 q11EdgeS005G012082P07LogH2 q11EdgeS005G012082P07LogH1 q11EdgeS005G012082P07LogH2_exact hBridge32
theorem q11EdgeS005G012082P07LogH0_exact : hsum (q11EdgeS005G012082P07LogY ^ 2) 0 6 = q11EdgeS005G012082P07LogH0 := by
  have hBridge1 : q11EdgeS005G012082P07LogY = N3.frac (44640873561) (319518780505) := by simp only [q11EdgeS005G012082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (319518780505 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (319518780505 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (102092251095402368055025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (44640873561 : Int) * (44640873561 : Int) * (102092251095402368055025 : Int) = (1992807592289188820721 : Int) * 319518780505 * 319518780505 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082P07LogY * q11EdgeS005G012082P07LogY) = N3.frac (1992807592289188820721) (102092251095402368055025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P07LogY ^ 2) = (q11EdgeS005G012082P07LogY * q11EdgeS005G012082P07LogY) := pow_two q11EdgeS005G012082P07LogY
  have hBridge8 : (q11EdgeS005G012082P07LogY ^ 2) = N3.frac (1992807592289188820721) (102092251095402368055025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082P07LogH0 = N3.frac (859616175579742050078926618524531727643238431226716412379415850249958439152325003684937617575527817046383258997805532) (853993617519731748993875611422398041487097997805325798820350835086297052641849987461400550834700457641746553486328125) := by simp only [q11EdgeS005G012082P07LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G012082P07LogH1 = N3.frac (8464276353270300647416510178781753193217517700922323000476794514566673231055851368210764931501) (25094763070363640275589041453587576091104016630613954247870403612404068392001452746700402734375) := by simp only [q11EdgeS005G012082P07LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (102092251095402368055025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (25094763070363640275589041453587576091104016630613954247870403612404068392001452746700402734375 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (853993617519731748993875611422398041487097997805325798820350835086297052641849987461400550834700457641746553486328125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1992807592289188820721 : Int) * (8464276353270300647416510178781753193217517700922323000476794514566673231055851368210764931501 : Int) * (853993617519731748993875611422398041487097997805325798820350835086297052641849987461400550834700457641746553486328125 : Int) = (5622558060010301085051007102133686156140433421390613559065015163661386510475016223537066740827359404636705511477407 : Int) * 102092251095402368055025 * 25094763070363640275589041453587576091104016630613954247870403612404068392001452746700402734375 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G012082P07LogY ^ 2) * q11EdgeS005G012082P07LogH1) = N3.frac (5622558060010301085051007102133686156140433421390613559065015163661386510475016223537066740827359404636705511477407) (853993617519731748993875611422398041487097997805325798820350835086297052641849987461400550834700457641746553486328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (853993617519731748993875611422398041487097997805325798820350835086297052641849987461400550834700457641746553486328125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (853993617519731748993875611422398041487097997805325798820350835086297052641849987461400550834700457641746553486328125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 853993617519731748993875611422398041487097997805325798820350835086297052641849987461400550834700457641746553486328125 + (5622558060010301085051007102133686156140433421390613559065015163661386510475016223537066740827359404636705511477407 : Int) * 1) * (853993617519731748993875611422398041487097997805325798820350835086297052641849987461400550834700457641746553486328125 : Int) = (859616175579742050078926618524531727643238431226716412379415850249958439152325003684937617575527817046383258997805532 : Int) * 1 * 853993617519731748993875611422398041487097997805325798820350835086297052641849987461400550834700457641746553486328125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G012082P07LogY ^ 2) * q11EdgeS005G012082P07LogH1)) = N3.frac (859616175579742050078926618524531727643238431226716412379415850249958439152325003684937617575527817046383258997805532) (853993617519731748993875611422398041487097997805325798820350835086297052641849987461400550834700457641746553486328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (853993617519731748993875611422398041487097997805325798820350835086297052641849987461400550834700457641746553486328125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (853993617519731748993875611422398041487097997805325798820350835086297052641849987461400550834700457641746553486328125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (859616175579742050078926618524531727643238431226716412379415850249958439152325003684937617575527817046383258997805532 : Int) * 853993617519731748993875611422398041487097997805325798820350835086297052641849987461400550834700457641746553486328125 = (859616175579742050078926618524531727643238431226716412379415850249958439152325003684937617575527817046383258997805532 : Int) * 853993617519731748993875611422398041487097997805325798820350835086297052641849987461400550834700457641746553486328125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G012082P07LogY ^ 2) * q11EdgeS005G012082P07LogH1)) = q11EdgeS005G012082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G012082P07LogY ^ 2) 0 5 q11EdgeS005G012082P07LogH1 q11EdgeS005G012082P07LogH0 q11EdgeS005G012082P07LogH1_exact hBridge32
theorem q11EdgeS005G012082P07LogP0_exact : (q11EdgeS005G012082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G012082P07LogP0 := by
  have hBridge1 : q11EdgeS005G012082P07LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G012082P07LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G012082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G012082P07LogP1_exact : (q11EdgeS005G012082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G012082P07LogP1 := by
  have hBridge1 : q11EdgeS005G012082P07LogP1 = N3.frac (1992807592289188820721) (102092251095402368055025) := by simp only [q11EdgeS005G012082P07LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082P07LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G012082P07LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082P07LogY = N3.frac (44640873561) (319518780505) := by simp only [q11EdgeS005G012082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (319518780505 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (319518780505 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (102092251095402368055025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (44640873561 : Int) * (44640873561 : Int) * (102092251095402368055025 : Int) = (1992807592289188820721 : Int) * 319518780505 * 319518780505 := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082P07LogY * q11EdgeS005G012082P07LogY) = N3.frac (1992807592289188820721) (102092251095402368055025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P07LogY ^ 2) = (q11EdgeS005G012082P07LogY * q11EdgeS005G012082P07LogY) := pow_two q11EdgeS005G012082P07LogY
  have hBridge10 : (q11EdgeS005G012082P07LogY ^ 2) = N3.frac (1992807592289188820721) (102092251095402368055025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (102092251095402368055025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (102092251095402368055025 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (1992807592289188820721 : Int) * (102092251095402368055025 : Int) = (1992807592289188820721 : Int) * 1 * 102092251095402368055025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082P07LogP0 * (q11EdgeS005G012082P07LogY ^ 2)) = N3.frac (1992807592289188820721) (102092251095402368055025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (102092251095402368055025 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (102092251095402368055025 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1992807592289188820721 : Int) * 102092251095402368055025 = (1992807592289188820721 : Int) * 102092251095402368055025 := by decide +kernel
  have hBridge19 : (q11EdgeS005G012082P07LogP0 * (q11EdgeS005G012082P07LogY ^ 2)) = q11EdgeS005G012082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P07LogY ^ 2) 0 q11EdgeS005G012082P07LogP0 q11EdgeS005G012082P07LogP1 q11EdgeS005G012082P07LogP0_exact hBridge19
theorem q11EdgeS005G012082P07LogP2_exact : (q11EdgeS005G012082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G012082P07LogP2 := by
  have hBridge1 : q11EdgeS005G012082P07LogP2 = N3.frac (3971282099885433818992301601694002678959841) (10422827733726686020037600053056454601427750625) := by simp only [q11EdgeS005G012082P07LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082P07LogP1 = N3.frac (1992807592289188820721) (102092251095402368055025) := by simp only [q11EdgeS005G012082P07LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082P07LogY = N3.frac (44640873561) (319518780505) := by simp only [q11EdgeS005G012082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (319518780505 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (319518780505 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (102092251095402368055025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (44640873561 : Int) * (44640873561 : Int) * (102092251095402368055025 : Int) = (1992807592289188820721 : Int) * 319518780505 * 319518780505 := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082P07LogY * q11EdgeS005G012082P07LogY) = N3.frac (1992807592289188820721) (102092251095402368055025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P07LogY ^ 2) = (q11EdgeS005G012082P07LogY * q11EdgeS005G012082P07LogY) := pow_two q11EdgeS005G012082P07LogY
  have hBridge10 : (q11EdgeS005G012082P07LogY ^ 2) = N3.frac (1992807592289188820721) (102092251095402368055025) := hBridge9.trans hBridge8
  have hInt11 : (102092251095402368055025 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (102092251095402368055025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (10422827733726686020037600053056454601427750625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1992807592289188820721 : Int) * (1992807592289188820721 : Int) * (10422827733726686020037600053056454601427750625 : Int) = (3971282099885433818992301601694002678959841 : Int) * 102092251095402368055025 * 102092251095402368055025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082P07LogP1 * (q11EdgeS005G012082P07LogY ^ 2)) = N3.frac (3971282099885433818992301601694002678959841) (10422827733726686020037600053056454601427750625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10422827733726686020037600053056454601427750625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (10422827733726686020037600053056454601427750625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3971282099885433818992301601694002678959841 : Int) * 10422827733726686020037600053056454601427750625 = (3971282099885433818992301601694002678959841 : Int) * 10422827733726686020037600053056454601427750625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G012082P07LogP1 * (q11EdgeS005G012082P07LogY ^ 2)) = q11EdgeS005G012082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P07LogY ^ 2) 1 q11EdgeS005G012082P07LogP1 q11EdgeS005G012082P07LogP2 q11EdgeS005G012082P07LogP1_exact hBridge19
theorem q11EdgeS005G012082P07LogP3_exact : (q11EdgeS005G012082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G012082P07LogP3 := by
  have hBridge1 : q11EdgeS005G012082P07LogP3 = N3.frac (7914001119773845231917697556729443672270957898539483177707665361) (1064089946115748442182985101206646272690147224753041879982041978140625) := by simp only [q11EdgeS005G012082P07LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082P07LogP2 = N3.frac (3971282099885433818992301601694002678959841) (10422827733726686020037600053056454601427750625) := by simp only [q11EdgeS005G012082P07LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082P07LogY = N3.frac (44640873561) (319518780505) := by simp only [q11EdgeS005G012082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (319518780505 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (319518780505 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (102092251095402368055025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (44640873561 : Int) * (44640873561 : Int) * (102092251095402368055025 : Int) = (1992807592289188820721 : Int) * 319518780505 * 319518780505 := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082P07LogY * q11EdgeS005G012082P07LogY) = N3.frac (1992807592289188820721) (102092251095402368055025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P07LogY ^ 2) = (q11EdgeS005G012082P07LogY * q11EdgeS005G012082P07LogY) := pow_two q11EdgeS005G012082P07LogY
  have hBridge10 : (q11EdgeS005G012082P07LogY ^ 2) = N3.frac (1992807592289188820721) (102092251095402368055025) := hBridge9.trans hBridge8
  have hInt11 : (10422827733726686020037600053056454601427750625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (102092251095402368055025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1064089946115748442182985101206646272690147224753041879982041978140625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3971282099885433818992301601694002678959841 : Int) * (1992807592289188820721 : Int) * (1064089946115748442182985101206646272690147224753041879982041978140625 : Int) = (7914001119773845231917697556729443672270957898539483177707665361 : Int) * 10422827733726686020037600053056454601427750625 * 102092251095402368055025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082P07LogP2 * (q11EdgeS005G012082P07LogY ^ 2)) = N3.frac (7914001119773845231917697556729443672270957898539483177707665361) (1064089946115748442182985101206646272690147224753041879982041978140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1064089946115748442182985101206646272690147224753041879982041978140625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1064089946115748442182985101206646272690147224753041879982041978140625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (7914001119773845231917697556729443672270957898539483177707665361 : Int) * 1064089946115748442182985101206646272690147224753041879982041978140625 = (7914001119773845231917697556729443672270957898539483177707665361 : Int) * 1064089946115748442182985101206646272690147224753041879982041978140625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G012082P07LogP2 * (q11EdgeS005G012082P07LogY ^ 2)) = q11EdgeS005G012082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P07LogY ^ 2) 2 q11EdgeS005G012082P07LogP2 q11EdgeS005G012082P07LogP3 q11EdgeS005G012082P07LogP2_exact hBridge19
theorem q11EdgeS005G012082P07LogP4_exact : (q11EdgeS005G012082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G012082P07LogP4 := by
  have hBridge1 : q11EdgeS005G012082P07LogP4 = N3.frac (15771081516870460752210660187048133745798055594564281710947794196414318133829690745281) (108635337966942165695190655643236260134649422643350451289482266720363932432906721847187890625) := by simp only [q11EdgeS005G012082P07LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082P07LogP3 = N3.frac (7914001119773845231917697556729443672270957898539483177707665361) (1064089946115748442182985101206646272690147224753041879982041978140625) := by simp only [q11EdgeS005G012082P07LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082P07LogY = N3.frac (44640873561) (319518780505) := by simp only [q11EdgeS005G012082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (319518780505 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (319518780505 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (102092251095402368055025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (44640873561 : Int) * (44640873561 : Int) * (102092251095402368055025 : Int) = (1992807592289188820721 : Int) * 319518780505 * 319518780505 := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082P07LogY * q11EdgeS005G012082P07LogY) = N3.frac (1992807592289188820721) (102092251095402368055025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P07LogY ^ 2) = (q11EdgeS005G012082P07LogY * q11EdgeS005G012082P07LogY) := pow_two q11EdgeS005G012082P07LogY
  have hBridge10 : (q11EdgeS005G012082P07LogY ^ 2) = N3.frac (1992807592289188820721) (102092251095402368055025) := hBridge9.trans hBridge8
  have hInt11 : (1064089946115748442182985101206646272690147224753041879982041978140625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (102092251095402368055025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (108635337966942165695190655643236260134649422643350451289482266720363932432906721847187890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7914001119773845231917697556729443672270957898539483177707665361 : Int) * (1992807592289188820721 : Int) * (108635337966942165695190655643236260134649422643350451289482266720363932432906721847187890625 : Int) = (15771081516870460752210660187048133745798055594564281710947794196414318133829690745281 : Int) * 1064089946115748442182985101206646272690147224753041879982041978140625 * 102092251095402368055025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082P07LogP3 * (q11EdgeS005G012082P07LogY ^ 2)) = N3.frac (15771081516870460752210660187048133745798055594564281710947794196414318133829690745281) (108635337966942165695190655643236260134649422643350451289482266720363932432906721847187890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (108635337966942165695190655643236260134649422643350451289482266720363932432906721847187890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (108635337966942165695190655643236260134649422643350451289482266720363932432906721847187890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (15771081516870460752210660187048133745798055594564281710947794196414318133829690745281 : Int) * 108635337966942165695190655643236260134649422643350451289482266720363932432906721847187890625 = (15771081516870460752210660187048133745798055594564281710947794196414318133829690745281 : Int) * 108635337966942165695190655643236260134649422643350451289482266720363932432906721847187890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G012082P07LogP3 * (q11EdgeS005G012082P07LogY ^ 2)) = q11EdgeS005G012082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P07LogY ^ 2) 3 q11EdgeS005G012082P07LogP3 q11EdgeS005G012082P07LogP4 q11EdgeS005G012082P07LogP3_exact hBridge19
theorem q11EdgeS005G012082P07LogP5_exact : (q11EdgeS005G012082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G012082P07LogP5 := by
  have hBridge1 : q11EdgeS005G012082P07LogP5 = N3.frac (31428730985431150732901962815533376411315078363696998612010354916085413153456344260049648695435939985767601) (11090826201554957779141241706784390149183090880588646737926634221899961722621428408589617543307798151191513681640625) := by simp only [q11EdgeS005G012082P07LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082P07LogP4 = N3.frac (15771081516870460752210660187048133745798055594564281710947794196414318133829690745281) (108635337966942165695190655643236260134649422643350451289482266720363932432906721847187890625) := by simp only [q11EdgeS005G012082P07LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082P07LogY = N3.frac (44640873561) (319518780505) := by simp only [q11EdgeS005G012082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (319518780505 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (319518780505 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (102092251095402368055025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (44640873561 : Int) * (44640873561 : Int) * (102092251095402368055025 : Int) = (1992807592289188820721 : Int) * 319518780505 * 319518780505 := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082P07LogY * q11EdgeS005G012082P07LogY) = N3.frac (1992807592289188820721) (102092251095402368055025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P07LogY ^ 2) = (q11EdgeS005G012082P07LogY * q11EdgeS005G012082P07LogY) := pow_two q11EdgeS005G012082P07LogY
  have hBridge10 : (q11EdgeS005G012082P07LogY ^ 2) = N3.frac (1992807592289188820721) (102092251095402368055025) := hBridge9.trans hBridge8
  have hInt11 : (108635337966942165695190655643236260134649422643350451289482266720363932432906721847187890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (102092251095402368055025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (11090826201554957779141241706784390149183090880588646737926634221899961722621428408589617543307798151191513681640625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (15771081516870460752210660187048133745798055594564281710947794196414318133829690745281 : Int) * (1992807592289188820721 : Int) * (11090826201554957779141241706784390149183090880588646737926634221899961722621428408589617543307798151191513681640625 : Int) = (31428730985431150732901962815533376411315078363696998612010354916085413153456344260049648695435939985767601 : Int) * 108635337966942165695190655643236260134649422643350451289482266720363932432906721847187890625 * 102092251095402368055025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082P07LogP4 * (q11EdgeS005G012082P07LogY ^ 2)) = N3.frac (31428730985431150732901962815533376411315078363696998612010354916085413153456344260049648695435939985767601) (11090826201554957779141241706784390149183090880588646737926634221899961722621428408589617543307798151191513681640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11090826201554957779141241706784390149183090880588646737926634221899961722621428408589617543307798151191513681640625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (11090826201554957779141241706784390149183090880588646737926634221899961722621428408589617543307798151191513681640625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (31428730985431150732901962815533376411315078363696998612010354916085413153456344260049648695435939985767601 : Int) * 11090826201554957779141241706784390149183090880588646737926634221899961722621428408589617543307798151191513681640625 = (31428730985431150732901962815533376411315078363696998612010354916085413153456344260049648695435939985767601 : Int) * 11090826201554957779141241706784390149183090880588646737926634221899961722621428408589617543307798151191513681640625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G012082P07LogP4 * (q11EdgeS005G012082P07LogY ^ 2)) = q11EdgeS005G012082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P07LogY ^ 2) 4 q11EdgeS005G012082P07LogP4 q11EdgeS005G012082P07LogP5 q11EdgeS005G012082P07LogP4_exact hBridge19
theorem q11EdgeS005G012082P07LogP6_exact : (q11EdgeS005G012082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G012082P07LogP6 := by
  have hBridge1 : q11EdgeS005G012082P07LogP6 = N3.frac (62631413723781676224257782402682521522592692852253922574390935025763982617887869425550664218917192212437502799911054057159260321) (1132287413424616423197551178791357379077166869720618354044898868985467190869766102575750621734548251137330165666192799299101790332275390625) := by simp only [q11EdgeS005G012082P07LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082P07LogP5 = N3.frac (31428730985431150732901962815533376411315078363696998612010354916085413153456344260049648695435939985767601) (11090826201554957779141241706784390149183090880588646737926634221899961722621428408589617543307798151191513681640625) := by simp only [q11EdgeS005G012082P07LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082P07LogY = N3.frac (44640873561) (319518780505) := by simp only [q11EdgeS005G012082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (319518780505 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (319518780505 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (102092251095402368055025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (44640873561 : Int) * (44640873561 : Int) * (102092251095402368055025 : Int) = (1992807592289188820721 : Int) * 319518780505 * 319518780505 := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082P07LogY * q11EdgeS005G012082P07LogY) = N3.frac (1992807592289188820721) (102092251095402368055025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P07LogY ^ 2) = (q11EdgeS005G012082P07LogY * q11EdgeS005G012082P07LogY) := pow_two q11EdgeS005G012082P07LogY
  have hBridge10 : (q11EdgeS005G012082P07LogY ^ 2) = N3.frac (1992807592289188820721) (102092251095402368055025) := hBridge9.trans hBridge8
  have hInt11 : (11090826201554957779141241706784390149183090880588646737926634221899961722621428408589617543307798151191513681640625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (102092251095402368055025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1132287413424616423197551178791357379077166869720618354044898868985467190869766102575750621734548251137330165666192799299101790332275390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (31428730985431150732901962815533376411315078363696998612010354916085413153456344260049648695435939985767601 : Int) * (1992807592289188820721 : Int) * (1132287413424616423197551178791357379077166869720618354044898868985467190869766102575750621734548251137330165666192799299101790332275390625 : Int) = (62631413723781676224257782402682521522592692852253922574390935025763982617887869425550664218917192212437502799911054057159260321 : Int) * 11090826201554957779141241706784390149183090880588646737926634221899961722621428408589617543307798151191513681640625 * 102092251095402368055025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082P07LogP5 * (q11EdgeS005G012082P07LogY ^ 2)) = N3.frac (62631413723781676224257782402682521522592692852253922574390935025763982617887869425550664218917192212437502799911054057159260321) (1132287413424616423197551178791357379077166869720618354044898868985467190869766102575750621734548251137330165666192799299101790332275390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1132287413424616423197551178791357379077166869720618354044898868985467190869766102575750621734548251137330165666192799299101790332275390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1132287413424616423197551178791357379077166869720618354044898868985467190869766102575750621734548251137330165666192799299101790332275390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (62631413723781676224257782402682521522592692852253922574390935025763982617887869425550664218917192212437502799911054057159260321 : Int) * 1132287413424616423197551178791357379077166869720618354044898868985467190869766102575750621734548251137330165666192799299101790332275390625 = (62631413723781676224257782402682521522592692852253922574390935025763982617887869425550664218917192212437502799911054057159260321 : Int) * 1132287413424616423197551178791357379077166869720618354044898868985467190869766102575750621734548251137330165666192799299101790332275390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G012082P07LogP5 * (q11EdgeS005G012082P07LogY ^ 2)) = q11EdgeS005G012082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P07LogY ^ 2) 5 q11EdgeS005G012082P07LogP5 q11EdgeS005G012082P07LogP6 q11EdgeS005G012082P07LogP5_exact hBridge19
def q11EdgeS005G012082P07LogPositive : QI := ⟨((154627265365 : Rat) / 549755813888), ((154627265383 : Rat) / 549755813888)⟩
theorem q11EdgeS005G012082P07LogPositive_exact : logPos q11EdgeS005G012082P07LogArgument q11EdgeS005G012082P07LogK = q11EdgeS005G012082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G012082P07LogArgument q11EdgeS005G012082P07LogK q11EdgeS005G012082P07LogDown q11EdgeS005G012082P07LogUp q11EdgeS005G012082P07LogY q11EdgeS005G012082P07LogH0 q11EdgeS005G012082P07LogP6 q11EdgeS005G012082P07LogPositive
    q11EdgeS005G012082P07LogDown_exact q11EdgeS005G012082P07LogUp_exact q11EdgeS005G012082P07LogY_exact q11EdgeS005G012082P07LogH0_exact q11EdgeS005G012082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G012082P07LogDown = N3.frac (182079827033) (137438953472) := by simp only [q11EdgeS005G012082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G012082P07LogUp = N3.frac (1456638616265) (1099511627776) := by simp only [q11EdgeS005G012082P07LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G012082P07LogY = N3.frac (44640873561) (319518780505) := by simp only [q11EdgeS005G012082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G012082P07LogH0 = N3.frac (859616175579742050078926618524531727643238431226716412379415850249958439152325003684937617575527817046383258997805532) (853993617519731748993875611422398041487097997805325798820350835086297052641849987461400550834700457641746553486328125) := by simp only [q11EdgeS005G012082P07LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G012082P07LogP6 = N3.frac (62631413723781676224257782402682521522592692852253922574390935025763982617887869425550664218917192212437502799911054057159260321) (1132287413424616423197551178791357379077166869720618354044898868985467190869766102575750621734548251137330165666192799299101790332275390625) := by simp only [q11EdgeS005G012082P07LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (137438953472 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 137438953472 < (182079827033 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G012082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (319518780505 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 319518780505 ≤ (44640873561 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G012082P07LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (319518780505 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (853993617519731748993875611422398041487097997805325798820350835086297052641849987461400550834700457641746553486328125 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (272866999228958091213253896075345870658657948950184865633293466403032000696299696520816244762038750062656266948238318690283203125 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (44640873561 : Int) * (859616175579742050078926618524531727643238431226716412379415850249958439152325003684937617575527817046383258997805532 : Int) * (272866999228958091213253896075345870658657948950184865633293466403032000696299696520816244762038750062656266948238318690283203125 : Int) = (38374017005045640730568293248150901230454695324967841490233038130047704927703852508678159266361708648605935537268152330478339452 : Int) * 319518780505 * 853993617519731748993875611422398041487097997805325798820350835086297052641849987461400550834700457641746553486328125 := by decide +kernel
  have hBridge21 : (q11EdgeS005G012082P07LogY * q11EdgeS005G012082P07LogH0) = N3.frac (38374017005045640730568293248150901230454695324967841490233038130047704927703852508678159266361708648605935537268152330478339452) (272866999228958091213253896075345870658657948950184865633293466403032000696299696520816244762038750062656266948238318690283203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (272866999228958091213253896075345870658657948950184865633293466403032000696299696520816244762038750062656266948238318690283203125 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (272866999228958091213253896075345870658657948950184865633293466403032000696299696520816244762038750062656266948238318690283203125 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (38374017005045640730568293248150901230454695324967841490233038130047704927703852508678159266361708648605935537268152330478339452 : Int) * (272866999228958091213253896075345870658657948950184865633293466403032000696299696520816244762038750062656266948238318690283203125 : Int) = (76748034010091281461136586496301802460909390649935682980466076260095409855407705017356318532723417297211871074536304660956678904 : Int) * 1 * 272866999228958091213253896075345870658657948950184865633293466403032000696299696520816244762038750062656266948238318690283203125 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G012082P07LogY * q11EdgeS005G012082P07LogH0)) = N3.frac (76748034010091281461136586496301802460909390649935682980466076260095409855407705017356318532723417297211871074536304660956678904) (272866999228958091213253896075345870658657948950184865633293466403032000696299696520816244762038750062656266948238318690283203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (319518780505 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1132287413424616423197551178791357379077166869720618354044898868985467190869766102575750621734548251137330165666192799299101790332275390625 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (361787093518594205287476545349739729596369360503520186538946420634290243394395735369590578041618405030480213815211544138261222788830831554322509765625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (44640873561 : Int) * (62631413723781676224257782402682521522592692852253922574390935025763982617887869425550664218917192212437502799911054057159260321 : Int) * (361787093518594205287476545349739729596369360503520186538946420634290243394395735369590578041618405030480213815211544138261222788830831554322509765625 : Int) = (2795921020990017987095731545308401230514721606519975811509669347069696225472934155901684904196249201884556414105412846211882606830045273081 : Int) * 319518780505 * 1132287413424616423197551178791357379077166869720618354044898868985467190869766102575750621734548251137330165666192799299101790332275390625 := by decide +kernel
  have hBridge31 : (q11EdgeS005G012082P07LogY * q11EdgeS005G012082P07LogP6) = N3.frac (2795921020990017987095731545308401230514721606519975811509669347069696225472934155901684904196249201884556414105412846211882606830045273081) (361787093518594205287476545349739729596369360503520186538946420634290243394395735369590578041618405030480213815211544138261222788830831554322509765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (319518780505 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (319518780505 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (102092251095402368055025 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (44640873561 : Int) * (44640873561 : Int) * (102092251095402368055025 : Int) = (1992807592289188820721 : Int) * 319518780505 * 319518780505 := by decide +kernel
  have hBridge36 : (q11EdgeS005G012082P07LogY * q11EdgeS005G012082P07LogY) = N3.frac (1992807592289188820721) (102092251095402368055025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G012082P07LogY ^ 2) = (q11EdgeS005G012082P07LogY * q11EdgeS005G012082P07LogY) := pow_two q11EdgeS005G012082P07LogY
  have hBridge38 : (q11EdgeS005G012082P07LogY ^ 2) = N3.frac (1992807592289188820721) (102092251095402368055025) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (102092251095402368055025 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (102092251095402368055025 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 102092251095402368055025 - (1992807592289188820721 : Int) * 1) * (102092251095402368055025 : Int) = (100099443503113179234304 : Int) * 1 * 102092251095402368055025 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G012082P07LogY ^ 2)) = N3.frac (100099443503113179234304) (102092251095402368055025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (361787093518594205287476545349739729596369360503520186538946420634290243394395735369590578041618405030480213815211544138261222788830831554322509765625 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (102092251095402368055025 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (354725126924456076506433671819947258149543236299662379813973125970921502080227652518757243512995468784062998700157616564094299766128430284800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (100099443503113179234304 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (2795921020990017987095731545308401230514721606519975811509669347069696225472934155901684904196249201884556414105412846211882606830045273081 : Int) * 102092251095402368055025 * (354725126924456076506433671819947258149543236299662379813973125970921502080227652518757243512995468784062998700157616564094299766128430284800000000000 : Int) = (2795921020990017987095731545308401230514721606519975811509669347069696225472934155901684904196249201884556414105412846211882606830045273081 : Int) * 361787093518594205287476545349739729596369360503520186538946420634290243394395735369590578041618405030480213815211544138261222788830831554322509765625 * (100099443503113179234304 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G012082P07LogY * q11EdgeS005G012082P07LogP6) / ((1 : Rat) - (q11EdgeS005G012082P07LogY ^ 2))) = N3.frac (2795921020990017987095731545308401230514721606519975811509669347069696225472934155901684904196249201884556414105412846211882606830045273081) (354725126924456076506433671819947258149543236299662379813973125970921502080227652518757243512995468784062998700157616564094299766128430284800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (354725126924456076506433671819947258149543236299662379813973125970921502080227652518757243512995468784062998700157616564094299766128430284800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (177362563462228038253216835909973629074771618149831189906986562985460751040113826259378621756497734392031499350078808282047149883064215142400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (2795921020990017987095731545308401230514721606519975811509669347069696225472934155901684904196249201884556414105412846211882606830045273081 : Int) * (177362563462228038253216835909973629074771618149831189906986562985460751040113826259378621756497734392031499350078808282047149883064215142400000000000 : Int) = (2795921020990017987095731545308401230514721606519975811509669347069696225472934155901684904196249201884556414105412846211882606830045273081 : Int) * 1 * 354725126924456076506433671819947258149543236299662379813973125970921502080227652518757243512995468784062998700157616564094299766128430284800000000000 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G012082P07LogY * q11EdgeS005G012082P07LogP6) / ((1 : Rat) - (q11EdgeS005G012082P07LogY ^ 2)))) = N3.frac (2795921020990017987095731545308401230514721606519975811509669347069696225472934155901684904196249201884556414105412846211882606830045273081) (177362563462228038253216835909973629074771618149831189906986562985460751040113826259378621756497734392031499350078808282047149883064215142400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G012082P07LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G012082P07LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G012082P07LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G012082P07LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1456638616265 : Int) * 137438953472 - (182079827033 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := by decide +kernel
  have hBridge70 : (q11EdgeS005G012082P07LogUp - q11EdgeS005G012082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1456638616264 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (182079827033 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 137438953472 * (1456638616264 : Int) = (1 : Int) * 1099511627776 * (182079827033 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G012082P07LogUp - q11EdgeS005G012082P07LogDown) / q11EdgeS005G012082P07LogDown) = N3.frac (1) (1456638616264) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (272866999228958091213253896075345870658657948950184865633293466403032000696299696520816244762038750062656266948238318690283203125 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (177362563462228038253216835909973629074771618149831189906986562985460751040113826259378621756497734392031499350078808282047149883064215142400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (13656917386591558945497696365067969438757414597537001622837965349880477830088764621972153875250325548186425449956068237717630540995944565964800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((76748034010091281461136586496301802460909390649935682980466076260095409855407705017356318532723417297211871074536304660956678904 : Int) * 177362563462228038253216835909973629074771618149831189906986562985460751040113826259378621756497734392031499350078808282047149883064215142400000000000 - (2795921020990017987095731545308401230514721606519975811509669347069696225472934155901684904196249201884556414105412846211882606830045273081 : Int) * 272866999228958091213253896075345870658657948950184865633293466403032000696299696520816244762038750062656266948238318690283203125) * (13656917386591558945497696365067969438757414597537001622837965349880477830088764621972153875250325548186425449956068237717630540995944565964800000000000 : Int) = (3841217746968784603491524870992504962544291914998173504704044657869798683931222309565168340392583189191500116046876875660935128119103391251321268934171 : Int) * 272866999228958091213253896075345870658657948950184865633293466403032000696299696520816244762038750062656266948238318690283203125 * 177362563462228038253216835909973629074771618149831189906986562985460751040113826259378621756497734392031499350078808282047149883064215142400000000000 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G012082P07LogY * q11EdgeS005G012082P07LogH0)) - ((2 : Rat) * ((q11EdgeS005G012082P07LogY * q11EdgeS005G012082P07LogP6) / ((1 : Rat) - (q11EdgeS005G012082P07LogY ^ 2))))) = N3.frac (3841217746968784603491524870992504962544291914998173504704044657869798683931222309565168340392583189191500116046876875660935128119103391251321268934171) (13656917386591558945497696365067969438757414597537001622837965349880477830088764621972153875250325548186425449956068237717630540995944565964800000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G012082P07LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (13656917386591558945497696365067969438757414597537001622837965349880477830088764621972153875250325548186425449956068237717630540995944565964800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (13656917386591558945497696365067969438757414597537001622837965349880477830088764621972153875250325548186425449956068237717630540995944565964800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((3841217746968784603491524870992504962544291914998173504704044657869798683931222309565168340392583189191500116046876875660935128119103391251321268934171 : Int) * 1 + (0 : Int) * 13656917386591558945497696365067969438757414597537001622837965349880477830088764621972153875250325548186425449956068237717630540995944565964800000000000) * (13656917386591558945497696365067969438757414597537001622837965349880477830088764621972153875250325548186425449956068237717630540995944565964800000000000 : Int) = (3841217746968784603491524870992504962544291914998173504704044657869798683931222309565168340392583189191500116046876875660935128119103391251321268934171 : Int) * 13656917386591558945497696365067969438757414597537001622837965349880477830088764621972153875250325548186425449956068237717630540995944565964800000000000 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G012082P07LogY * q11EdgeS005G012082P07LogH0)) - ((2 : Rat) * ((q11EdgeS005G012082P07LogY * q11EdgeS005G012082P07LogP6) / ((1 : Rat) - (q11EdgeS005G012082P07LogY ^ 2))))) + ((q11EdgeS005G012082P07LogK : Rat) * L2.lo)) = N3.frac (3841217746968784603491524870992504962544291914998173504704044657869798683931222309565168340392583189191500116046876875660935128119103391251321268934171) (13656917386591558945497696365067969438757414597537001622837965349880477830088764621972153875250325548186425449956068237717630540995944565964800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (272866999228958091213253896075345870658657948950184865633293466403032000696299696520816244762038750062656266948238318690283203125 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (177362563462228038253216835909973629074771618149831189906986562985460751040113826259378621756497734392031499350078808282047149883064215142400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (2731383477318311789099539273013593887751482919507400324567593069976095566017752924394430775050065109637285089991213647543526108199188913192960000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((76748034010091281461136586496301802460909390649935682980466076260095409855407705017356318532723417297211871074536304660956678904 : Int) * 177362563462228038253216835909973629074771618149831189906986562985460751040113826259378621756497734392031499350078808282047149883064215142400000000000 + (2795921020990017987095731545308401230514721606519975811509669347069696225472934155901684904196249201884556414105412846211882606830045273081 : Int) * 272866999228958091213253896075345870658657948950184865633293466403032000696299696520816244762038750062656266948238318690283203125) * (2731383477318311789099539273013593887751482919507400324567593069976095566017752924394430775050065109637285089991213647543526108199188913192960000000000 : Int) = (768243549479871288144797528201049524104357140899488126421624186568457552675991105657600040080288532887544498627419712686633741287146662540629648197729 : Int) * 272866999228958091213253896075345870658657948950184865633293466403032000696299696520816244762038750062656266948238318690283203125 * 177362563462228038253216835909973629074771618149831189906986562985460751040113826259378621756497734392031499350078808282047149883064215142400000000000 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G012082P07LogY * q11EdgeS005G012082P07LogH0)) + ((2 : Rat) * ((q11EdgeS005G012082P07LogY * q11EdgeS005G012082P07LogP6) / ((1 : Rat) - (q11EdgeS005G012082P07LogY ^ 2))))) = N3.frac (768243549479871288144797528201049524104357140899488126421624186568457552675991105657600040080288532887544498627419712686633741287146662540629648197729) (2731383477318311789099539273013593887751482919507400324567593069976095566017752924394430775050065109637285089991213647543526108199188913192960000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (2731383477318311789099539273013593887751482919507400324567593069976095566017752924394430775050065109637285089991213647543526108199188913192960000000000 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1456638616264 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (2731383477318311789099539273013593887751482919507400324567593069976095566017752924394430775050065109637285089991213647543526108199188913192960000000000 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((768243549479871288144797528201049524104357140899488126421624186568457552675991105657600040080288532887544498627419712686633741287146662540629648197729 : Int) * 1456638616264 + (1 : Int) * 2731383477318311789099539273013593887751482919507400324567593069976095566017752924394430775050065109637285089991213647543526108199188913192960000000000) * (2731383477318311789099539273013593887751482919507400324567593069976095566017752924394430775050065109637285089991213647543526108199188913192960000000000 : Int) = (768243549481746415885351179749714340816978250125676257413610557018136192303145501174771330359923142094710079001505835274525148172888729597269648197729 : Int) * 2731383477318311789099539273013593887751482919507400324567593069976095566017752924394430775050065109637285089991213647543526108199188913192960000000000 * 1456638616264 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G012082P07LogY * q11EdgeS005G012082P07LogH0)) + ((2 : Rat) * ((q11EdgeS005G012082P07LogY * q11EdgeS005G012082P07LogP6) / ((1 : Rat) - (q11EdgeS005G012082P07LogY ^ 2))))) + ((q11EdgeS005G012082P07LogUp - q11EdgeS005G012082P07LogDown) / q11EdgeS005G012082P07LogDown)) = N3.frac (768243549481746415885351179749714340816978250125676257413610557018136192303145501174771330359923142094710079001505835274525148172888729597269648197729) (2731383477318311789099539273013593887751482919507400324567593069976095566017752924394430775050065109637285089991213647543526108199188913192960000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G012082P07LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (2731383477318311789099539273013593887751482919507400324567593069976095566017752924394430775050065109637285089991213647543526108199188913192960000000000 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (2731383477318311789099539273013593887751482919507400324567593069976095566017752924394430775050065109637285089991213647543526108199188913192960000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((768243549481746415885351179749714340816978250125676257413610557018136192303145501174771330359923142094710079001505835274525148172888729597269648197729 : Int) * 1 + (0 : Int) * 2731383477318311789099539273013593887751482919507400324567593069976095566017752924394430775050065109637285089991213647543526108199188913192960000000000) * (2731383477318311789099539273013593887751482919507400324567593069976095566017752924394430775050065109637285089991213647543526108199188913192960000000000 : Int) = (768243549481746415885351179749714340816978250125676257413610557018136192303145501174771330359923142094710079001505835274525148172888729597269648197729 : Int) * 2731383477318311789099539273013593887751482919507400324567593069976095566017752924394430775050065109637285089991213647543526108199188913192960000000000 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G012082P07LogY * q11EdgeS005G012082P07LogH0)) + ((2 : Rat) * ((q11EdgeS005G012082P07LogY * q11EdgeS005G012082P07LogP6) / ((1 : Rat) - (q11EdgeS005G012082P07LogY ^ 2))))) + ((q11EdgeS005G012082P07LogUp - q11EdgeS005G012082P07LogDown) / q11EdgeS005G012082P07LogDown)) + ((q11EdgeS005G012082P07LogK : Rat) * L2.hi)) = N3.frac (768243549481746415885351179749714340816978250125676257413610557018136192303145501174771330359923142094710079001505835274525148172888729597269648197729) (2731383477318311789099539273013593887751482919507400324567593069976095566017752924394430775050065109637285089991213647543526108199188913192960000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (13656917386591558945497696365067969438757414597537001622837965349880477830088764621972153875250325548186425449956068237717630540995944565964800000000000 : Nat) := by decide +kernel
  have hInt113 : (309254530730 : Int) * 13656917386591558945497696365067969438757414597537001622837965349880477830088764621972153875250325548186425449956068237717630540995944565964800000000000 ≤ (3841217746968784603491524870992504962544291914998173504704044657869798683931222309565168340392583189191500116046876875660935128119103391251321268934171 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (3841217746968784603491524870992504962544291914998173504704044657869798683931222309565168340392583189191500116046876875660935128119103391251321268934171 : Int) * 1099511627776 < ((309254530730 : Int)+1) * 13656917386591558945497696365067969438757414597537001622837965349880477830088764621972153875250325548186425449956068237717630540995944565964800000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G012082P07LogY * q11EdgeS005G012082P07LogH0)) - ((2 : Rat) * ((q11EdgeS005G012082P07LogY * q11EdgeS005G012082P07LogP6) / ((1 : Rat) - (q11EdgeS005G012082P07LogY ^ 2))))) + ((q11EdgeS005G012082P07LogK : Rat) * L2.lo))) = N3.frac (309254530730) 1099511627776 := root129_rdn_cert (309254530730 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (2731383477318311789099539273013593887751482919507400324567593069976095566017752924394430775050065109637285089991213647543526108199188913192960000000000 : Nat) := by decide +kernel
  have hInt117 : ((309254530766 : Int)-1) * 2731383477318311789099539273013593887751482919507400324567593069976095566017752924394430775050065109637285089991213647543526108199188913192960000000000 < (768243549481746415885351179749714340816978250125676257413610557018136192303145501174771330359923142094710079001505835274525148172888729597269648197729 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (768243549481746415885351179749714340816978250125676257413610557018136192303145501174771330359923142094710079001505835274525148172888729597269648197729 : Int) * 1099511627776 ≤ (309254530766 : Int) * 2731383477318311789099539273013593887751482919507400324567593069976095566017752924394430775050065109637285089991213647543526108199188913192960000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G012082P07LogY * q11EdgeS005G012082P07LogH0)) + ((2 : Rat) * ((q11EdgeS005G012082P07LogY * q11EdgeS005G012082P07LogP6) / ((1 : Rat) - (q11EdgeS005G012082P07LogY ^ 2))))) + ((q11EdgeS005G012082P07LogUp - q11EdgeS005G012082P07LogDown) / q11EdgeS005G012082P07LogDown)) + ((q11EdgeS005G012082P07LogK : Rat) * L2.hi))) = N3.frac (309254530766) 1099511627776 := root129_rup_cert (309254530766 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G012082P07LogPositive.lo = N3.frac (154627265365) (549755813888) := by simp only [q11EdgeS005G012082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G012082P07LogPositive.hi = N3.frac (154627265383) (549755813888) := by simp only [q11EdgeS005G012082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (309254530730 : Int) * 549755813888 = (154627265365 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G012082P07LogY * q11EdgeS005G012082P07LogH0)) - ((2 : Rat) * ((q11EdgeS005G012082P07LogY * q11EdgeS005G012082P07LogP6) / ((1 : Rat) - (q11EdgeS005G012082P07LogY ^ 2))))) + ((q11EdgeS005G012082P07LogK : Rat) * L2.lo))) = q11EdgeS005G012082P07LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (309254530766 : Int) * 549755813888 = (154627265383 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G012082P07LogY * q11EdgeS005G012082P07LogH0)) + ((2 : Rat) * ((q11EdgeS005G012082P07LogY * q11EdgeS005G012082P07LogP6) / ((1 : Rat) - (q11EdgeS005G012082P07LogY ^ 2))))) + ((q11EdgeS005G012082P07LogUp - q11EdgeS005G012082P07LogDown) / q11EdgeS005G012082P07LogDown)) + ((q11EdgeS005G012082P07LogK : Rat) * L2.hi))) = q11EdgeS005G012082P07LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G012082P07LogValue : QI := ⟨((154627265365 : Rat) / 549755813888), ((154627265383 : Rat) / 549755813888)⟩
theorem q11EdgeS005G012082P07LogValue_exact : logI q11EdgeS005G012082P07LogArgument = q11EdgeS005G012082P07LogValue := by
  refine q11LogI082_exact q11EdgeS005G012082P07LogArgument q11EdgeS005G012082P07LogK q11EdgeS005G012082P07LogPositive q11EdgeS005G012082P07LogValue q11EdgeS005G012082P07LogK_exact q11EdgeS005G012082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G012082P07LogArgument = N3.frac (13259971387372960816737546489030858897689) (10008997812908815601483903795456531640625) := by simp only [q11EdgeS005G012082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (10008997812908815601483903795456531640625 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 10008997812908815601483903795456531640625 < (13259971387372960816737546489030858897689 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G012082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G012082P07LogPositive.lo = N3.frac (154627265365) (549755813888) := by simp only [q11EdgeS005G012082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G012082P07LogPositive.hi = N3.frac (154627265383) (549755813888) := by simp only [q11EdgeS005G012082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G012082P07LogValue.lo = N3.frac (154627265365) (549755813888) := by simp only [q11EdgeS005G012082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G012082P07LogValue.hi = N3.frac (154627265383) (549755813888) := by simp only [q11EdgeS005G012082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (154627265365 : Int) * 549755813888 = (154627265365 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G012082P07LogPositive.lo = q11EdgeS005G012082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (154627265383 : Int) * 549755813888 = (154627265383 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G012082P07LogPositive.hi = q11EdgeS005G012082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G012082P07AtanMagnitude : Rat := ((27710169655783680133 : Rat) / 111768143426562500000)
def q11EdgeS005G012082P07AtanReduced : Rat := ((27710169655783680133 : Rat) / 111768143426562500000)
def q11EdgeS005G012082P07AtanRatio : Rat := ((-927464803427779468 : Rat) / 474782743362033680133)
def q11EdgeS005G012082P07AtanDown : Rat := ((-268480255 : Rat) / 137438953472)
def q11EdgeS005G012082P07AtanUp : Rat := ((-2147842039 : Rat) / 1099511627776)
def q11EdgeS005G012082P07AtanIndex : Nat := 1
theorem q11EdgeS005G012082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G012082P07AtanArgument = q11EdgeS005G012082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS005G012082P07AtanArgument = N3.frac (-27710169655783680133) (111768143426562500000) := by simp only [q11EdgeS005G012082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (111768143426562500000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-27710169655783680133 : Int) * 1 < (0 : Int) * 111768143426562500000 := by decide +kernel
  have hBridge6 : q11EdgeS005G012082P07AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G012082P07AtanArgument) = N3.frac (27710169655783680133) (111768143426562500000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-27710169655783680133) (111768143426562500000))
  have hBridge8 : q11EdgeS005G012082P07AtanMagnitude = N3.frac (27710169655783680133) (111768143426562500000) := by simp only [q11EdgeS005G012082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (111768143426562500000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (111768143426562500000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (27710169655783680133 : Int) * 111768143426562500000 = (27710169655783680133 : Int) * 111768143426562500000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G012082P07AtanArgument) = q11EdgeS005G012082P07AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G012082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS005G012082P07AtanMagnitude = q11EdgeS005G012082P07AtanReduced := by
  have hBridge1 : q11EdgeS005G012082P07AtanMagnitude = N3.frac (27710169655783680133) (111768143426562500000) := by simp only [q11EdgeS005G012082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (111768143426562500000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (27710169655783680133 : Int) * 1 ≤ (1 : Int) * 111768143426562500000 := by decide +kernel
  have hBridge6 : q11EdgeS005G012082P07AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G012082P07AtanReduced = N3.frac (27710169655783680133) (111768143426562500000) := by simp only [q11EdgeS005G012082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (111768143426562500000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (111768143426562500000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (27710169655783680133 : Int) * 111768143426562500000 = (27710169655783680133 : Int) * 111768143426562500000 := by decide +kernel
  have hBridge11 : q11EdgeS005G012082P07AtanMagnitude = q11EdgeS005G012082P07AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G012082P07AtanIndex_exact : atIdx q11EdgeS005G012082P07AtanReduced = q11EdgeS005G012082P07AtanIndex := by
  have hBridge1 : q11EdgeS005G012082P07AtanReduced = N3.frac (27710169655783680133) (111768143426562500000) := by simp only [q11EdgeS005G012082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (111768143426562500000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 111768143426562500000 ≤ (27710169655783680133 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G012082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (111768143426562500000 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (27710169655783680133 : Int) * 8 < (3 : Int) * 111768143426562500000 := by decide +kernel
  have hBridge25 : q11EdgeS005G012082P07AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G012082P07AtanIndex]
theorem q11EdgeS005G012082P07AtanRatio_exact : (q11EdgeS005G012082P07AtanReduced - (q11EdgeS005G012082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS005G012082P07AtanReduced * ((q11EdgeS005G012082P07AtanIndex : Rat) / 4)) = q11EdgeS005G012082P07AtanRatio := by
  have hBridge1 : q11EdgeS005G012082P07AtanReduced = N3.frac (27710169655783680133) (111768143426562500000) := by simp only [q11EdgeS005G012082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G012082P07AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G012082P07AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G012082P07AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G012082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (111768143426562500000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (111768143426562500000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((27710169655783680133 : Int) * 4 - (1 : Int) * 111768143426562500000) * (111768143426562500000 : Int) = (-231866200856944867 : Int) * 111768143426562500000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G012082P07AtanReduced - ((q11EdgeS005G012082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (-231866200856944867) (111768143426562500000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (111768143426562500000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (447072573706250000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (27710169655783680133 : Int) * (1 : Int) * (447072573706250000000 : Int) = (27710169655783680133 : Int) * 111768143426562500000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G012082P07AtanReduced * ((q11EdgeS005G012082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (27710169655783680133) (447072573706250000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (447072573706250000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (447072573706250000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 447072573706250000000 + (27710169655783680133 : Int) * 1) * (447072573706250000000 : Int) = (474782743362033680133 : Int) * 1 * 447072573706250000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G012082P07AtanReduced * ((q11EdgeS005G012082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (474782743362033680133) (447072573706250000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (111768143426562500000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (447072573706250000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (474782743362033680133 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (474782743362033680133 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-231866200856944867 : Int) * 447072573706250000000 * (474782743362033680133 : Int) = (-927464803427779468 : Int) * 111768143426562500000 * (474782743362033680133 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G012082P07AtanReduced - ((q11EdgeS005G012082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G012082P07AtanReduced * ((q11EdgeS005G012082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-927464803427779468) (474782743362033680133) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G012082P07AtanRatio = N3.frac (-927464803427779468) (474782743362033680133) := by simp only [q11EdgeS005G012082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (474782743362033680133 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (474782743362033680133 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-927464803427779468 : Int) * 474782743362033680133 = (-927464803427779468 : Int) * 474782743362033680133 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G012082P07AtanReduced - ((q11EdgeS005G012082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G012082P07AtanReduced * ((q11EdgeS005G012082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G012082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G012082P07AtanDown_exact : rdn q11EdgeS005G012082P07AtanRatio = q11EdgeS005G012082P07AtanDown := by
  have hBridge1 : q11EdgeS005G012082P07AtanRatio = N3.frac (-927464803427779468) (474782743362033680133) := by simp only [q11EdgeS005G012082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (474782743362033680133 : Nat) := by decide +kernel
  have hInt3 : (-2147842040 : Int) * 474782743362033680133 ≤ (-927464803427779468 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-927464803427779468 : Int) * 1099511627776 < ((-2147842040 : Int)+1) * 474782743362033680133 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G012082P07AtanRatio) = N3.frac (-2147842040) 1099511627776 := root129_rdn_cert (-2147842040 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G012082P07AtanDown = N3.frac (-268480255) (137438953472) := by simp only [q11EdgeS005G012082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-2147842040 : Int) * 137438953472 = (-268480255 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G012082P07AtanRatio) = q11EdgeS005G012082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G012082P07AtanUp_exact : rup q11EdgeS005G012082P07AtanRatio = q11EdgeS005G012082P07AtanUp := by
  have hBridge1 : q11EdgeS005G012082P07AtanRatio = N3.frac (-927464803427779468) (474782743362033680133) := by simp only [q11EdgeS005G012082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (474782743362033680133 : Nat) := by decide +kernel
  have hInt3 : ((-2147842039 : Int)-1) * 474782743362033680133 < (-927464803427779468 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-927464803427779468 : Int) * 1099511627776 ≤ (-2147842039 : Int) * 474782743362033680133 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G012082P07AtanRatio) = N3.frac (-2147842039) 1099511627776 := root129_rup_cert (-2147842039 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G012082P07AtanUp = N3.frac (-2147842039) (1099511627776) := by simp only [q11EdgeS005G012082P07AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-2147842039 : Int) * 1099511627776 = (-2147842039 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G012082P07AtanRatio) = q11EdgeS005G012082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G012082P07AtanH0 : Rat := ((1666598850203693200084749383302533593544885732900151758716884968452250878637666755598564389914435127963160443333057 : Rat) / (693 * 2 ^ 370))
def q11EdgeS005G012082P07AtanH1 : Rat := ((29409639572565893555802768394937764462221292357874968838668425473519403002789819338774509631 : Rat) / (693 * 2 ^ 296))
def q11EdgeS005G012082P07AtanH2 : Rat := ((4670798028923986311589354041113357275434293916882971265845046382361797 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS005G012082P07AtanH3 : Rat := ((35324275552845590233009951431343140248706989119 : Rat) / (693 * 2 ^ 148))
def q11EdgeS005G012082P07AtanH4 : Rat := ((207783476511438465617399 : Rat) / (99 * 2 ^ 74))
def q11EdgeS005G012082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G012082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G012082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G012082P07AtanP1 : Rat := ((72081647324865025 : Rat) / (1 * 2 ^ 74))
def q11EdgeS005G012082P07AtanP2 : Rat := ((5195763881066221214929634468250625 : Rat) / (1 * 2 ^ 148))
def q11EdgeS005G012082P07AtanP3 : Rat := ((374519219658287304355144023223120333548475996890625 : Rat) / (1 * 2 ^ 222))
def q11EdgeS005G012082P07AtanP4 : Rat := ((26995962307792321754379050702645234104343071932077122301147812890625 : Rat) / (1 * 2 ^ 296))
def q11EdgeS005G012082P07AtanP5 : Rat := ((1945913434265635456029581738487569896932730021341855778278196981894522622783212890625 : Rat) / (1 * 2 ^ 370))
def q11EdgeS005G012082P07AtanP6 : Rat := ((140264645893452455642749851495243799411839284900964876236231773602127290407062348321414884668212890625 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS005G012082P07AtanH6_exact : hsum (-q11EdgeS005G012082P07AtanDown ^ 2) 6 0 = q11EdgeS005G012082P07AtanH6 := by
  have hBridge1 : q11EdgeS005G012082P07AtanDown = N3.frac (-268480255) (137438953472) := by simp only [q11EdgeS005G012082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-268480255 : Int) * (-268480255 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (72081647324865025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G012082P07AtanDown * q11EdgeS005G012082P07AtanDown) = N3.frac (72081647324865025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P07AtanDown ^ 2) = (q11EdgeS005G012082P07AtanDown * q11EdgeS005G012082P07AtanDown) := pow_two q11EdgeS005G012082P07AtanDown
  have hBridge8 : (q11EdgeS005G012082P07AtanDown ^ 2) = N3.frac (72081647324865025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082P07AtanDown ^ 2)) = N3.frac (-72081647324865025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (72081647324865025) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082P07AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G012082P07AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G012082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G012082P07AtanH5_exact : hsum (-q11EdgeS005G012082P07AtanDown ^ 2) 5 1 = q11EdgeS005G012082P07AtanH5 := by
  have hBridge1 : q11EdgeS005G012082P07AtanDown = N3.frac (-268480255) (137438953472) := by simp only [q11EdgeS005G012082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-268480255 : Int) * (-268480255 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (72081647324865025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G012082P07AtanDown * q11EdgeS005G012082P07AtanDown) = N3.frac (72081647324865025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P07AtanDown ^ 2) = (q11EdgeS005G012082P07AtanDown * q11EdgeS005G012082P07AtanDown) := pow_two q11EdgeS005G012082P07AtanDown
  have hBridge8 : (q11EdgeS005G012082P07AtanDown ^ 2) = N3.frac (72081647324865025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082P07AtanDown ^ 2)) = N3.frac (-72081647324865025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (72081647324865025) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082P07AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G012082P07AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G012082P07AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G012082P07AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-72081647324865025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G012082P07AtanDown ^ 2)) * q11EdgeS005G012082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G012082P07AtanDown ^ 2)) * q11EdgeS005G012082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G012082P07AtanDown ^ 2)) * q11EdgeS005G012082P07AtanH6)) = q11EdgeS005G012082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G012082P07AtanDown ^ 2) 5 0 q11EdgeS005G012082P07AtanH6 q11EdgeS005G012082P07AtanH5 q11EdgeS005G012082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0c1093abc8c6a763 : q11EdgeS005G012082P07AtanH4 = N3.frac (207783476511438465617399) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS005G012082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P07AtanH4_exact : hsum (-q11EdgeS005G012082P07AtanDown ^ 2) 4 2 = q11EdgeS005G012082P07AtanH4 := by
  have hBridge1 : q11EdgeS005G012082P07AtanDown = N3.frac (-268480255) (137438953472) := by simp only [q11EdgeS005G012082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-268480255 : Int) * (-268480255 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (72081647324865025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G012082P07AtanDown * q11EdgeS005G012082P07AtanDown) = N3.frac (72081647324865025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P07AtanDown ^ 2) = (q11EdgeS005G012082P07AtanDown * q11EdgeS005G012082P07AtanDown) := pow_two q11EdgeS005G012082P07AtanDown
  have hBridge8 : (q11EdgeS005G012082P07AtanDown ^ 2) = N3.frac (72081647324865025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082P07AtanDown ^ 2)) = N3.frac (-72081647324865025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (72081647324865025) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082P07AtanH4 = N3.frac (207783476511438465617399) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_0c1093abc8c6a763
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G012082P07AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G012082P07AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-72081647324865025 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-72081647324865025 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G012082P07AtanDown ^ 2)) * q11EdgeS005G012082P07AtanH5) = N3.frac (-72081647324865025) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-72081647324865025 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207783476511438465617399 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G012082P07AtanDown ^ 2)) * q11EdgeS005G012082P07AtanH5)) = N3.frac (207783476511438465617399) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207783476511438465617399 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207783476511438465617399 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G012082P07AtanDown ^ 2)) * q11EdgeS005G012082P07AtanH5)) = q11EdgeS005G012082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G012082P07AtanDown ^ 2) 4 1 q11EdgeS005G012082P07AtanH5 q11EdgeS005G012082P07AtanH4 q11EdgeS005G012082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d19d329a80d5d365 : q11EdgeS005G012082P07AtanH3 = N3.frac (35324275552845590233009951431343140248706989119) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS005G012082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P07AtanH3_exact : hsum (-q11EdgeS005G012082P07AtanDown ^ 2) 3 3 = q11EdgeS005G012082P07AtanH3 := by
  have hBridge1 : q11EdgeS005G012082P07AtanDown = N3.frac (-268480255) (137438953472) := by simp only [q11EdgeS005G012082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-268480255 : Int) * (-268480255 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (72081647324865025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G012082P07AtanDown * q11EdgeS005G012082P07AtanDown) = N3.frac (72081647324865025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P07AtanDown ^ 2) = (q11EdgeS005G012082P07AtanDown * q11EdgeS005G012082P07AtanDown) := pow_two q11EdgeS005G012082P07AtanDown
  have hBridge8 : (q11EdgeS005G012082P07AtanDown ^ 2) = N3.frac (72081647324865025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082P07AtanDown ^ 2)) = N3.frac (-72081647324865025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (72081647324865025) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082P07AtanH3 = N3.frac (35324275552845590233009951431343140248706989119) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_d19d329a80d5d365
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G012082P07AtanH4 = N3.frac (207783476511438465617399) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_0c1093abc8c6a763
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-72081647324865025 : Int) * (207783476511438465617399 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-14977375273831883232330361694910966569975 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G012082P07AtanDown ^ 2)) * q11EdgeS005G012082P07AtanH4) = N3.frac (-14977375273831883232330361694910966569975) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-14977375273831883232330361694910966569975 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35324275552845590233009951431343140248706989119 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G012082P07AtanDown ^ 2)) * q11EdgeS005G012082P07AtanH4)) = N3.frac (35324275552845590233009951431343140248706989119) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35324275552845590233009951431343140248706989119 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35324275552845590233009951431343140248706989119 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G012082P07AtanDown ^ 2)) * q11EdgeS005G012082P07AtanH4)) = q11EdgeS005G012082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G012082P07AtanDown ^ 2) 3 2 q11EdgeS005G012082P07AtanH4 q11EdgeS005G012082P07AtanH3 q11EdgeS005G012082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_948ce6c426660730 : q11EdgeS005G012082P07AtanH2 = N3.frac (4670798028923986311589354041113357275434293916882971265845046382361797) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS005G012082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P07AtanH2_exact : hsum (-q11EdgeS005G012082P07AtanDown ^ 2) 2 4 = q11EdgeS005G012082P07AtanH2 := by
  have hBridge1 : q11EdgeS005G012082P07AtanDown = N3.frac (-268480255) (137438953472) := by simp only [q11EdgeS005G012082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-268480255 : Int) * (-268480255 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (72081647324865025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G012082P07AtanDown * q11EdgeS005G012082P07AtanDown) = N3.frac (72081647324865025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P07AtanDown ^ 2) = (q11EdgeS005G012082P07AtanDown * q11EdgeS005G012082P07AtanDown) := pow_two q11EdgeS005G012082P07AtanDown
  have hBridge8 : (q11EdgeS005G012082P07AtanDown ^ 2) = N3.frac (72081647324865025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082P07AtanDown ^ 2)) = N3.frac (-72081647324865025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (72081647324865025) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082P07AtanH2 = N3.frac (4670798028923986311589354041113357275434293916882971265845046382361797) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_948ce6c426660730
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G012082P07AtanH3 = N3.frac (35324275552845590233009951431343140248706989119) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_d19d329a80d5d365
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-72081647324865025 : Int) * (35324275552845590233009951431343140248706989119 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-2546231972406567341264542558747754668270864436583301230818662975 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G012082P07AtanDown ^ 2)) * q11EdgeS005G012082P07AtanH3) = N3.frac (-2546231972406567341264542558747754668270864436583301230818662975) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-2546231972406567341264542558747754668270864436583301230818662975 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4670798028923986311589354041113357275434293916882971265845046382361797 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G012082P07AtanDown ^ 2)) * q11EdgeS005G012082P07AtanH3)) = N3.frac (4670798028923986311589354041113357275434293916882971265845046382361797) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4670798028923986311589354041113357275434293916882971265845046382361797 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4670798028923986311589354041113357275434293916882971265845046382361797 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G012082P07AtanDown ^ 2)) * q11EdgeS005G012082P07AtanH3)) = q11EdgeS005G012082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G012082P07AtanDown ^ 2) 2 3 q11EdgeS005G012082P07AtanH3 q11EdgeS005G012082P07AtanH2 q11EdgeS005G012082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5d41032330cf1f72 : q11EdgeS005G012082P07AtanH1 = N3.frac (29409639572565893555802768394937764462221292357874968838668425473519403002789819338774509631) (((693 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS005G012082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P07AtanH1_exact : hsum (-q11EdgeS005G012082P07AtanDown ^ 2) 1 5 = q11EdgeS005G012082P07AtanH1 := by
  have hBridge1 : q11EdgeS005G012082P07AtanDown = N3.frac (-268480255) (137438953472) := by simp only [q11EdgeS005G012082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-268480255 : Int) * (-268480255 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (72081647324865025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G012082P07AtanDown * q11EdgeS005G012082P07AtanDown) = N3.frac (72081647324865025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P07AtanDown ^ 2) = (q11EdgeS005G012082P07AtanDown * q11EdgeS005G012082P07AtanDown) := pow_two q11EdgeS005G012082P07AtanDown
  have hBridge8 : (q11EdgeS005G012082P07AtanDown ^ 2) = N3.frac (72081647324865025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082P07AtanDown ^ 2)) = N3.frac (-72081647324865025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (72081647324865025) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082P07AtanH1 = N3.frac (29409639572565893555802768394937764462221292357874968838668425473519403002789819338774509631) (((693 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_5d41032330cf1f72
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G012082P07AtanH2 = N3.frac (4670798028923986311589354041113357275434293916882971265845046382361797) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_948ce6c426660730
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-72081647324865025 : Int) * (4670798028923986311589354041113357275434293916882971265845046382361797 : Int) * (((693 * 2 ^ 296 : Nat) : Int) : Int) = (-67335763249314697916231472632737959282575676985779890852264034477012543354356748289985 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G012082P07AtanDown ^ 2)) * q11EdgeS005G012082P07AtanH2) = N3.frac (-67335763249314697916231472632737959282575676985779890852264034477012543354356748289985) (((693 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 296 : Nat) : Int) + (-67335763249314697916231472632737959282575676985779890852264034477012543354356748289985 : Int) * 3) * (((693 * 2 ^ 296 : Nat) : Int) : Int) = (29409639572565893555802768394937764462221292357874968838668425473519403002789819338774509631 : Int) * 3 * ((693 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G012082P07AtanDown ^ 2)) * q11EdgeS005G012082P07AtanH2)) = N3.frac (29409639572565893555802768394937764462221292357874968838668425473519403002789819338774509631) (((693 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (29409639572565893555802768394937764462221292357874968838668425473519403002789819338774509631 : Int) * ((693 * 2 ^ 296 : Nat) : Int) = (29409639572565893555802768394937764462221292357874968838668425473519403002789819338774509631 : Int) * ((693 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G012082P07AtanDown ^ 2)) * q11EdgeS005G012082P07AtanH2)) = q11EdgeS005G012082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G012082P07AtanDown ^ 2) 1 4 q11EdgeS005G012082P07AtanH2 q11EdgeS005G012082P07AtanH1 q11EdgeS005G012082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_fa87ef05485498ac : q11EdgeS005G012082P07AtanH0 = N3.frac (1666598850203693200084749383302533593544885732900151758716884968452250878637666755598564389914435127963160443333057) (((693 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS005G012082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P07AtanH0_exact : hsum (-q11EdgeS005G012082P07AtanDown ^ 2) 0 6 = q11EdgeS005G012082P07AtanH0 := by
  have hBridge1 : q11EdgeS005G012082P07AtanDown = N3.frac (-268480255) (137438953472) := by simp only [q11EdgeS005G012082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-268480255 : Int) * (-268480255 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (72081647324865025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G012082P07AtanDown * q11EdgeS005G012082P07AtanDown) = N3.frac (72081647324865025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P07AtanDown ^ 2) = (q11EdgeS005G012082P07AtanDown * q11EdgeS005G012082P07AtanDown) := pow_two q11EdgeS005G012082P07AtanDown
  have hBridge8 : (q11EdgeS005G012082P07AtanDown ^ 2) = N3.frac (72081647324865025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082P07AtanDown ^ 2)) = N3.frac (-72081647324865025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (72081647324865025) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082P07AtanH0 = N3.frac (1666598850203693200084749383302533593544885732900151758716884968452250878637666755598564389914435127963160443333057) (((693 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_fa87ef05485498ac
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G012082P07AtanH1 = N3.frac (29409639572565893555802768394937764462221292357874968838668425473519403002789819338774509631) (((693 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_5d41032330cf1f72
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-72081647324865025 : Int) * (29409639572565893555802768394937764462221292357874968838668425473519403002789819338774509631 : Int) * (((693 * 2 ^ 370 : Nat) : Int) : Int) = (-2119895267621088918511558277219865774625646757087772871338258093676272463063353467257707345056306797637555775 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G012082P07AtanDown ^ 2)) * q11EdgeS005G012082P07AtanH1) = N3.frac (-2119895267621088918511558277219865774625646757087772871338258093676272463063353467257707345056306797637555775) (((693 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 370 : Nat) : Int) + (-2119895267621088918511558277219865774625646757087772871338258093676272463063353467257707345056306797637555775 : Int) * 1) * (((693 * 2 ^ 370 : Nat) : Int) : Int) = (1666598850203693200084749383302533593544885732900151758716884968452250878637666755598564389914435127963160443333057 : Int) * 1 * ((693 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G012082P07AtanDown ^ 2)) * q11EdgeS005G012082P07AtanH1)) = N3.frac (1666598850203693200084749383302533593544885732900151758716884968452250878637666755598564389914435127963160443333057) (((693 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1666598850203693200084749383302533593544885732900151758716884968452250878637666755598564389914435127963160443333057 : Int) * ((693 * 2 ^ 370 : Nat) : Int) = (1666598850203693200084749383302533593544885732900151758716884968452250878637666755598564389914435127963160443333057 : Int) * ((693 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G012082P07AtanDown ^ 2)) * q11EdgeS005G012082P07AtanH1)) = q11EdgeS005G012082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G012082P07AtanDown ^ 2) 0 5 q11EdgeS005G012082P07AtanH1 q11EdgeS005G012082P07AtanH0 q11EdgeS005G012082P07AtanH1_exact hBridge33
theorem q11EdgeS005G012082P07AtanP0_exact : (q11EdgeS005G012082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G012082P07AtanP0 := by
  have hBridge1 : q11EdgeS005G012082P07AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G012082P07AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G012082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_015c61fa272a0fec : q11EdgeS005G012082P07AtanP1 = N3.frac (72081647324865025) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS005G012082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P07AtanP1_exact : (q11EdgeS005G012082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G012082P07AtanP1 := by
  have hBridge1 : q11EdgeS005G012082P07AtanP1 = N3.frac (72081647324865025) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_015c61fa272a0fec
  have hBridge2 : q11EdgeS005G012082P07AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G012082P07AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082P07AtanDown = N3.frac (-268480255) (137438953472) := by simp only [q11EdgeS005G012082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-268480255 : Int) * (-268480255 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (72081647324865025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G012082P07AtanDown * q11EdgeS005G012082P07AtanDown) = N3.frac (72081647324865025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P07AtanDown ^ 2) = (q11EdgeS005G012082P07AtanDown * q11EdgeS005G012082P07AtanDown) := pow_two q11EdgeS005G012082P07AtanDown
  have hBridge10 : (q11EdgeS005G012082P07AtanDown ^ 2) = N3.frac (72081647324865025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (72081647324865025 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (72081647324865025 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G012082P07AtanP0 * (q11EdgeS005G012082P07AtanDown ^ 2)) = N3.frac (72081647324865025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (72081647324865025 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (72081647324865025 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G012082P07AtanP0 * (q11EdgeS005G012082P07AtanDown ^ 2)) = q11EdgeS005G012082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P07AtanDown ^ 2) 0 q11EdgeS005G012082P07AtanP0 q11EdgeS005G012082P07AtanP1 q11EdgeS005G012082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3d4fe94e487fe7df : q11EdgeS005G012082P07AtanP2 = N3.frac (5195763881066221214929634468250625) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS005G012082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P07AtanP2_exact : (q11EdgeS005G012082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G012082P07AtanP2 := by
  have hBridge1 : q11EdgeS005G012082P07AtanP2 = N3.frac (5195763881066221214929634468250625) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_3d4fe94e487fe7df
  have hBridge2 : q11EdgeS005G012082P07AtanP1 = N3.frac (72081647324865025) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_015c61fa272a0fec
  have hBridge3 : q11EdgeS005G012082P07AtanDown = N3.frac (-268480255) (137438953472) := by simp only [q11EdgeS005G012082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-268480255 : Int) * (-268480255 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (72081647324865025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G012082P07AtanDown * q11EdgeS005G012082P07AtanDown) = N3.frac (72081647324865025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P07AtanDown ^ 2) = (q11EdgeS005G012082P07AtanDown * q11EdgeS005G012082P07AtanDown) := pow_two q11EdgeS005G012082P07AtanDown
  have hBridge10 : (q11EdgeS005G012082P07AtanDown ^ 2) = N3.frac (72081647324865025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (72081647324865025 : Int) * (72081647324865025 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (5195763881066221214929634468250625 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G012082P07AtanP1 * (q11EdgeS005G012082P07AtanDown ^ 2)) = N3.frac (5195763881066221214929634468250625) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5195763881066221214929634468250625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (5195763881066221214929634468250625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G012082P07AtanP1 * (q11EdgeS005G012082P07AtanDown ^ 2)) = q11EdgeS005G012082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P07AtanDown ^ 2) 1 q11EdgeS005G012082P07AtanP1 q11EdgeS005G012082P07AtanP2 q11EdgeS005G012082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_72be7c3305dbc552 : q11EdgeS005G012082P07AtanP3 = N3.frac (374519219658287304355144023223120333548475996890625) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS005G012082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P07AtanP3_exact : (q11EdgeS005G012082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G012082P07AtanP3 := by
  have hBridge1 : q11EdgeS005G012082P07AtanP3 = N3.frac (374519219658287304355144023223120333548475996890625) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_72be7c3305dbc552
  have hBridge2 : q11EdgeS005G012082P07AtanP2 = N3.frac (5195763881066221214929634468250625) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_3d4fe94e487fe7df
  have hBridge3 : q11EdgeS005G012082P07AtanDown = N3.frac (-268480255) (137438953472) := by simp only [q11EdgeS005G012082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-268480255 : Int) * (-268480255 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (72081647324865025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G012082P07AtanDown * q11EdgeS005G012082P07AtanDown) = N3.frac (72081647324865025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P07AtanDown ^ 2) = (q11EdgeS005G012082P07AtanDown * q11EdgeS005G012082P07AtanDown) := pow_two q11EdgeS005G012082P07AtanDown
  have hBridge10 : (q11EdgeS005G012082P07AtanDown ^ 2) = N3.frac (72081647324865025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5195763881066221214929634468250625 : Int) * (72081647324865025 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (374519219658287304355144023223120333548475996890625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G012082P07AtanP2 * (q11EdgeS005G012082P07AtanDown ^ 2)) = N3.frac (374519219658287304355144023223120333548475996890625) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (374519219658287304355144023223120333548475996890625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (374519219658287304355144023223120333548475996890625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G012082P07AtanP2 * (q11EdgeS005G012082P07AtanDown ^ 2)) = q11EdgeS005G012082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P07AtanDown ^ 2) 2 q11EdgeS005G012082P07AtanP2 q11EdgeS005G012082P07AtanP3 q11EdgeS005G012082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_beabc25250116910 : q11EdgeS005G012082P07AtanP4 = N3.frac (26995962307792321754379050702645234104343071932077122301147812890625) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS005G012082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P07AtanP4_exact : (q11EdgeS005G012082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G012082P07AtanP4 := by
  have hBridge1 : q11EdgeS005G012082P07AtanP4 = N3.frac (26995962307792321754379050702645234104343071932077122301147812890625) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_beabc25250116910
  have hBridge2 : q11EdgeS005G012082P07AtanP3 = N3.frac (374519219658287304355144023223120333548475996890625) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_72be7c3305dbc552
  have hBridge3 : q11EdgeS005G012082P07AtanDown = N3.frac (-268480255) (137438953472) := by simp only [q11EdgeS005G012082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-268480255 : Int) * (-268480255 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (72081647324865025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G012082P07AtanDown * q11EdgeS005G012082P07AtanDown) = N3.frac (72081647324865025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P07AtanDown ^ 2) = (q11EdgeS005G012082P07AtanDown * q11EdgeS005G012082P07AtanDown) := pow_two q11EdgeS005G012082P07AtanDown
  have hBridge10 : (q11EdgeS005G012082P07AtanDown ^ 2) = N3.frac (72081647324865025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (374519219658287304355144023223120333548475996890625 : Int) * (72081647324865025 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (26995962307792321754379050702645234104343071932077122301147812890625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G012082P07AtanP3 * (q11EdgeS005G012082P07AtanDown ^ 2)) = N3.frac (26995962307792321754379050702645234104343071932077122301147812890625) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26995962307792321754379050702645234104343071932077122301147812890625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (26995962307792321754379050702645234104343071932077122301147812890625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G012082P07AtanP3 * (q11EdgeS005G012082P07AtanDown ^ 2)) = q11EdgeS005G012082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P07AtanDown ^ 2) 3 q11EdgeS005G012082P07AtanP3 q11EdgeS005G012082P07AtanP4 q11EdgeS005G012082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_146203d2f296a5aa : q11EdgeS005G012082P07AtanP5 = N3.frac (1945913434265635456029581738487569896932730021341855778278196981894522622783212890625) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS005G012082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P07AtanP5_exact : (q11EdgeS005G012082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G012082P07AtanP5 := by
  have hBridge1 : q11EdgeS005G012082P07AtanP5 = N3.frac (1945913434265635456029581738487569896932730021341855778278196981894522622783212890625) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_146203d2f296a5aa
  have hBridge2 : q11EdgeS005G012082P07AtanP4 = N3.frac (26995962307792321754379050702645234104343071932077122301147812890625) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_beabc25250116910
  have hBridge3 : q11EdgeS005G012082P07AtanDown = N3.frac (-268480255) (137438953472) := by simp only [q11EdgeS005G012082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-268480255 : Int) * (-268480255 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (72081647324865025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G012082P07AtanDown * q11EdgeS005G012082P07AtanDown) = N3.frac (72081647324865025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P07AtanDown ^ 2) = (q11EdgeS005G012082P07AtanDown * q11EdgeS005G012082P07AtanDown) := pow_two q11EdgeS005G012082P07AtanDown
  have hBridge10 : (q11EdgeS005G012082P07AtanDown ^ 2) = N3.frac (72081647324865025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (26995962307792321754379050702645234104343071932077122301147812890625 : Int) * (72081647324865025 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (1945913434265635456029581738487569896932730021341855778278196981894522622783212890625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G012082P07AtanP4 * (q11EdgeS005G012082P07AtanDown ^ 2)) = N3.frac (1945913434265635456029581738487569896932730021341855778278196981894522622783212890625) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1945913434265635456029581738487569896932730021341855778278196981894522622783212890625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (1945913434265635456029581738487569896932730021341855778278196981894522622783212890625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G012082P07AtanP4 * (q11EdgeS005G012082P07AtanDown ^ 2)) = q11EdgeS005G012082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P07AtanDown ^ 2) 4 q11EdgeS005G012082P07AtanP4 q11EdgeS005G012082P07AtanP5 q11EdgeS005G012082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ad666df6ea8f1dc1 : q11EdgeS005G012082P07AtanP6 = N3.frac (140264645893452455642749851495243799411839284900964876236231773602127290407062348321414884668212890625) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS005G012082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P07AtanP6_exact : (q11EdgeS005G012082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G012082P07AtanP6 := by
  have hBridge1 : q11EdgeS005G012082P07AtanP6 = N3.frac (140264645893452455642749851495243799411839284900964876236231773602127290407062348321414884668212890625) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_ad666df6ea8f1dc1
  have hBridge2 : q11EdgeS005G012082P07AtanP5 = N3.frac (1945913434265635456029581738487569896932730021341855778278196981894522622783212890625) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_146203d2f296a5aa
  have hBridge3 : q11EdgeS005G012082P07AtanDown = N3.frac (-268480255) (137438953472) := by simp only [q11EdgeS005G012082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-268480255 : Int) * (-268480255 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (72081647324865025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G012082P07AtanDown * q11EdgeS005G012082P07AtanDown) = N3.frac (72081647324865025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P07AtanDown ^ 2) = (q11EdgeS005G012082P07AtanDown * q11EdgeS005G012082P07AtanDown) := pow_two q11EdgeS005G012082P07AtanDown
  have hBridge10 : (q11EdgeS005G012082P07AtanDown ^ 2) = N3.frac (72081647324865025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1945913434265635456029581738487569896932730021341855778278196981894522622783212890625 : Int) * (72081647324865025 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (140264645893452455642749851495243799411839284900964876236231773602127290407062348321414884668212890625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G012082P07AtanP5 * (q11EdgeS005G012082P07AtanDown ^ 2)) = N3.frac (140264645893452455642749851495243799411839284900964876236231773602127290407062348321414884668212890625) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (140264645893452455642749851495243799411839284900964876236231773602127290407062348321414884668212890625 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (140264645893452455642749851495243799411839284900964876236231773602127290407062348321414884668212890625 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G012082P07AtanP5 * (q11EdgeS005G012082P07AtanDown ^ 2)) = q11EdgeS005G012082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P07AtanDown ^ 2) 5 q11EdgeS005G012082P07AtanP5 q11EdgeS005G012082P07AtanP6 q11EdgeS005G012082P07AtanP5_exact hBridge19
def q11EdgeS005G012082P07AtanSeries : QI := ⟨((-109876915925231758786521042988892769289325852385097785503991741959436561335834888714005631698287755491012560700593034157909513169095006694291307595 : Rat) / (9009 * 2 ^ 481)), ((-109876915874074805136684148637651637522571383059613720742938087306692176608703036357609057848462787728702537763644261812714269569408648133668733877 : Rat) / (9009 * 2 ^ 481))⟩
def q11EdgeS005G012082P07AtanShifted : QI := ⟨((6518173672091863447353519545173897859767328908098511293306124469435957112929750090177505182067561487601093583186115245848176386101226468124122715935188553647100473 : Rat) / (4295825958251953125 * 2 ^ 481)), ((6518173672116256983807878707080344425308034449279270058409946289371669586379215094408698948580400824782645217815815319575741563489216164447175569028135003236494791 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS005G012082P07AtanPositive : QI := ⟨((6518173672091863447353519545173897859767328908098511293306124469435957112929750090177505182067561487601093583186115245848176386101226468124122715935188553647100473 : Rat) / (4295825958251953125 * 2 ^ 481)), ((6518173672116256983807878707080344425308034449279270058409946289371669586379215094408698948580400824782645217815815319575741563489216164447175569028135003236494791 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS005G012082P07AtanValue : QI := ⟨((-267209049359 : Rat) / 1099511627776), ((-267209049357 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_a11179b32599a1d3 : q11EdgeS005G012082P07AtanSeries.lo = N3.frac (-109876915925231758786521042988892769289325852385097785503991741959436561335834888714005631698287755491012560700593034157909513169095006694291307595) (((9009 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G012082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ffef7331efc1045a : q11EdgeS005G012082P07AtanSeries.hi = N3.frac (-109876915874074805136684148637651637522571383059613720742938087306692176608703036357609057848462787728702537763644261812714269569408648133668733877) (((9009 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G012082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P07AtanSeries_exact : atser q11EdgeS005G012082P07AtanRatio = q11EdgeS005G012082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G012082P07AtanRatio q11EdgeS005G012082P07AtanDown q11EdgeS005G012082P07AtanUp q11EdgeS005G012082P07AtanH0 q11EdgeS005G012082P07AtanP6 q11EdgeS005G012082P07AtanSeries
    q11EdgeS005G012082P07AtanDown_exact q11EdgeS005G012082P07AtanUp_exact q11EdgeS005G012082P07AtanH0_exact q11EdgeS005G012082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G012082P07AtanDown = N3.frac (-268480255) (137438953472) := by simp only [q11EdgeS005G012082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G012082P07AtanUp = N3.frac (-2147842039) (1099511627776) := by simp only [q11EdgeS005G012082P07AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G012082P07AtanH0 = N3.frac (1666598850203693200084749383302533593544885732900151758716884968452250878637666755598564389914435127963160443333057) (((693 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_fa87ef05485498ac
  have hBridge7 : q11EdgeS005G012082P07AtanP6 = N3.frac (140264645893452455642749851495243799411839284900964876236231773602127290407062348321414884668212890625) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_ad666df6ea8f1dc1
  have hInt8 : 0 < (137438953472 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-268480255 : Int) * 1 < (0 : Int) * 137438953472 := by decide +kernel
  have hBridge11 : q11EdgeS005G012082P07AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (-268480255 : Int) * (1666598850203693200084749383302533593544885732900151758716884968452250878637666755598564389914435127963160443333057 : Int) * (((693 * 2 ^ 407 : Nat) : Int) : Int) = (-447448884285394352300519536040156961340997275514894633719007749135727271220614823148125245038146971336506946431972193289535 : Int) * 137438953472 * ((693 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G012082P07AtanDown * q11EdgeS005G012082P07AtanH0) = N3.frac (-447448884285394352300519536040156961340997275514894633719007749135727271220614823148125245038146971336506946431972193289535) (((693 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G012082P07AtanDown) = N3.frac (268480255) (137438953472) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-268480255) (137438953472))
  have hInt18 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (268480255 : Int) * (140264645893452455642749851495243799411839284900964876236231773602127290407062348321414884668212890625 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (37658287896958818121341669030655186553259461229228699717946946815801403470947153078232290196517387269287109375 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G012082P07AtanDown) * q11EdgeS005G012082P07AtanP6) = N3.frac (37658287896958818121341669030655186553259461229228699717946946815801403470947153078232290196517387269287109375) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (37658287896958818121341669030655186553259461229228699717946946815801403470947153078232290196517387269287109375 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (37658287896958818121341669030655186553259461229228699717946946815801403470947153078232290196517387269287109375 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G012082P07AtanDown) * q11EdgeS005G012082P07AtanP6) / (13 : Rat)) = N3.frac (37658287896958818121341669030655186553259461229228699717946946815801403470947153078232290196517387269287109375) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((693 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt33 : ((-447448884285394352300519536040156961340997275514894633719007749135727271220614823148125245038146971336506946431972193289535 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (37658287896958818121341669030655186553259461229228699717946946815801403470947153078232290196517387269287109375 : Int) * ((693 * 2 ^ 407 : Nat) : Int)) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (-109876915925231758786521042988892769289325852385097785503991741959436561335834888714005631698287755491012560700593034157909513169095006694291307595 : Int) * ((693 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G012082P07AtanDown * q11EdgeS005G012082P07AtanH0) - (((-q11EdgeS005G012082P07AtanDown) * q11EdgeS005G012082P07AtanP6) / (13 : Rat))) = N3.frac (-109876915925231758786521042988892769289325852385097785503991741959436561335834888714005631698287755491012560700593034157909513169095006694291307595) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((693 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt36 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt38 : ((-447448884285394352300519536040156961340997275514894633719007749135727271220614823148125245038146971336506946431972193289535 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (37658287896958818121341669030655186553259461229228699717946946815801403470947153078232290196517387269287109375 : Int) * ((693 * 2 ^ 407 : Nat) : Int)) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (-109876915925231758786521042988892717094938827200175869324438465471347998518221625003027822623819468790267349967838867727955300795996251462357713845 : Int) * ((693 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G012082P07AtanDown * q11EdgeS005G012082P07AtanH0) + (((-q11EdgeS005G012082P07AtanDown) * q11EdgeS005G012082P07AtanP6) / (13 : Rat))) = N3.frac (-109876915925231758786521042988892717094938827200175869324438465471347998518221625003027822623819468790267349967838867727955300795996251462357713845) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-2147842039 : Int) * 137438953472 - (-268480255 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := by decide +kernel
  have hBridge44 : (q11EdgeS005G012082P07AtanUp - q11EdgeS005G012082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt48 : ((-109876915925231758786521042988892717094938827200175869324438465471347998518221625003027822623819468790267349967838867727955300795996251462357713845 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 481 : Nat) : Int)) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (-109876915874074805136684148637651637522571383059613720742938087306692176608703036357609057848462787728702537763644261812714269569408648133668733877 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G012082P07AtanDown * q11EdgeS005G012082P07AtanH0) + (((-q11EdgeS005G012082P07AtanDown) * q11EdgeS005G012082P07AtanP6) / (13 : Rat))) + (q11EdgeS005G012082P07AtanUp - q11EdgeS005G012082P07AtanDown)) = N3.frac (-109876915874074805136684148637651637522571383059613720742938087306692176608703036357609057848462787728702537763644261812714269569408648133668733877) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G012082P07AtanSeries.lo = N3.frac (-109876915925231758786521042988892769289325852385097785503991741959436561335834888714005631698287755491012560700593034157909513169095006694291307595) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a11179b32599a1d3
  have hBridge53 : q11EdgeS005G012082P07AtanSeries.hi = N3.frac (-109876915874074805136684148637651637522571383059613720742938087306692176608703036357609057848462787728702537763644261812714269569408648133668733877) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ffef7331efc1045a
  have hInt54 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt56 : (-109876915925231758786521042988892769289325852385097785503991741959436561335834888714005631698287755491012560700593034157909513169095006694291307595 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) = (-109876915925231758786521042988892769289325852385097785503991741959436561335834888714005631698287755491012560700593034157909513169095006694291307595 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G012082P07AtanDown * q11EdgeS005G012082P07AtanH0) - (((-q11EdgeS005G012082P07AtanDown) * q11EdgeS005G012082P07AtanP6) / (13 : Rat))) = q11EdgeS005G012082P07AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt60 : (-109876915874074805136684148637651637522571383059613720742938087306692176608703036357609057848462787728702537763644261812714269569408648133668733877 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) = (-109876915874074805136684148637651637522571383059613720742938087306692176608703036357609057848462787728702537763644261812714269569408648133668733877 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G012082P07AtanDown * q11EdgeS005G012082P07AtanH0) + (((-q11EdgeS005G012082P07AtanDown) * q11EdgeS005G012082P07AtanP6) / (13 : Rat))) + (q11EdgeS005G012082P07AtanUp - q11EdgeS005G012082P07AtanDown)) = q11EdgeS005G012082P07AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_da6487b0d9adf3a2 : q11EdgeS005G012082P07AtanShifted.lo = N3.frac (6518173672091863447353519545173897859767328908098511293306124469435957112929750090177505182067561487601093583186115245848176386101226468124122715935188553647100473) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G012082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b331fd495f1faf69 : q11EdgeS005G012082P07AtanShifted.hi = N3.frac (6518173672116256983807878707080344425308034449279270058409946289371669586379215094408698948580400824782645217815815319575741563489216164447175569028135003236494791) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G012082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P07AtanShifted_exact : atanS q11EdgeS005G012082P07AtanReduced = q11EdgeS005G012082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G012082P07AtanReduced q11EdgeS005G012082P07AtanRatio q11EdgeS005G012082P07AtanIndex q11EdgeS005G012082P07AtanSeries q11EdgeS005G012082P07AtanShifted
    q11EdgeS005G012082P07AtanIndex_exact q11EdgeS005G012082P07AtanRatio_exact q11EdgeS005G012082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G012082P07AtanSeries.lo = N3.frac (-109876915925231758786521042988892769289325852385097785503991741959436561335834888714005631698287755491012560700593034157909513169095006694291307595) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a11179b32599a1d3
  have hBridge9 : q11EdgeS005G012082P07AtanSeries.hi = N3.frac (-109876915874074805136684148637651637522571383059613720742938087306692176608703036357609057848462787728702537763644261812714269569408648133668733877) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ffef7331efc1045a
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) + (-109876915925231758786521042988892769289325852385097785503991741959436561335834888714005631698287755491012560700593034157909513169095006694291307595 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (6518173672091863447353519545173897859767328908098511293306124469435957112929750090177505182067561487601093583186115245848176386101226468124122715935188553647100473 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G012082P07AtanSeries.lo) = N3.frac (6518173672091863447353519545173897859767328908098511293306124469435957112929750090177505182067561487601093583186115245848176386101226468124122715935188553647100473) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) + (-109876915874074805136684148637651637522571383059613720742938087306692176608703036357609057848462787728702537763644261812714269569408648133668733877 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (6518173672116256983807878707080344425308034449279270058409946289371669586379215094408698948580400824782645217815815319575741563489216164447175569028135003236494791 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G012082P07AtanSeries.hi) = N3.frac (6518173672116256983807878707080344425308034449279270058409946289371669586379215094408698948580400824782645217815815319575741563489216164447175569028135003236494791) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G012082P07AtanShifted.lo = N3.frac (6518173672091863447353519545173897859767328908098511293306124469435957112929750090177505182067561487601093583186115245848176386101226468124122715935188553647100473) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_da6487b0d9adf3a2
  have hBridge21 : q11EdgeS005G012082P07AtanShifted.hi = N3.frac (6518173672116256983807878707080344425308034449279270058409946289371669586379215094408698948580400824782645217815815319575741563489216164447175569028135003236494791) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b331fd495f1faf69
  have hInt22 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (6518173672091863447353519545173897859767328908098511293306124469435957112929750090177505182067561487601093583186115245848176386101226468124122715935188553647100473 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (6518173672091863447353519545173897859767328908098511293306124469435957112929750090177505182067561487601093583186115245848176386101226468124122715935188553647100473 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G012082P07AtanSeries.lo) = q11EdgeS005G012082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (6518173672116256983807878707080344425308034449279270058409946289371669586379215094408698948580400824782645217815815319575741563489216164447175569028135003236494791 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (6518173672116256983807878707080344425308034449279270058409946289371669586379215094408698948580400824782645217815815319575741563489216164447175569028135003236494791 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G012082P07AtanSeries.hi) = q11EdgeS005G012082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G012082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_d3316be3fd029856 : q11EdgeS005G012082P07AtanPositive.lo = N3.frac (6518173672091863447353519545173897859767328908098511293306124469435957112929750090177505182067561487601093583186115245848176386101226468124122715935188553647100473) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G012082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_26d0e265f7ec48d3 : q11EdgeS005G012082P07AtanPositive.hi = N3.frac (6518173672116256983807878707080344425308034449279270058409946289371669586379215094408698948580400824782645217815815319575741563489216164447175569028135003236494791) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G012082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P07AtanPositive_exact : atanP q11EdgeS005G012082P07AtanMagnitude = q11EdgeS005G012082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G012082P07AtanMagnitude q11EdgeS005G012082P07AtanReduced q11EdgeS005G012082P07AtanShifted q11EdgeS005G012082P07AtanPositive
    q11EdgeS005G012082P07AtanReduced_exact q11EdgeS005G012082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G012082P07AtanMagnitude = N3.frac (27710169655783680133) (111768143426562500000) := by simp only [q11EdgeS005G012082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (111768143426562500000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (27710169655783680133 : Int) * 1 ≤ (1 : Int) * 111768143426562500000 := by decide +kernel
  have hBridge8 : q11EdgeS005G012082P07AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G012082P07AtanShifted.lo = N3.frac (6518173672091863447353519545173897859767328908098511293306124469435957112929750090177505182067561487601093583186115245848176386101226468124122715935188553647100473) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_da6487b0d9adf3a2
  have hBridge10 : q11EdgeS005G012082P07AtanShifted.hi = N3.frac (6518173672116256983807878707080344425308034449279270058409946289371669586379215094408698948580400824782645217815815319575741563489216164447175569028135003236494791) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b331fd495f1faf69
  have hBridge11 : q11EdgeS005G012082P07AtanPositive.lo = N3.frac (6518173672091863447353519545173897859767328908098511293306124469435957112929750090177505182067561487601093583186115245848176386101226468124122715935188553647100473) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d3316be3fd029856
  have hBridge12 : q11EdgeS005G012082P07AtanPositive.hi = N3.frac (6518173672116256983807878707080344425308034449279270058409946289371669586379215094408698948580400824782645217815815319575741563489216164447175569028135003236494791) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_26d0e265f7ec48d3
  have hInt13 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (6518173672091863447353519545173897859767328908098511293306124469435957112929750090177505182067561487601093583186115245848176386101226468124122715935188553647100473 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (6518173672091863447353519545173897859767328908098511293306124469435957112929750090177505182067561487601093583186115245848176386101226468124122715935188553647100473 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G012082P07AtanShifted.lo = q11EdgeS005G012082P07AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (6518173672116256983807878707080344425308034449279270058409946289371669586379215094408698948580400824782645217815815319575741563489216164447175569028135003236494791 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (6518173672116256983807878707080344425308034449279270058409946289371669586379215094408698948580400824782645217815815319575741563489216164447175569028135003236494791 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G012082P07AtanShifted.hi = q11EdgeS005G012082P07AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G012082P07AtanValue_exact : atanI q11EdgeS005G012082P07AtanArgument = q11EdgeS005G012082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G012082P07AtanArgument q11EdgeS005G012082P07AtanMagnitude q11EdgeS005G012082P07AtanPositive q11EdgeS005G012082P07AtanValue
    q11EdgeS005G012082P07AtanMagnitude_exact q11EdgeS005G012082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G012082P07AtanArgument = N3.frac (-27710169655783680133) (111768143426562500000) := by simp only [q11EdgeS005G012082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (111768143426562500000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-27710169655783680133 : Int) * 1 < (0 : Int) * 111768143426562500000 := by decide +kernel
  have hBridge8 : q11EdgeS005G012082P07AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G012082P07AtanPositive.lo = N3.frac (6518173672091863447353519545173897859767328908098511293306124469435957112929750090177505182067561487601093583186115245848176386101226468124122715935188553647100473) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d3316be3fd029856
  have hBridge10 : q11EdgeS005G012082P07AtanPositive.hi = N3.frac (6518173672116256983807878707080344425308034449279270058409946289371669586379215094408698948580400824782645217815815319575741563489216164447175569028135003236494791) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_26d0e265f7ec48d3
  have hBridge11 : (-q11EdgeS005G012082P07AtanPositive.hi) = N3.frac (-6518173672116256983807878707080344425308034449279270058409946289371669586379215094408698948580400824782645217815815319575741563489216164447175569028135003236494791) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (6518173672116256983807878707080344425308034449279270058409946289371669586379215094408698948580400824782645217815815319575741563489216164447175569028135003236494791) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-267209049359 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) ≤ (-6518173672116256983807878707080344425308034449279270058409946289371669586379215094408698948580400824782645217815815319575741563489216164447175569028135003236494791 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 25894237709735280273114016837298517676553206099947115102281698570338813824835056669455900503508545707348514218129038842857883605900251141771688249958584059045085184 rfl
  have hInt14 : (-6518173672116256983807878707080344425308034449279270058409946289371669586379215094408698948580400824782645217815815319575741563489216164447175569028135003236494791 : Int) * 1099511627776 < ((-267209049359 : Int)+1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 926739205430405392509466289538864877013841655550555164909372986958867978894256677086303096897146553564267327960850936867277768091436787691095750041415940954914815 rfl
  have hBridge15 : (rdn (-q11EdgeS005G012082P07AtanPositive.hi)) = N3.frac (-267209049359) 1099511627776 := root129_rdn_cert (-267209049359 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G012082P07AtanPositive.lo) = N3.frac (-6518173672091863447353519545173897859767328908098511293306124469435957112929750090177505182067561487601093583186115245848176386101226468124122715935188553647100473) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (6518173672091863447353519545173897859767328908098511293306124469435957112929750090177505182067561487601093583186115245848176386101226468124122715935188553647100473) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-267209049357 : Int)-1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) < (-6518173672091863447353519545173897859767328908098511293306124469435957112929750090177505182067561487601093583186115245848176386101226468124122715935188553647100473 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 25894237768715232246186728416086954294145229214532199711272616369769580499692328977110155731155611275530871730901549214135461148384327670215451261993457469150461951 rfl
  have hInt19 : (-6518173672091863447353519545173897859767328908098511293306124469435957112929750090177505182067561487601093583186115245848176386101226468124122715935188553647100473 : Int) * 1099511627776 ≤ (-267209049357 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 926739146450453419436754710750428259421818540965470555918455187528101304036984369432047869250080985381909815188340565589700225607360259247332738006542530849538048 rfl
  have hBridge20 : (rup (-q11EdgeS005G012082P07AtanPositive.lo)) = N3.frac (-267209049357) 1099511627776 := root129_rup_cert (-267209049357 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G012082P07AtanValue.lo = N3.frac (-267209049359) (1099511627776) := by simp only [q11EdgeS005G012082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G012082P07AtanValue.hi = N3.frac (-267209049357) (1099511627776) := by simp only [q11EdgeS005G012082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-267209049359 : Int) * 1099511627776 = (-267209049359 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G012082P07AtanPositive.hi)) = q11EdgeS005G012082P07AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-267209049357 : Int) * 1099511627776 = (-267209049357 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G012082P07AtanPositive.lo)) = q11EdgeS005G012082P07AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G012082P07 : EV := ⟨⟨((-1150280543 : Rat) / 34359738368), ((-36808977367 : Rat) / 1099511627776)⟩, ⟨((154627265365 : Rat) / 1099511627776), ((154627265383 : Rat) / 1099511627776)⟩, ⟨((-267209049359 : Rat) / 1099511627776), ((-267209049357 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G012082P07AtU_exact : edge q11EdgeS005G012082P07U q11EdgeS005G012082Y = q11EdgeS005G012082P07 := by
  refine q11Edge082_exact q11EdgeS005G012082P07U q11EdgeS005G012082Y q11EdgeS005G012082P07LogArgument q11EdgeS005G012082P07AtanArgument q11EdgeS005G012082P07LogValue q11EdgeS005G012082P07AtanValue q11EdgeS005G012082P07
    q11EdgeS005G012082P07LogArgument_exact q11EdgeS005G012082P07AtanArgument_exact q11EdgeS005G012082P07LogValue_exact q11EdgeS005G012082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G012082P07U = N3.frac (-27710169655783680133) (100044978949014805625) := by simp only [q11EdgeS005G012082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G012082Y = N3.frac (178829029482500000) (160071966318423689) := by simp only [q11EdgeS005G012082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (100044978949014805625 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-27710169655783680133 : Int) * 1 < (0 : Int) * 100044978949014805625 := by decide +kernel
  have hBridge19 : q11EdgeS005G012082P07U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (160071966318423689 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 160071966318423689 ≤ (178829029482500000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G012082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G012082P07LogValue.lo = N3.frac (154627265365) (549755813888) := by simp only [q11EdgeS005G012082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G012082P07LogValue.hi = N3.frac (154627265383) (549755813888) := by simp only [q11EdgeS005G012082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (154627265365 : Int) * (1099511627776 : Int) = (154627265365 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P07LogValue.lo) = N3.frac (154627265365) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (154627265383 : Int) * (1099511627776 : Int) = (154627265383 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P07LogValue.hi) = N3.frac (154627265383) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G012082P07AtanValue.lo = N3.frac (-267209049359) (1099511627776) := by simp only [q11EdgeS005G012082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G012082P07AtanValue.hi = N3.frac (-267209049357) (1099511627776) := by simp only [q11EdgeS005G012082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((154627265383 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-944884362393 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P07LogValue.hi) - (1 : Rat)) = N3.frac (-944884362393) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (100044978949014805625 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (110000617655046922644267991040000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-27710169655783680133 : Int) * (-944884362393 : Int) * (110000617655046922644267991040000 : Int) = (26182905987007018887204766438269 : Int) * 100044978949014805625 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G012082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P07LogValue.hi) - (1 : Rat))) = N3.frac (26182905987007018887204766438269) (110000617655046922644267991040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (160071966318423689 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (5500030882752346132213399552 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (178829029482500000 : Int) * (-267209049359 : Int) * (5500030882752346132213399552 : Int) = (-1493272967681606522709921875 : Int) * 160071966318423689 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G012082Y * q11EdgeS005G012082P07AtanValue.lo) = N3.frac (-1493272967681606522709921875) (5500030882752346132213399552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (110000617655046922644267991040000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (5500030882752346132213399552 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (110000617655046922644267991040000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((26182905987007018887204766438269 : Int) * 5500030882752346132213399552 + (-1493272967681606522709921875 : Int) * 110000617655046922644267991040000) * (110000617655046922644267991040000 : Int) = (-3682553366625111566993671061731 : Int) * 110000617655046922644267991040000 * 5500030882752346132213399552 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G012082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G012082Y * q11EdgeS005G012082P07AtanValue.lo)) = N3.frac (-3682553366625111566993671061731) (110000617655046922644267991040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((154627265365 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-944884362411 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P07LogValue.lo) - (1 : Rat)) = N3.frac (-944884362411) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (100044978949014805625 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (110000617655046922644267991040000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-27710169655783680133 : Int) * (-944884362411 : Int) * (110000617655046922644267991040000 : Int) = (26182905987505801941008872680663 : Int) * 100044978949014805625 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G012082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P07LogValue.lo) - (1 : Rat))) = N3.frac (26182905987505801941008872680663) (110000617655046922644267991040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (160071966318423689 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (5500030882752346132213399552 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (178829029482500000 : Int) * (-267209049357 : Int) * (5500030882752346132213399552 : Int) = (-1493272967670429708367265625 : Int) * 160071966318423689 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G012082Y * q11EdgeS005G012082P07AtanValue.hi) = N3.frac (-1493272967670429708367265625) (5500030882752346132213399552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (110000617655046922644267991040000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (5500030882752346132213399552 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (110000617655046922644267991040000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((26182905987505801941008872680663 : Int) * 5500030882752346132213399552 + (-1493272967670429708367265625 : Int) * 110000617655046922644267991040000) * (110000617655046922644267991040000 : Int) = (-3682553365902792226336439819337 : Int) * 110000617655046922644267991040000 * 5500030882752346132213399552 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G012082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G012082Y * q11EdgeS005G012082P07AtanValue.hi)) = N3.frac (-3682553365902792226336439819337) (110000617655046922644267991040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (110000617655046922644267991040000 : Nat) := by decide +kernel
  have hInt79 : (-36808977376 : Int) * 110000617655046922644267991040000 ≤ (-3682553366625111566993671061731 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-3682553366625111566993671061731 : Int) * 1099511627776 < ((-36808977376 : Int)+1) * 110000617655046922644267991040000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G012082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G012082Y * q11EdgeS005G012082P07AtanValue.lo))) = N3.frac (-36808977376) 1099511627776 := root129_rdn_cert (-36808977376 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (110000617655046922644267991040000 : Nat) := by decide +kernel
  have hInt83 : ((-36808977367 : Int)-1) * 110000617655046922644267991040000 < (-3682553365902792226336439819337 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-3682553365902792226336439819337 : Int) * 1099511627776 ≤ (-36808977367 : Int) * 110000617655046922644267991040000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G012082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G012082Y * q11EdgeS005G012082P07AtanValue.hi))) = N3.frac (-36808977367) 1099511627776 := root129_rup_cert (-36808977367 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G012082P07.g.lo = N3.frac (-1150280543) (34359738368) := by simp only [q11EdgeS005G012082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-36808977376 : Int) * 34359738368 = (-1150280543 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G012082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G012082Y * q11EdgeS005G012082P07AtanValue.lo))) = q11EdgeS005G012082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G012082P07.g.hi = N3.frac (-36808977367) (1099511627776) := by simp only [q11EdgeS005G012082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-36808977367 : Int) * 1099511627776 = (-36808977367 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G012082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G012082Y * q11EdgeS005G012082P07AtanValue.hi))) = q11EdgeS005G012082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G012082P07.l.lo = N3.frac (154627265365) (1099511627776) := by simp only [q11EdgeS005G012082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (154627265365 : Int) * 1099511627776 = (154627265365 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P07LogValue.lo) = q11EdgeS005G012082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G012082P07.l.hi = N3.frac (154627265383) (1099511627776) := by simp only [q11EdgeS005G012082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (154627265383 : Int) * 1099511627776 = (154627265383 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P07LogValue.hi) = q11EdgeS005G012082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G012082P07.a.lo = N3.frac (-267209049359) (1099511627776) := by simp only [q11EdgeS005G012082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-267209049359 : Int) * 1099511627776 = (-267209049359 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G012082P07AtanValue.lo = q11EdgeS005G012082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G012082P07.a.hi = N3.frac (-267209049357) (1099511627776) := by simp only [q11EdgeS005G012082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-267209049357 : Int) * 1099511627776 = (-267209049357 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G012082P07AtanValue.hi = q11EdgeS005G012082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G012082P07_exact : edge (q11EdgeS005G012082X - pinnedEdge 7) q11EdgeS005G012082Y = q11EdgeS005G012082P07 := by
  rw [q11EdgeS005G012082P07U_exact]
  exact q11EdgeS005G012082P07AtU_exact

end Li2Lean.P0.Q11Data
end
