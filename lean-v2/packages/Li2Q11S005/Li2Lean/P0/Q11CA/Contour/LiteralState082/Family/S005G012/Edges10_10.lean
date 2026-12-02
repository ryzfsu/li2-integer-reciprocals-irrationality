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

def q11EdgeS005G012082F01U : Rat := ((1879263200683041477061 : Rat) / 800359831592118445000)
def q11EdgeS005G012082F01LogArgument : Rat := ((4331125722082790779740464819785672589197721 : Rat) / 640575860026164198494969842909218025000000)
def q11EdgeS005G012082F01AtanArgument : Rat := ((1879263200683041477061 : Rat) / 894145147412500000000)
theorem q11EdgeS005G012082F01U_exact : q11EdgeS005G012082X + frequencyEdge 1 = q11EdgeS005G012082F01U := by
  have hBridge1 : q11EdgeS005G012082X = N3.frac (678723453294863809561) (800359831592118445000) := by simp only [q11EdgeS005G012082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((678723453294863809561 : Int) * 2 + (3 : Int) * 800359831592118445000) * (800359831592118445000 : Int) = (1879263200683041477061 : Int) * 800359831592118445000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G012082X + frequencyEdge 1) = N3.frac (1879263200683041477061) (800359831592118445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G012082F01U = N3.frac (1879263200683041477061) (800359831592118445000) := by simp only [q11EdgeS005G012082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1879263200683041477061 : Int) * 800359831592118445000 = (1879263200683041477061 : Int) * 800359831592118445000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G012082X + frequencyEdge 1) = q11EdgeS005G012082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G012082F01LogArgument_exact : q11EdgeS005G012082F01U ^ 2 + q11EdgeS005G012082Y ^ 2 = q11EdgeS005G012082F01LogArgument := by
  have hBridge1 : q11EdgeS005G012082F01U = N3.frac (1879263200683041477061) (800359831592118445000) := by simp only [q11EdgeS005G012082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (640575860026164198494969842909218025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1879263200683041477061 : Int) * (1879263200683041477061 : Int) * (640575860026164198494969842909218025000000 : Int) = (3531630177441469424295308569785672589197721 : Int) * 800359831592118445000 * 800359831592118445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082F01U * q11EdgeS005G012082F01U) = N3.frac (3531630177441469424295308569785672589197721) (640575860026164198494969842909218025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082F01U ^ 2) = (q11EdgeS005G012082F01U * q11EdgeS005G012082F01U) := pow_two q11EdgeS005G012082F01U
  have hBridge8 : (q11EdgeS005G012082F01U ^ 2) = N3.frac (3531630177441469424295308569785672589197721) (640575860026164198494969842909218025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082Y = N3.frac (178829029482500000) (160071966318423689) := by simp only [q11EdgeS005G012082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (160071966318423689 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (160071966318423689 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (25623034401046567939798793716368721 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (178829029482500000 : Int) * (178829029482500000 : Int) * (25623034401046567939798793716368721 : Int) = (31979821785652854217806250000000000 : Int) * 160071966318423689 * 160071966318423689 := by decide +kernel
  have hBridge14 : (q11EdgeS005G012082Y * q11EdgeS005G012082Y) = N3.frac (31979821785652854217806250000000000) (25623034401046567939798793716368721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G012082Y ^ 2) = (q11EdgeS005G012082Y * q11EdgeS005G012082Y) := pow_two q11EdgeS005G012082Y
  have hBridge16 : (q11EdgeS005G012082Y ^ 2) = N3.frac (31979821785652854217806250000000000) (25623034401046567939798793716368721) := hBridge15.trans hBridge14
  have hInt17 : (640575860026164198494969842909218025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (25623034401046567939798793716368721 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (640575860026164198494969842909218025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((3531630177441469424295308569785672589197721 : Int) * 25623034401046567939798793716368721 + (31979821785652854217806250000000000 : Int) * 640575860026164198494969842909218025000000) * (640575860026164198494969842909218025000000 : Int) = (4331125722082790779740464819785672589197721 : Int) * 640575860026164198494969842909218025000000 * 25623034401046567939798793716368721 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G012082F01U ^ 2) + (q11EdgeS005G012082Y ^ 2)) = N3.frac (4331125722082790779740464819785672589197721) (640575860026164198494969842909218025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G012082F01LogArgument = N3.frac (4331125722082790779740464819785672589197721) (640575860026164198494969842909218025000000) := by simp only [q11EdgeS005G012082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (640575860026164198494969842909218025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (640575860026164198494969842909218025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4331125722082790779740464819785672589197721 : Int) * 640575860026164198494969842909218025000000 = (4331125722082790779740464819785672589197721 : Int) * 640575860026164198494969842909218025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G012082F01U ^ 2) + (q11EdgeS005G012082Y ^ 2)) = q11EdgeS005G012082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G012082F01AtanArgument_exact : q11EdgeS005G012082F01U / q11EdgeS005G012082Y = q11EdgeS005G012082F01AtanArgument := by
  have hBridge1 : q11EdgeS005G012082F01U = N3.frac (1879263200683041477061) (800359831592118445000) := by simp only [q11EdgeS005G012082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082Y = N3.frac (178829029482500000) (160071966318423689) := by simp only [q11EdgeS005G012082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (160071966318423689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (178829029482500000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1879263200683041477061 : Int) * 160071966318423689 * (894145147412500000000 : Int) = (1879263200683041477061 : Int) * 800359831592118445000 * (178829029482500000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082F01U / q11EdgeS005G012082Y) = N3.frac (1879263200683041477061) (894145147412500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G012082F01AtanArgument = N3.frac (1879263200683041477061) (894145147412500000000) := by simp only [q11EdgeS005G012082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1879263200683041477061 : Int) * 894145147412500000000 = (1879263200683041477061 : Int) * 894145147412500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G012082F01U / q11EdgeS005G012082Y) = q11EdgeS005G012082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G012082F01LogK : Int := 3
def q11EdgeS005G012082F01LogDown : Rat := ((232316507593 : Rat) / 274877906944)
def q11EdgeS005G012082F01LogUp : Rat := ((929266030373 : Rat) / 1099511627776)
def q11EdgeS005G012082F01LogY : Rat := ((-42561399351 : Rat) / 507194414537)
theorem q11EdgeS005G012082F01LogK_exact : logRed q11EdgeS005G012082F01LogArgument = q11EdgeS005G012082F01LogK := by
  have hBridge1 : q11EdgeS005G012082F01LogArgument = N3.frac (4331125722082790779740464819785672589197721) (640575860026164198494969842909218025000000) := by simp only [q11EdgeS005G012082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (640575860026164198494969842909218025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (65060715418542719296272904679286849712681 : Int) * 4331125722082790779740464819785672589197721 + (-439895031378249710724277741247192559188206 : Int) * 640575860026164198494969842909218025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G012082F01LogArgument.num = (4331125722082790779740464819785672589197721 : Int) ∧ q11EdgeS005G012082F01LogArgument.den = (640575860026164198494969842909218025000000 : Nat) := N3.canonical hInt2 (65060715418542719296272904679286849712681) (-439895031378249710724277741247192559188206) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4331125722082790779740464819785672589197721 := by decide +kernel
  have hInt6 : (4331125722082790779740464819785672589197721 : Nat) < 2 ^ (141 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 4331125722082790779740464819785672589197721 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 640575860026164198494969842909218025000000 := by decide +kernel
  have hInt9 : (640575860026164198494969842909218025000000 : Nat) < 2 ^ (138 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 640575860026164198494969842909218025000000 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (640575860026164198494969842909218025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (5124606880209313587959758743273744200000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4331125722082790779740464819785672589197721 : Int) * 1 * (5124606880209313587959758743273744200000000 : Int) = (4331125722082790779740464819785672589197721 : Int) * 640575860026164198494969842909218025000000 * (8 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G012082F01LogArgument / pow2z (3 : Int)) = N3.frac (4331125722082790779740464819785672589197721) (5124606880209313587959758743273744200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (5124606880209313587959758743273744200000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (4331125722082790779740464819785672589197721 : Int) * 3 ≤ (4 : Int) * 5124606880209313587959758743273744200000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G012082F01LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (5124606880209313587959758743273744200000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 5124606880209313587959758743273744200000000 ≤ (4331125722082790779740464819785672589197721 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G012082F01LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (141 : Int) - 138 = 3 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G012082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G012082F01LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4331125722082790779740464819785672589197721 : Int) - (Nat.log2 640575860026164198494969842909218025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G012082F01LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS005G012082F01LogDown_exact : rdn (q11EdgeS005G012082F01LogArgument / pow2z q11EdgeS005G012082F01LogK) = q11EdgeS005G012082F01LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G012082F01LogK = pow2z (3 : Int) := by simp only [q11EdgeS005G012082F01LogK]
  have hBridge8 : pow2z q11EdgeS005G012082F01LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082F01LogArgument = N3.frac (4331125722082790779740464819785672589197721) (640575860026164198494969842909218025000000) := by simp only [q11EdgeS005G012082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (640575860026164198494969842909218025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5124606880209313587959758743273744200000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4331125722082790779740464819785672589197721 : Int) * 1 * (5124606880209313587959758743273744200000000 : Int) = (4331125722082790779740464819785672589197721 : Int) * 640575860026164198494969842909218025000000 * (8 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082F01LogArgument / pow2z q11EdgeS005G012082F01LogK) = N3.frac (4331125722082790779740464819785672589197721) (5124606880209313587959758743273744200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (5124606880209313587959758743273744200000000 : Nat) := by decide +kernel
  have hInt17 : (929266030372 : Int) * 5124606880209313587959758743273744200000000 ≤ (4331125722082790779740464819785672589197721 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (4331125722082790779740464819785672589197721 : Int) * 1099511627776 < ((929266030372 : Int)+1) * 5124606880209313587959758743273744200000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G012082F01LogArgument / pow2z q11EdgeS005G012082F01LogK)) = N3.frac (929266030372) 1099511627776 := root129_rdn_cert (929266030372 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G012082F01LogDown = N3.frac (232316507593) (274877906944) := by simp only [q11EdgeS005G012082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (929266030372 : Int) * 274877906944 = (232316507593 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G012082F01LogArgument / pow2z q11EdgeS005G012082F01LogK)) = q11EdgeS005G012082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G012082F01LogUp_exact : rup (q11EdgeS005G012082F01LogArgument / pow2z q11EdgeS005G012082F01LogK) = q11EdgeS005G012082F01LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G012082F01LogK = pow2z (3 : Int) := by simp only [q11EdgeS005G012082F01LogK]
  have hBridge8 : pow2z q11EdgeS005G012082F01LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082F01LogArgument = N3.frac (4331125722082790779740464819785672589197721) (640575860026164198494969842909218025000000) := by simp only [q11EdgeS005G012082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (640575860026164198494969842909218025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5124606880209313587959758743273744200000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4331125722082790779740464819785672589197721 : Int) * 1 * (5124606880209313587959758743273744200000000 : Int) = (4331125722082790779740464819785672589197721 : Int) * 640575860026164198494969842909218025000000 * (8 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082F01LogArgument / pow2z q11EdgeS005G012082F01LogK) = N3.frac (4331125722082790779740464819785672589197721) (5124606880209313587959758743273744200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (5124606880209313587959758743273744200000000 : Nat) := by decide +kernel
  have hInt17 : ((929266030373 : Int)-1) * 5124606880209313587959758743273744200000000 < (4331125722082790779740464819785672589197721 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (4331125722082790779740464819785672589197721 : Int) * 1099511627776 ≤ (929266030373 : Int) * 5124606880209313587959758743273744200000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G012082F01LogArgument / pow2z q11EdgeS005G012082F01LogK)) = N3.frac (929266030373) 1099511627776 := root129_rup_cert (929266030373 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G012082F01LogUp = N3.frac (929266030373) (1099511627776) := by simp only [q11EdgeS005G012082F01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (929266030373 : Int) * 1099511627776 = (929266030373 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G012082F01LogArgument / pow2z q11EdgeS005G012082F01LogK)) = q11EdgeS005G012082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G012082F01LogY_exact : logCoordinate q11EdgeS005G012082F01LogDown = q11EdgeS005G012082F01LogY := by
  have hBridge1 : q11EdgeS005G012082F01LogDown = N3.frac (232316507593) (274877906944) := by simp only [q11EdgeS005G012082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((232316507593 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-42561399351 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G012082F01LogDown - (1 : Rat)) = N3.frac (-42561399351) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((232316507593 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (507194414537 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G012082F01LogDown + (1 : Rat)) = N3.frac (507194414537) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (507194414537 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (507194414537 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-42561399351 : Int) * 274877906944 * (507194414537 : Int) = (-42561399351 : Int) * 274877906944 * (507194414537 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G012082F01LogDown - (1 : Rat)) / (q11EdgeS005G012082F01LogDown + (1 : Rat))) = N3.frac (-42561399351) (507194414537) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G012082F01LogDown = ((q11EdgeS005G012082F01LogDown - (1 : Rat)) / (q11EdgeS005G012082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G012082F01LogDown = N3.frac (-42561399351) (507194414537) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G012082F01LogY = N3.frac (-42561399351) (507194414537) := by simp only [q11EdgeS005G012082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (507194414537 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (507194414537 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-42561399351 : Int) * 507194414537 = (-42561399351 : Int) * 507194414537 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G012082F01LogDown = q11EdgeS005G012082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G012082F01LogH0 : Rat := ((434738276353295684259732867545853217545311828596389328217899815086022084303280926360219642726233828956122626412621524428 : Rat) / 433715908298968225437968130799351278566500306361097751658884149213730250437413974582795320213215098327274423617015646865)
def q11EdgeS005G012082F01LogH1 : Rat := ((1693155043444533610968658647432888254960277567633604094473608212000584912523054895901184171985889 : Rat) / 5057986690217125525713380434730102067952828000103534223667939566478167939713011351348151461618755)
def q11EdgeS005G012082F01LogH2 : Rat := ((1317432676125128924002580071864146902877421466603276225927740261131587168 : Rat) / 6554016086180288090866881478038720791500074952914129636833948472586132465)
def q11EdgeS005G012082F01LogH3 : Rat := ((731941346421352258367699016339595719023976010135 : Rat) / 5095520746346531266568536602674014158727165708397)
def q11EdgeS005G012082F01LogH4 : Rat := ((2846011169945269895158868 : Rat) / 25467371239615489495512531)
def q11EdgeS005G012082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G012082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G012082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G012082F01LogP1 : Rat := ((1811472714715303221201 : Rat) / 257246174137530196924369)
def q11EdgeS005G012082F01LogP2 : Rat := ((3281433396158030331395494317288526735882401 : Rat) / 66175594108396509955435540294467716347106048161)
def q11EdgeS005G012082F01LogP3 : Rat := ((5944227062295844255735691732000883253964627642602605586425983601 : Rat) / 17023418405663085950303588254646028029870324553023713342425840188535409)
def q11EdgeS005G012082F01LogP4 : Rat := ((10767805133421224830069218258998553354422629900282800671980808828949186784760101524801 : Rat) / 4379209255599242879405524185913508283941842424332064262915964992621790423993949221946451481921)
def q11EdgeS005G012082F01LogP5 : Rat := ((19505585196563923945330541310017820031467355607300405287996244266817425093683048875135126656627947090506001 : Rat) / 1126534826750566819319397742335977346925974821717137017295802984970727923214062271643624208346013242408504996407832849)
def q11EdgeS005G012082F01LogP6 : Rat := ((35333835368130282706250218848950408662506481103580086028925837717995228799790269487703689058730449135918401275195452400320927201 : Rat) / 289796774214268723166429722240856053360254518166719966855556474664894662282896677334780752919603182264039758277431863131625628682720446797281)
theorem q11EdgeS005G012082F01LogH6_exact : hsum (q11EdgeS005G012082F01LogY ^ 2) 6 0 = q11EdgeS005G012082F01LogH6 := by
  have hBridge1 : q11EdgeS005G012082F01LogY = N3.frac (-42561399351) (507194414537) := by simp only [q11EdgeS005G012082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (507194414537 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (507194414537 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (257246174137530196924369 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-42561399351 : Int) * (-42561399351 : Int) * (257246174137530196924369 : Int) = (1811472714715303221201 : Int) * 507194414537 * 507194414537 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082F01LogY * q11EdgeS005G012082F01LogY) = N3.frac (1811472714715303221201) (257246174137530196924369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082F01LogY ^ 2) = (q11EdgeS005G012082F01LogY * q11EdgeS005G012082F01LogY) := pow_two q11EdgeS005G012082F01LogY
  have hBridge8 : (q11EdgeS005G012082F01LogY ^ 2) = N3.frac (1811472714715303221201) (257246174137530196924369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082F01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G012082F01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G012082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G012082F01LogH5_exact : hsum (q11EdgeS005G012082F01LogY ^ 2) 5 1 = q11EdgeS005G012082F01LogH5 := by
  have hBridge1 : q11EdgeS005G012082F01LogY = N3.frac (-42561399351) (507194414537) := by simp only [q11EdgeS005G012082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (507194414537 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (507194414537 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (257246174137530196924369 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-42561399351 : Int) * (-42561399351 : Int) * (257246174137530196924369 : Int) = (1811472714715303221201 : Int) * 507194414537 * 507194414537 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082F01LogY * q11EdgeS005G012082F01LogY) = N3.frac (1811472714715303221201) (257246174137530196924369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082F01LogY ^ 2) = (q11EdgeS005G012082F01LogY * q11EdgeS005G012082F01LogY) := pow_two q11EdgeS005G012082F01LogY
  have hBridge8 : (q11EdgeS005G012082F01LogY ^ 2) = N3.frac (1811472714715303221201) (257246174137530196924369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082F01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G012082F01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G012082F01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G012082F01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (257246174137530196924369 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1811472714715303221201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 257246174137530196924369 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G012082F01LogY ^ 2) * q11EdgeS005G012082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G012082F01LogY ^ 2) * q11EdgeS005G012082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G012082F01LogY ^ 2) * q11EdgeS005G012082F01LogH6)) = q11EdgeS005G012082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G012082F01LogY ^ 2) 5 0 q11EdgeS005G012082F01LogH6 q11EdgeS005G012082F01LogH5 q11EdgeS005G012082F01LogH6_exact hBridge32
theorem q11EdgeS005G012082F01LogH4_exact : hsum (q11EdgeS005G012082F01LogY ^ 2) 4 2 = q11EdgeS005G012082F01LogH4 := by
  have hBridge1 : q11EdgeS005G012082F01LogY = N3.frac (-42561399351) (507194414537) := by simp only [q11EdgeS005G012082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (507194414537 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (507194414537 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (257246174137530196924369 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-42561399351 : Int) * (-42561399351 : Int) * (257246174137530196924369 : Int) = (1811472714715303221201 : Int) * 507194414537 * 507194414537 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082F01LogY * q11EdgeS005G012082F01LogY) = N3.frac (1811472714715303221201) (257246174137530196924369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082F01LogY ^ 2) = (q11EdgeS005G012082F01LogY * q11EdgeS005G012082F01LogY) := pow_two q11EdgeS005G012082F01LogY
  have hBridge8 : (q11EdgeS005G012082F01LogY ^ 2) = N3.frac (1811472714715303221201) (257246174137530196924369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082F01LogH4 = N3.frac (2846011169945269895158868) (25467371239615489495512531) := by simp only [q11EdgeS005G012082F01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G012082F01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G012082F01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (257246174137530196924369 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2829707915512832166168059 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1811472714715303221201 : Int) * (1 : Int) * (2829707915512832166168059 : Int) = (1811472714715303221201 : Int) * 257246174137530196924369 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G012082F01LogY ^ 2) * q11EdgeS005G012082F01LogH5) = N3.frac (1811472714715303221201) (2829707915512832166168059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2829707915512832166168059 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (25467371239615489495512531 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2829707915512832166168059 + (1811472714715303221201 : Int) * 9) * (25467371239615489495512531 : Int) = (2846011169945269895158868 : Int) * 9 * 2829707915512832166168059 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G012082F01LogY ^ 2) * q11EdgeS005G012082F01LogH5)) = N3.frac (2846011169945269895158868) (25467371239615489495512531) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (25467371239615489495512531 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (25467371239615489495512531 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2846011169945269895158868 : Int) * 25467371239615489495512531 = (2846011169945269895158868 : Int) * 25467371239615489495512531 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G012082F01LogY ^ 2) * q11EdgeS005G012082F01LogH5)) = q11EdgeS005G012082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G012082F01LogY ^ 2) 4 1 q11EdgeS005G012082F01LogH5 q11EdgeS005G012082F01LogH4 q11EdgeS005G012082F01LogH5_exact hBridge32
theorem q11EdgeS005G012082F01LogH3_exact : hsum (q11EdgeS005G012082F01LogY ^ 2) 3 3 = q11EdgeS005G012082F01LogH3 := by
  have hBridge1 : q11EdgeS005G012082F01LogY = N3.frac (-42561399351) (507194414537) := by simp only [q11EdgeS005G012082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (507194414537 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (507194414537 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (257246174137530196924369 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-42561399351 : Int) * (-42561399351 : Int) * (257246174137530196924369 : Int) = (1811472714715303221201 : Int) * 507194414537 * 507194414537 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082F01LogY * q11EdgeS005G012082F01LogY) = N3.frac (1811472714715303221201) (257246174137530196924369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082F01LogY ^ 2) = (q11EdgeS005G012082F01LogY * q11EdgeS005G012082F01LogY) := pow_two q11EdgeS005G012082F01LogY
  have hBridge8 : (q11EdgeS005G012082F01LogY ^ 2) = N3.frac (1811472714715303221201) (257246174137530196924369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082F01LogH3 = N3.frac (731941346421352258367699016339595719023976010135) (5095520746346531266568536602674014158727165708397) := by simp only [q11EdgeS005G012082F01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G012082F01LogH4 = N3.frac (2846011169945269895158868) (25467371239615489495512531) := by simp only [q11EdgeS005G012082F01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (257246174137530196924369 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (25467371239615489495512531 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (727931535192361609509790943239144879818166529771 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1811472714715303221201 : Int) * (2846011169945269895158868 : Int) * (727931535192361609509790943239144879818166529771 : Int) = (572830175570092693986867585778691315115640052 : Int) * 257246174137530196924369 * 25467371239615489495512531 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G012082F01LogY ^ 2) * q11EdgeS005G012082F01LogH4) = N3.frac (572830175570092693986867585778691315115640052) (727931535192361609509790943239144879818166529771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (727931535192361609509790943239144879818166529771 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (5095520746346531266568536602674014158727165708397 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 727931535192361609509790943239144879818166529771 + (572830175570092693986867585778691315115640052 : Int) * 7) * (5095520746346531266568536602674014158727165708397 : Int) = (731941346421352258367699016339595719023976010135 : Int) * 7 * 727931535192361609509790943239144879818166529771 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G012082F01LogY ^ 2) * q11EdgeS005G012082F01LogH4)) = N3.frac (731941346421352258367699016339595719023976010135) (5095520746346531266568536602674014158727165708397) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5095520746346531266568536602674014158727165708397 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5095520746346531266568536602674014158727165708397 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (731941346421352258367699016339595719023976010135 : Int) * 5095520746346531266568536602674014158727165708397 = (731941346421352258367699016339595719023976010135 : Int) * 5095520746346531266568536602674014158727165708397 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G012082F01LogY ^ 2) * q11EdgeS005G012082F01LogH4)) = q11EdgeS005G012082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G012082F01LogY ^ 2) 3 2 q11EdgeS005G012082F01LogH4 q11EdgeS005G012082F01LogH3 q11EdgeS005G012082F01LogH4_exact hBridge32
theorem q11EdgeS005G012082F01LogH2_exact : hsum (q11EdgeS005G012082F01LogY ^ 2) 2 4 = q11EdgeS005G012082F01LogH2 := by
  have hBridge1 : q11EdgeS005G012082F01LogY = N3.frac (-42561399351) (507194414537) := by simp only [q11EdgeS005G012082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (507194414537 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (507194414537 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (257246174137530196924369 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-42561399351 : Int) * (-42561399351 : Int) * (257246174137530196924369 : Int) = (1811472714715303221201 : Int) * 507194414537 * 507194414537 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082F01LogY * q11EdgeS005G012082F01LogY) = N3.frac (1811472714715303221201) (257246174137530196924369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082F01LogY ^ 2) = (q11EdgeS005G012082F01LogY * q11EdgeS005G012082F01LogY) := pow_two q11EdgeS005G012082F01LogY
  have hBridge8 : (q11EdgeS005G012082F01LogY ^ 2) = N3.frac (1811472714715303221201) (257246174137530196924369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082F01LogH2 = N3.frac (1317432676125128924002580071864146902877421466603276225927740261131587168) (6554016086180288090866881478038720791500074952914129636833948472586132465) := by simp only [q11EdgeS005G012082F01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G012082F01LogH3 = N3.frac (731941346421352258367699016339595719023976010135) (5095520746346531266568536602674014158727165708397) := by simp only [q11EdgeS005G012082F01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (257246174137530196924369 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (5095520746346531266568536602674014158727165708397 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1310803217236057618173376295607744158300014990582825927366789694517226493 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1811472714715303221201 : Int) * (731941346421352258367699016339595719023976010135 : Int) * (1310803217236057618173376295607744158300014990582825927366789694517226493 : Int) = (1325891777814261165840755251280548915481295204090059712190113322872135 : Int) * 257246174137530196924369 * 5095520746346531266568536602674014158727165708397 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G012082F01LogY ^ 2) * q11EdgeS005G012082F01LogH3) = N3.frac (1325891777814261165840755251280548915481295204090059712190113322872135) (1310803217236057618173376295607744158300014990582825927366789694517226493) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1310803217236057618173376295607744158300014990582825927366789694517226493 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (6554016086180288090866881478038720791500074952914129636833948472586132465 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1310803217236057618173376295607744158300014990582825927366789694517226493 + (1325891777814261165840755251280548915481295204090059712190113322872135 : Int) * 5) * (6554016086180288090866881478038720791500074952914129636833948472586132465 : Int) = (1317432676125128924002580071864146902877421466603276225927740261131587168 : Int) * 5 * 1310803217236057618173376295607744158300014990582825927366789694517226493 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G012082F01LogY ^ 2) * q11EdgeS005G012082F01LogH3)) = N3.frac (1317432676125128924002580071864146902877421466603276225927740261131587168) (6554016086180288090866881478038720791500074952914129636833948472586132465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6554016086180288090866881478038720791500074952914129636833948472586132465 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (6554016086180288090866881478038720791500074952914129636833948472586132465 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1317432676125128924002580071864146902877421466603276225927740261131587168 : Int) * 6554016086180288090866881478038720791500074952914129636833948472586132465 = (1317432676125128924002580071864146902877421466603276225927740261131587168 : Int) * 6554016086180288090866881478038720791500074952914129636833948472586132465 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G012082F01LogY ^ 2) * q11EdgeS005G012082F01LogH3)) = q11EdgeS005G012082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G012082F01LogY ^ 2) 2 3 q11EdgeS005G012082F01LogH3 q11EdgeS005G012082F01LogH2 q11EdgeS005G012082F01LogH3_exact hBridge32
theorem q11EdgeS005G012082F01LogH1_exact : hsum (q11EdgeS005G012082F01LogY ^ 2) 1 5 = q11EdgeS005G012082F01LogH1 := by
  have hBridge1 : q11EdgeS005G012082F01LogY = N3.frac (-42561399351) (507194414537) := by simp only [q11EdgeS005G012082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (507194414537 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (507194414537 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (257246174137530196924369 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-42561399351 : Int) * (-42561399351 : Int) * (257246174137530196924369 : Int) = (1811472714715303221201 : Int) * 507194414537 * 507194414537 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082F01LogY * q11EdgeS005G012082F01LogY) = N3.frac (1811472714715303221201) (257246174137530196924369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082F01LogY ^ 2) = (q11EdgeS005G012082F01LogY * q11EdgeS005G012082F01LogY) := pow_two q11EdgeS005G012082F01LogY
  have hBridge8 : (q11EdgeS005G012082F01LogY ^ 2) = N3.frac (1811472714715303221201) (257246174137530196924369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082F01LogH1 = N3.frac (1693155043444533610968658647432888254960277567633604094473608212000584912523054895901184171985889) (5057986690217125525713380434730102067952828000103534223667939566478167939713011351348151461618755) := by simp only [q11EdgeS005G012082F01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G012082F01LogH2 = N3.frac (1317432676125128924002580071864146902877421466603276225927740261131587168) (6554016086180288090866881478038720791500074952914129636833948472586132465) := by simp only [q11EdgeS005G012082F01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (257246174137530196924369 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (6554016086180288090866881478038720791500074952914129636833948472586132465 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1685995563405708508571126811576700689317609333367844741222646522159389313237670450449383820539585 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1811472714715303221201 : Int) * (1317432676125128924002580071864146902877421466603276225927740261131587168 : Int) * (1685995563405708508571126811576700689317609333367844741222646522159389313237670450449383820539585 : Int) = (2386493346275034132510611952062521880889411421919784416987229947065199761794815150600117148768 : Int) * 257246174137530196924369 * 6554016086180288090866881478038720791500074952914129636833948472586132465 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G012082F01LogY ^ 2) * q11EdgeS005G012082F01LogH2) = N3.frac (2386493346275034132510611952062521880889411421919784416987229947065199761794815150600117148768) (1685995563405708508571126811576700689317609333367844741222646522159389313237670450449383820539585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1685995563405708508571126811576700689317609333367844741222646522159389313237670450449383820539585 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (5057986690217125525713380434730102067952828000103534223667939566478167939713011351348151461618755 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1685995563405708508571126811576700689317609333367844741222646522159389313237670450449383820539585 + (2386493346275034132510611952062521880889411421919784416987229947065199761794815150600117148768 : Int) * 3) * (5057986690217125525713380434730102067952828000103534223667939566478167939713011351348151461618755 : Int) = (1693155043444533610968658647432888254960277567633604094473608212000584912523054895901184171985889 : Int) * 3 * 1685995563405708508571126811576700689317609333367844741222646522159389313237670450449383820539585 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G012082F01LogY ^ 2) * q11EdgeS005G012082F01LogH2)) = N3.frac (1693155043444533610968658647432888254960277567633604094473608212000584912523054895901184171985889) (5057986690217125525713380434730102067952828000103534223667939566478167939713011351348151461618755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5057986690217125525713380434730102067952828000103534223667939566478167939713011351348151461618755 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5057986690217125525713380434730102067952828000103534223667939566478167939713011351348151461618755 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1693155043444533610968658647432888254960277567633604094473608212000584912523054895901184171985889 : Int) * 5057986690217125525713380434730102067952828000103534223667939566478167939713011351348151461618755 = (1693155043444533610968658647432888254960277567633604094473608212000584912523054895901184171985889 : Int) * 5057986690217125525713380434730102067952828000103534223667939566478167939713011351348151461618755 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G012082F01LogY ^ 2) * q11EdgeS005G012082F01LogH2)) = q11EdgeS005G012082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G012082F01LogY ^ 2) 1 4 q11EdgeS005G012082F01LogH2 q11EdgeS005G012082F01LogH1 q11EdgeS005G012082F01LogH2_exact hBridge32
theorem q11EdgeS005G012082F01LogH0_exact : hsum (q11EdgeS005G012082F01LogY ^ 2) 0 6 = q11EdgeS005G012082F01LogH0 := by
  have hBridge1 : q11EdgeS005G012082F01LogY = N3.frac (-42561399351) (507194414537) := by simp only [q11EdgeS005G012082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (507194414537 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (507194414537 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (257246174137530196924369 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-42561399351 : Int) * (-42561399351 : Int) * (257246174137530196924369 : Int) = (1811472714715303221201 : Int) * 507194414537 * 507194414537 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082F01LogY * q11EdgeS005G012082F01LogY) = N3.frac (1811472714715303221201) (257246174137530196924369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082F01LogY ^ 2) = (q11EdgeS005G012082F01LogY * q11EdgeS005G012082F01LogY) := pow_two q11EdgeS005G012082F01LogY
  have hBridge8 : (q11EdgeS005G012082F01LogY ^ 2) = N3.frac (1811472714715303221201) (257246174137530196924369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082F01LogH0 = N3.frac (434738276353295684259732867545853217545311828596389328217899815086022084303280926360219642726233828956122626412621524428) (433715908298968225437968130799351278566500306361097751658884149213730250437413974582795320213215098327274423617015646865) := by simp only [q11EdgeS005G012082F01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G012082F01LogH1 = N3.frac (1693155043444533610968658647432888254960277567633604094473608212000584912523054895901184171985889) (5057986690217125525713380434730102067952828000103534223667939566478167939713011351348151461618755) := by simp only [q11EdgeS005G012082F01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (257246174137530196924369 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (5057986690217125525713380434730102067952828000103534223667939566478167939713011351348151461618755 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (433715908298968225437968130799351278566500306361097751658884149213730250437413974582795320213215098327274423617015646865 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1811472714715303221201 : Int) * (1693155043444533610968658647432888254960277567633604094473608212000584912523054895901184171985889 : Int) * (433715908298968225437968130799351278566500306361097751658884149213730250437413974582795320213215098327274423617015646865 : Int) = (1022368054327458821764736746501938978811522235291576559015665872291833865866951777424322513018730628848202795605877563 : Int) * 257246174137530196924369 * 5057986690217125525713380434730102067952828000103534223667939566478167939713011351348151461618755 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G012082F01LogY ^ 2) * q11EdgeS005G012082F01LogH1) = N3.frac (1022368054327458821764736746501938978811522235291576559015665872291833865866951777424322513018730628848202795605877563) (433715908298968225437968130799351278566500306361097751658884149213730250437413974582795320213215098327274423617015646865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (433715908298968225437968130799351278566500306361097751658884149213730250437413974582795320213215098327274423617015646865 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (433715908298968225437968130799351278566500306361097751658884149213730250437413974582795320213215098327274423617015646865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 433715908298968225437968130799351278566500306361097751658884149213730250437413974582795320213215098327274423617015646865 + (1022368054327458821764736746501938978811522235291576559015665872291833865866951777424322513018730628848202795605877563 : Int) * 1) * (433715908298968225437968130799351278566500306361097751658884149213730250437413974582795320213215098327274423617015646865 : Int) = (434738276353295684259732867545853217545311828596389328217899815086022084303280926360219642726233828956122626412621524428 : Int) * 1 * 433715908298968225437968130799351278566500306361097751658884149213730250437413974582795320213215098327274423617015646865 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G012082F01LogY ^ 2) * q11EdgeS005G012082F01LogH1)) = N3.frac (434738276353295684259732867545853217545311828596389328217899815086022084303280926360219642726233828956122626412621524428) (433715908298968225437968130799351278566500306361097751658884149213730250437413974582795320213215098327274423617015646865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (433715908298968225437968130799351278566500306361097751658884149213730250437413974582795320213215098327274423617015646865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (433715908298968225437968130799351278566500306361097751658884149213730250437413974582795320213215098327274423617015646865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (434738276353295684259732867545853217545311828596389328217899815086022084303280926360219642726233828956122626412621524428 : Int) * 433715908298968225437968130799351278566500306361097751658884149213730250437413974582795320213215098327274423617015646865 = (434738276353295684259732867545853217545311828596389328217899815086022084303280926360219642726233828956122626412621524428 : Int) * 433715908298968225437968130799351278566500306361097751658884149213730250437413974582795320213215098327274423617015646865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G012082F01LogY ^ 2) * q11EdgeS005G012082F01LogH1)) = q11EdgeS005G012082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G012082F01LogY ^ 2) 0 5 q11EdgeS005G012082F01LogH1 q11EdgeS005G012082F01LogH0 q11EdgeS005G012082F01LogH1_exact hBridge32
theorem q11EdgeS005G012082F01LogP0_exact : (q11EdgeS005G012082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G012082F01LogP0 := by
  have hBridge1 : q11EdgeS005G012082F01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G012082F01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G012082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G012082F01LogP1_exact : (q11EdgeS005G012082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G012082F01LogP1 := by
  have hBridge1 : q11EdgeS005G012082F01LogP1 = N3.frac (1811472714715303221201) (257246174137530196924369) := by simp only [q11EdgeS005G012082F01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082F01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G012082F01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082F01LogY = N3.frac (-42561399351) (507194414537) := by simp only [q11EdgeS005G012082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (507194414537 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (507194414537 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (257246174137530196924369 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-42561399351 : Int) * (-42561399351 : Int) * (257246174137530196924369 : Int) = (1811472714715303221201 : Int) * 507194414537 * 507194414537 := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082F01LogY * q11EdgeS005G012082F01LogY) = N3.frac (1811472714715303221201) (257246174137530196924369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082F01LogY ^ 2) = (q11EdgeS005G012082F01LogY * q11EdgeS005G012082F01LogY) := pow_two q11EdgeS005G012082F01LogY
  have hBridge10 : (q11EdgeS005G012082F01LogY ^ 2) = N3.frac (1811472714715303221201) (257246174137530196924369) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (257246174137530196924369 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (257246174137530196924369 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (1811472714715303221201 : Int) * (257246174137530196924369 : Int) = (1811472714715303221201 : Int) * 1 * 257246174137530196924369 := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082F01LogP0 * (q11EdgeS005G012082F01LogY ^ 2)) = N3.frac (1811472714715303221201) (257246174137530196924369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (257246174137530196924369 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (257246174137530196924369 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1811472714715303221201 : Int) * 257246174137530196924369 = (1811472714715303221201 : Int) * 257246174137530196924369 := by decide +kernel
  have hBridge19 : (q11EdgeS005G012082F01LogP0 * (q11EdgeS005G012082F01LogY ^ 2)) = q11EdgeS005G012082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082F01LogY ^ 2) 0 q11EdgeS005G012082F01LogP0 q11EdgeS005G012082F01LogP1 q11EdgeS005G012082F01LogP0_exact hBridge19
theorem q11EdgeS005G012082F01LogP2_exact : (q11EdgeS005G012082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G012082F01LogP2 := by
  have hBridge1 : q11EdgeS005G012082F01LogP2 = N3.frac (3281433396158030331395494317288526735882401) (66175594108396509955435540294467716347106048161) := by simp only [q11EdgeS005G012082F01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082F01LogP1 = N3.frac (1811472714715303221201) (257246174137530196924369) := by simp only [q11EdgeS005G012082F01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082F01LogY = N3.frac (-42561399351) (507194414537) := by simp only [q11EdgeS005G012082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (507194414537 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (507194414537 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (257246174137530196924369 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-42561399351 : Int) * (-42561399351 : Int) * (257246174137530196924369 : Int) = (1811472714715303221201 : Int) * 507194414537 * 507194414537 := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082F01LogY * q11EdgeS005G012082F01LogY) = N3.frac (1811472714715303221201) (257246174137530196924369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082F01LogY ^ 2) = (q11EdgeS005G012082F01LogY * q11EdgeS005G012082F01LogY) := pow_two q11EdgeS005G012082F01LogY
  have hBridge10 : (q11EdgeS005G012082F01LogY ^ 2) = N3.frac (1811472714715303221201) (257246174137530196924369) := hBridge9.trans hBridge8
  have hInt11 : (257246174137530196924369 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (257246174137530196924369 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (66175594108396509955435540294467716347106048161 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1811472714715303221201 : Int) * (1811472714715303221201 : Int) * (66175594108396509955435540294467716347106048161 : Int) = (3281433396158030331395494317288526735882401 : Int) * 257246174137530196924369 * 257246174137530196924369 := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082F01LogP1 * (q11EdgeS005G012082F01LogY ^ 2)) = N3.frac (3281433396158030331395494317288526735882401) (66175594108396509955435540294467716347106048161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (66175594108396509955435540294467716347106048161 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (66175594108396509955435540294467716347106048161 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3281433396158030331395494317288526735882401 : Int) * 66175594108396509955435540294467716347106048161 = (3281433396158030331395494317288526735882401 : Int) * 66175594108396509955435540294467716347106048161 := by decide +kernel
  have hBridge19 : (q11EdgeS005G012082F01LogP1 * (q11EdgeS005G012082F01LogY ^ 2)) = q11EdgeS005G012082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082F01LogY ^ 2) 1 q11EdgeS005G012082F01LogP1 q11EdgeS005G012082F01LogP2 q11EdgeS005G012082F01LogP1_exact hBridge19
theorem q11EdgeS005G012082F01LogP3_exact : (q11EdgeS005G012082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G012082F01LogP3 := by
  have hBridge1 : q11EdgeS005G012082F01LogP3 = N3.frac (5944227062295844255735691732000883253964627642602605586425983601) (17023418405663085950303588254646028029870324553023713342425840188535409) := by simp only [q11EdgeS005G012082F01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082F01LogP2 = N3.frac (3281433396158030331395494317288526735882401) (66175594108396509955435540294467716347106048161) := by simp only [q11EdgeS005G012082F01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082F01LogY = N3.frac (-42561399351) (507194414537) := by simp only [q11EdgeS005G012082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (507194414537 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (507194414537 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (257246174137530196924369 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-42561399351 : Int) * (-42561399351 : Int) * (257246174137530196924369 : Int) = (1811472714715303221201 : Int) * 507194414537 * 507194414537 := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082F01LogY * q11EdgeS005G012082F01LogY) = N3.frac (1811472714715303221201) (257246174137530196924369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082F01LogY ^ 2) = (q11EdgeS005G012082F01LogY * q11EdgeS005G012082F01LogY) := pow_two q11EdgeS005G012082F01LogY
  have hBridge10 : (q11EdgeS005G012082F01LogY ^ 2) = N3.frac (1811472714715303221201) (257246174137530196924369) := hBridge9.trans hBridge8
  have hInt11 : (66175594108396509955435540294467716347106048161 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (257246174137530196924369 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (17023418405663085950303588254646028029870324553023713342425840188535409 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3281433396158030331395494317288526735882401 : Int) * (1811472714715303221201 : Int) * (17023418405663085950303588254646028029870324553023713342425840188535409 : Int) = (5944227062295844255735691732000883253964627642602605586425983601 : Int) * 66175594108396509955435540294467716347106048161 * 257246174137530196924369 := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082F01LogP2 * (q11EdgeS005G012082F01LogY ^ 2)) = N3.frac (5944227062295844255735691732000883253964627642602605586425983601) (17023418405663085950303588254646028029870324553023713342425840188535409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17023418405663085950303588254646028029870324553023713342425840188535409 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (17023418405663085950303588254646028029870324553023713342425840188535409 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5944227062295844255735691732000883253964627642602605586425983601 : Int) * 17023418405663085950303588254646028029870324553023713342425840188535409 = (5944227062295844255735691732000883253964627642602605586425983601 : Int) * 17023418405663085950303588254646028029870324553023713342425840188535409 := by decide +kernel
  have hBridge19 : (q11EdgeS005G012082F01LogP2 * (q11EdgeS005G012082F01LogY ^ 2)) = q11EdgeS005G012082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082F01LogY ^ 2) 2 q11EdgeS005G012082F01LogP2 q11EdgeS005G012082F01LogP3 q11EdgeS005G012082F01LogP2_exact hBridge19
theorem q11EdgeS005G012082F01LogP4_exact : (q11EdgeS005G012082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G012082F01LogP4 := by
  have hBridge1 : q11EdgeS005G012082F01LogP4 = N3.frac (10767805133421224830069218258998553354422629900282800671980808828949186784760101524801) (4379209255599242879405524185913508283941842424332064262915964992621790423993949221946451481921) := by simp only [q11EdgeS005G012082F01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082F01LogP3 = N3.frac (5944227062295844255735691732000883253964627642602605586425983601) (17023418405663085950303588254646028029870324553023713342425840188535409) := by simp only [q11EdgeS005G012082F01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082F01LogY = N3.frac (-42561399351) (507194414537) := by simp only [q11EdgeS005G012082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (507194414537 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (507194414537 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (257246174137530196924369 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-42561399351 : Int) * (-42561399351 : Int) * (257246174137530196924369 : Int) = (1811472714715303221201 : Int) * 507194414537 * 507194414537 := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082F01LogY * q11EdgeS005G012082F01LogY) = N3.frac (1811472714715303221201) (257246174137530196924369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082F01LogY ^ 2) = (q11EdgeS005G012082F01LogY * q11EdgeS005G012082F01LogY) := pow_two q11EdgeS005G012082F01LogY
  have hBridge10 : (q11EdgeS005G012082F01LogY ^ 2) = N3.frac (1811472714715303221201) (257246174137530196924369) := hBridge9.trans hBridge8
  have hInt11 : (17023418405663085950303588254646028029870324553023713342425840188535409 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (257246174137530196924369 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4379209255599242879405524185913508283941842424332064262915964992621790423993949221946451481921 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5944227062295844255735691732000883253964627642602605586425983601 : Int) * (1811472714715303221201 : Int) * (4379209255599242879405524185913508283941842424332064262915964992621790423993949221946451481921 : Int) = (10767805133421224830069218258998553354422629900282800671980808828949186784760101524801 : Int) * 17023418405663085950303588254646028029870324553023713342425840188535409 * 257246174137530196924369 := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082F01LogP3 * (q11EdgeS005G012082F01LogY ^ 2)) = N3.frac (10767805133421224830069218258998553354422629900282800671980808828949186784760101524801) (4379209255599242879405524185913508283941842424332064262915964992621790423993949221946451481921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4379209255599242879405524185913508283941842424332064262915964992621790423993949221946451481921 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4379209255599242879405524185913508283941842424332064262915964992621790423993949221946451481921 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (10767805133421224830069218258998553354422629900282800671980808828949186784760101524801 : Int) * 4379209255599242879405524185913508283941842424332064262915964992621790423993949221946451481921 = (10767805133421224830069218258998553354422629900282800671980808828949186784760101524801 : Int) * 4379209255599242879405524185913508283941842424332064262915964992621790423993949221946451481921 := by decide +kernel
  have hBridge19 : (q11EdgeS005G012082F01LogP3 * (q11EdgeS005G012082F01LogY ^ 2)) = q11EdgeS005G012082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082F01LogY ^ 2) 3 q11EdgeS005G012082F01LogP3 q11EdgeS005G012082F01LogP4 q11EdgeS005G012082F01LogP3_exact hBridge19
theorem q11EdgeS005G012082F01LogP5_exact : (q11EdgeS005G012082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G012082F01LogP5 := by
  have hBridge1 : q11EdgeS005G012082F01LogP5 = N3.frac (19505585196563923945330541310017820031467355607300405287996244266817425093683048875135126656627947090506001) (1126534826750566819319397742335977346925974821717137017295802984970727923214062271643624208346013242408504996407832849) := by simp only [q11EdgeS005G012082F01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082F01LogP4 = N3.frac (10767805133421224830069218258998553354422629900282800671980808828949186784760101524801) (4379209255599242879405524185913508283941842424332064262915964992621790423993949221946451481921) := by simp only [q11EdgeS005G012082F01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082F01LogY = N3.frac (-42561399351) (507194414537) := by simp only [q11EdgeS005G012082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (507194414537 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (507194414537 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (257246174137530196924369 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-42561399351 : Int) * (-42561399351 : Int) * (257246174137530196924369 : Int) = (1811472714715303221201 : Int) * 507194414537 * 507194414537 := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082F01LogY * q11EdgeS005G012082F01LogY) = N3.frac (1811472714715303221201) (257246174137530196924369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082F01LogY ^ 2) = (q11EdgeS005G012082F01LogY * q11EdgeS005G012082F01LogY) := pow_two q11EdgeS005G012082F01LogY
  have hBridge10 : (q11EdgeS005G012082F01LogY ^ 2) = N3.frac (1811472714715303221201) (257246174137530196924369) := hBridge9.trans hBridge8
  have hInt11 : (4379209255599242879405524185913508283941842424332064262915964992621790423993949221946451481921 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (257246174137530196924369 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1126534826750566819319397742335977346925974821717137017295802984970727923214062271643624208346013242408504996407832849 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (10767805133421224830069218258998553354422629900282800671980808828949186784760101524801 : Int) * (1811472714715303221201 : Int) * (1126534826750566819319397742335977346925974821717137017295802984970727923214062271643624208346013242408504996407832849 : Int) = (19505585196563923945330541310017820031467355607300405287996244266817425093683048875135126656627947090506001 : Int) * 4379209255599242879405524185913508283941842424332064262915964992621790423993949221946451481921 * 257246174137530196924369 := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082F01LogP4 * (q11EdgeS005G012082F01LogY ^ 2)) = N3.frac (19505585196563923945330541310017820031467355607300405287996244266817425093683048875135126656627947090506001) (1126534826750566819319397742335977346925974821717137017295802984970727923214062271643624208346013242408504996407832849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1126534826750566819319397742335977346925974821717137017295802984970727923214062271643624208346013242408504996407832849 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1126534826750566819319397742335977346925974821717137017295802984970727923214062271643624208346013242408504996407832849 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (19505585196563923945330541310017820031467355607300405287996244266817425093683048875135126656627947090506001 : Int) * 1126534826750566819319397742335977346925974821717137017295802984970727923214062271643624208346013242408504996407832849 = (19505585196563923945330541310017820031467355607300405287996244266817425093683048875135126656627947090506001 : Int) * 1126534826750566819319397742335977346925974821717137017295802984970727923214062271643624208346013242408504996407832849 := by decide +kernel
  have hBridge19 : (q11EdgeS005G012082F01LogP4 * (q11EdgeS005G012082F01LogY ^ 2)) = q11EdgeS005G012082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082F01LogY ^ 2) 4 q11EdgeS005G012082F01LogP4 q11EdgeS005G012082F01LogP5 q11EdgeS005G012082F01LogP4_exact hBridge19
theorem q11EdgeS005G012082F01LogP6_exact : (q11EdgeS005G012082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G012082F01LogP6 := by
  have hBridge1 : q11EdgeS005G012082F01LogP6 = N3.frac (35333835368130282706250218848950408662506481103580086028925837717995228799790269487703689058730449135918401275195452400320927201) (289796774214268723166429722240856053360254518166719966855556474664894662282896677334780752919603182264039758277431863131625628682720446797281) := by simp only [q11EdgeS005G012082F01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082F01LogP5 = N3.frac (19505585196563923945330541310017820031467355607300405287996244266817425093683048875135126656627947090506001) (1126534826750566819319397742335977346925974821717137017295802984970727923214062271643624208346013242408504996407832849) := by simp only [q11EdgeS005G012082F01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082F01LogY = N3.frac (-42561399351) (507194414537) := by simp only [q11EdgeS005G012082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (507194414537 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (507194414537 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (257246174137530196924369 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-42561399351 : Int) * (-42561399351 : Int) * (257246174137530196924369 : Int) = (1811472714715303221201 : Int) * 507194414537 * 507194414537 := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082F01LogY * q11EdgeS005G012082F01LogY) = N3.frac (1811472714715303221201) (257246174137530196924369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082F01LogY ^ 2) = (q11EdgeS005G012082F01LogY * q11EdgeS005G012082F01LogY) := pow_two q11EdgeS005G012082F01LogY
  have hBridge10 : (q11EdgeS005G012082F01LogY ^ 2) = N3.frac (1811472714715303221201) (257246174137530196924369) := hBridge9.trans hBridge8
  have hInt11 : (1126534826750566819319397742335977346925974821717137017295802984970727923214062271643624208346013242408504996407832849 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (257246174137530196924369 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (289796774214268723166429722240856053360254518166719966855556474664894662282896677334780752919603182264039758277431863131625628682720446797281 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (19505585196563923945330541310017820031467355607300405287996244266817425093683048875135126656627947090506001 : Int) * (1811472714715303221201 : Int) * (289796774214268723166429722240856053360254518166719966855556474664894662282896677334780752919603182264039758277431863131625628682720446797281 : Int) = (35333835368130282706250218848950408662506481103580086028925837717995228799790269487703689058730449135918401275195452400320927201 : Int) * 1126534826750566819319397742335977346925974821717137017295802984970727923214062271643624208346013242408504996407832849 * 257246174137530196924369 := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082F01LogP5 * (q11EdgeS005G012082F01LogY ^ 2)) = N3.frac (35333835368130282706250218848950408662506481103580086028925837717995228799790269487703689058730449135918401275195452400320927201) (289796774214268723166429722240856053360254518166719966855556474664894662282896677334780752919603182264039758277431863131625628682720446797281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (289796774214268723166429722240856053360254518166719966855556474664894662282896677334780752919603182264039758277431863131625628682720446797281 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (289796774214268723166429722240856053360254518166719966855556474664894662282896677334780752919603182264039758277431863131625628682720446797281 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (35333835368130282706250218848950408662506481103580086028925837717995228799790269487703689058730449135918401275195452400320927201 : Int) * 289796774214268723166429722240856053360254518166719966855556474664894662282896677334780752919603182264039758277431863131625628682720446797281 = (35333835368130282706250218848950408662506481103580086028925837717995228799790269487703689058730449135918401275195452400320927201 : Int) * 289796774214268723166429722240856053360254518166719966855556474664894662282896677334780752919603182264039758277431863131625628682720446797281 := by decide +kernel
  have hBridge19 : (q11EdgeS005G012082F01LogP5 * (q11EdgeS005G012082F01LogY ^ 2)) = q11EdgeS005G012082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082F01LogY ^ 2) 5 q11EdgeS005G012082F01LogP5 q11EdgeS005G012082F01LogP6 q11EdgeS005G012082F01LogP5_exact hBridge19
def q11EdgeS005G012082F01LogPositive : QI := ⟨((2101403353315 : Rat) / 1099511627776), ((2101403353317 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G012082F01LogPositive_exact : logPos q11EdgeS005G012082F01LogArgument q11EdgeS005G012082F01LogK = q11EdgeS005G012082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G012082F01LogArgument q11EdgeS005G012082F01LogK q11EdgeS005G012082F01LogDown q11EdgeS005G012082F01LogUp q11EdgeS005G012082F01LogY q11EdgeS005G012082F01LogH0 q11EdgeS005G012082F01LogP6 q11EdgeS005G012082F01LogPositive
    q11EdgeS005G012082F01LogDown_exact q11EdgeS005G012082F01LogUp_exact q11EdgeS005G012082F01LogY_exact q11EdgeS005G012082F01LogH0_exact q11EdgeS005G012082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G012082F01LogDown = N3.frac (232316507593) (274877906944) := by simp only [q11EdgeS005G012082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G012082F01LogUp = N3.frac (929266030373) (1099511627776) := by simp only [q11EdgeS005G012082F01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G012082F01LogY = N3.frac (-42561399351) (507194414537) := by simp only [q11EdgeS005G012082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G012082F01LogH0 = N3.frac (434738276353295684259732867545853217545311828596389328217899815086022084303280926360219642726233828956122626412621524428) (433715908298968225437968130799351278566500306361097751658884149213730250437413974582795320213215098327274423617015646865) := by simp only [q11EdgeS005G012082F01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G012082F01LogP6 = N3.frac (35333835368130282706250218848950408662506481103580086028925837717995228799790269487703689058730449135918401275195452400320927201) (289796774214268723166429722240856053360254518166719966855556474664894662282896677334780752919603182264039758277431863131625628682720446797281) := by simp only [q11EdgeS005G012082F01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 274877906944 < (232316507593 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G012082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (507194414537 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-42561399351 : Int) * 1 < (0 : Int) * 507194414537 := by decide +kernel
  have hBridge16 : q11EdgeS005G012082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G012082F01LogY) = N3.frac (42561399351) (507194414537) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-42561399351) (507194414537))
  have hInt18 : (507194414537 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (433715908298968225437968130799351278566500306361097751658884149213730250437413974582795320213215098327274423617015646865 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (219978286185078368662176076511641209551938519505848111065254766595167263252450568998823071268445073806550839305366376922862014476505 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-42561399351 : Int) * (434738276353295684259732867545853217545311828596389328217899815086022084303280926360219642726233828956122626412621524428 : Int) * (219978286185078368662176076511641209551938519505848111065254766595167263252450568998823071268445073806550839305366376922862014476505 : Int) = (-18503069393038017582763295384199446095974296674714987994956647176385240348037328106358531094145780358407362559274565207998509846228 : Int) * 507194414537 * 433715908298968225437968130799351278566500306361097751658884149213730250437413974582795320213215098327274423617015646865 := by decide +kernel
  have hBridge22 : (q11EdgeS005G012082F01LogY * q11EdgeS005G012082F01LogH0) = N3.frac (-18503069393038017582763295384199446095974296674714987994956647176385240348037328106358531094145780358407362559274565207998509846228) (219978286185078368662176076511641209551938519505848111065254766595167263252450568998823071268445073806550839305366376922862014476505) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (219978286185078368662176076511641209551938519505848111065254766595167263252450568998823071268445073806550839305366376922862014476505 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (219978286185078368662176076511641209551938519505848111065254766595167263252450568998823071268445073806550839305366376922862014476505 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-18503069393038017582763295384199446095974296674714987994956647176385240348037328106358531094145780358407362559274565207998509846228 : Int) * (219978286185078368662176076511641209551938519505848111065254766595167263252450568998823071268445073806550839305366376922862014476505 : Int) = (-37006138786076035165526590768398892191948593349429975989913294352770480696074656212717062188291560716814725118549130415997019692456 : Int) * 1 * 219978286185078368662176076511641209551938519505848111065254766595167263252450568998823071268445073806550839305366376922862014476505 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G012082F01LogY * q11EdgeS005G012082F01LogH0)) = N3.frac (-37006138786076035165526590768398892191948593349429975989913294352770480696074656212717062188291560716814725118549130415997019692456) (219978286185078368662176076511641209551938519505848111065254766595167263252450568998823071268445073806550839305366376922862014476505) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (507194414537 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (289796774214268723166429722240856053360254518166719966855556474664894662282896677334780752919603182264039758277431863131625628682720446797281 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (146983305232317203237987851784506513685746721886878564146932011013000921503350116129276721524314189458771747348013053440953976108796951541785993518473897 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (42561399351 : Int) * (35333835368130282706250218848950408662506481103580086028925837717995228799790269487703689058730449135918401275195452400320927201 : Int) * (146983305232317203237987851784506513685746721886878564146932011013000921503350116129276721524314189458771747348013053440953976108796951541785993518473897 : Int) = (1503857477705481060457244588161325890279588122875207237288048316677813452060490084710066893984555938737415954823061300189170503164359646551 : Int) * 507194414537 * 289796774214268723166429722240856053360254518166719966855556474664894662282896677334780752919603182264039758277431863131625628682720446797281 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G012082F01LogY) * q11EdgeS005G012082F01LogP6) = N3.frac (1503857477705481060457244588161325890279588122875207237288048316677813452060490084710066893984555938737415954823061300189170503164359646551) (146983305232317203237987851784506513685746721886878564146932011013000921503350116129276721524314189458771747348013053440953976108796951541785993518473897) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (507194414537 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (507194414537 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (257246174137530196924369 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-42561399351 : Int) * (-42561399351 : Int) * (257246174137530196924369 : Int) = (1811472714715303221201 : Int) * 507194414537 * 507194414537 := by decide +kernel
  have hBridge37 : (q11EdgeS005G012082F01LogY * q11EdgeS005G012082F01LogY) = N3.frac (1811472714715303221201) (257246174137530196924369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G012082F01LogY ^ 2) = (q11EdgeS005G012082F01LogY * q11EdgeS005G012082F01LogY) := pow_two q11EdgeS005G012082F01LogY
  have hBridge39 : (q11EdgeS005G012082F01LogY ^ 2) = N3.frac (1811472714715303221201) (257246174137530196924369) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (257246174137530196924369 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (257246174137530196924369 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 257246174137530196924369 - (1811472714715303221201 : Int) * 1) * (257246174137530196924369 : Int) = (255434701422814893703168 : Int) * 1 * 257246174137530196924369 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G012082F01LogY ^ 2)) = N3.frac (255434701422814893703168) (257246174137530196924369) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (146983305232317203237987851784506513685746721886878564146932011013000921503350116129276721524314189458771747348013053440953976108796951541785993518473897 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (257246174137530196924369 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (145948280132955894678284925443651721179356307376597841836439557486382734158666709236032555966448347711071805233374518605475268283577045799345323595792384 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (255434701422814893703168 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1503857477705481060457244588161325890279588122875207237288048316677813452060490084710066893984555938737415954823061300189170503164359646551 : Int) * 257246174137530196924369 * (145948280132955894678284925443651721179356307376597841836439557486382734158666709236032555966448347711071805233374518605475268283577045799345323595792384 : Int) = (1503857477705481060457244588161325890279588122875207237288048316677813452060490084710066893984555938737415954823061300189170503164359646551 : Int) * 146983305232317203237987851784506513685746721886878564146932011013000921503350116129276721524314189458771747348013053440953976108796951541785993518473897 * (255434701422814893703168 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G012082F01LogY) * q11EdgeS005G012082F01LogP6) / ((1 : Rat) - (q11EdgeS005G012082F01LogY ^ 2))) = N3.frac (1503857477705481060457244588161325890279588122875207237288048316677813452060490084710066893984555938737415954823061300189170503164359646551) (145948280132955894678284925443651721179356307376597841836439557486382734158666709236032555966448347711071805233374518605475268283577045799345323595792384) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (145948280132955894678284925443651721179356307376597841836439557486382734158666709236032555966448347711071805233374518605475268283577045799345323595792384 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (72974140066477947339142462721825860589678153688298920918219778743191367079333354618016277983224173855535902616687259302737634141788522899672661797896192 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (1503857477705481060457244588161325890279588122875207237288048316677813452060490084710066893984555938737415954823061300189170503164359646551 : Int) * (72974140066477947339142462721825860589678153688298920918219778743191367079333354618016277983224173855535902616687259302737634141788522899672661797896192 : Int) = (1503857477705481060457244588161325890279588122875207237288048316677813452060490084710066893984555938737415954823061300189170503164359646551 : Int) * 1 * 145948280132955894678284925443651721179356307376597841836439557486382734158666709236032555966448347711071805233374518605475268283577045799345323595792384 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G012082F01LogY) * q11EdgeS005G012082F01LogP6) / ((1 : Rat) - (q11EdgeS005G012082F01LogY ^ 2)))) = N3.frac (1503857477705481060457244588161325890279588122875207237288048316677813452060490084710066893984555938737415954823061300189170503164359646551) (72974140066477947339142462721825860589678153688298920918219778743191367079333354618016277983224173855535902616687259302737634141788522899672661797896192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS005G012082F01LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS005G012082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G012082F01LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G012082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((929266030373 : Int) * 274877906944 - (232316507593 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge71 : (q11EdgeS005G012082F01LogUp - q11EdgeS005G012082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (929266030372 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (232316507593 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 274877906944 * (929266030372 : Int) = (1 : Int) * 1099511627776 * (232316507593 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G012082F01LogUp - q11EdgeS005G012082F01LogDown) / q11EdgeS005G012082F01LogDown) = N3.frac (1) (929266030372) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (219978286185078368662176076511641209551938519505848111065254766595167263252450568998823071268445073806550839305366376922862014476505 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (72974140066477947339142462721825860589678153688298920918219778743191367079333354618016277983224173855535902616687259302737634141788522899672661797896192 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (28095043925594009725569848147902956327026089169995084553514614816128676325543341527936267023541306934381322507424594831553989144588581316373974792190033920 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-37006138786076035165526590768398892191948593349429975989913294352770480696074656212717062188291560716814725118549130415997019692456 : Int) * 72974140066477947339142462721825860589678153688298920918219778743191367079333354618016277983224173855535902616687259302737634141788522899672661797896192 - (1503857477705481060457244588161325890279588122875207237288048316677813452060490084710066893984555938737415954823061300189170503164359646551 : Int) * 219978286185078368662176076511641209551938519505848111065254766595167263252450568998823071268445073806550839305366376922862014476505) * (28095043925594009725569848147902956327026089169995084553514614816128676325543341527936267023541306934381322507424594831553989144588581316373974792190033920 : Int) = (-4726326005816869806614512368597879806891437465704270951821575332998682021675725006124773205859530506115978186613117979925178811738768141441952723620372439 : Int) * 219978286185078368662176076511641209551938519505848111065254766595167263252450568998823071268445073806550839305366376922862014476505 * 72974140066477947339142462721825860589678153688298920918219778743191367079333354618016277983224173855535902616687259302737634141788522899672661797896192 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G012082F01LogY * q11EdgeS005G012082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G012082F01LogY) * q11EdgeS005G012082F01LogP6) / ((1 : Rat) - (q11EdgeS005G012082F01LogY ^ 2))))) = N3.frac (-4726326005816869806614512368597879806891437465704270951821575332998682021675725006124773205859530506115978186613117979925178811738768141441952723620372439) (28095043925594009725569848147902956327026089169995084553514614816128676325543341527936267023541306934381322507424594831553989144588581316373974792190033920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G012082F01LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (28095043925594009725569848147902956327026089169995084553514614816128676325543341527936267023541306934381322507424594831553989144588581316373974792190033920 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (2679352181014443371350273909368796951964005391120441871024571878064029343180021431726099684099322026670582056753596766620062746485574847829244116992000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-4726326005816869806614512368597879806891437465704270951821575332998682021675725006124773205859530506115978186613117979925178811738768141441952723620372439 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 28095043925594009725569848147902956327026089169995084553514614816128676325543341527936267023541306934381322507424594831553989144588581316373974792190033920) * (2679352181014443371350273909368796951964005391120441871024571878064029343180021431726099684099322026670582056753596766620062746485574847829244116992000000000000000000000 : Int) = (5120818657720856417074419245296605978183947830086194370626645918924255788709630500703048505109553985880366348154134270776184279106032027913657148671982108951001859206617 : Int) * 28095043925594009725569848147902956327026089169995084553514614816128676325543341527936267023541306934381322507424594831553989144588581316373974792190033920 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G012082F01LogY * q11EdgeS005G012082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G012082F01LogY) * q11EdgeS005G012082F01LogP6) / ((1 : Rat) - (q11EdgeS005G012082F01LogY ^ 2))))) + ((q11EdgeS005G012082F01LogK : Rat) * L2.lo)) = N3.frac (5120818657720856417074419245296605978183947830086194370626645918924255788709630500703048505109553985880366348154134270776184279106032027913657148671982108951001859206617) (2679352181014443371350273909368796951964005391120441871024571878064029343180021431726099684099322026670582056753596766620062746485574847829244116992000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (219978286185078368662176076511641209551938519505848111065254766595167263252450568998823071268445073806550839305366376922862014476505 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (72974140066477947339142462721825860589678153688298920918219778743191367079333354618016277983224173855535902616687259302737634141788522899672661797896192 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (28095043925594009725569848147902956327026089169995084553514614816128676325543341527936267023541306934381322507424594831553989144588581316373974792190033920 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-37006138786076035165526590768398892191948593349429975989913294352770480696074656212717062188291560716814725118549130415997019692456 : Int) * 72974140066477947339142462721825860589678153688298920918219778743191367079333354618016277983224173855535902616687259302737634141788522899672661797896192 + (1503857477705481060457244588161325890279588122875207237288048316677813452060490084710066893984555938737415954823061300189170503164359646551 : Int) * 219978286185078368662176076511641209551938519505848111065254766595167263252450568998823071268445073806550839305366376922862014476505) * (28095043925594009725569848147902956327026089169995084553514614816128676325543341527936267023541306934381322507424594831553989144588581316373974792190033920 : Int) = (-4726326005815711836356679148181327728558553244768755668966961423425970224471883089766686628494303754607610078540290169639965054537622480154516166692528169 : Int) * 219978286185078368662176076511641209551938519505848111065254766595167263252450568998823071268445073806550839305366376922862014476505 * 72974140066477947339142462721825860589678153688298920918219778743191367079333354618016277983224173855535902616687259302737634141788522899672661797896192 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G012082F01LogY * q11EdgeS005G012082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G012082F01LogY) * q11EdgeS005G012082F01LogP6) / ((1 : Rat) - (q11EdgeS005G012082F01LogY ^ 2))))) = N3.frac (-4726326005815711836356679148181327728558553244768755668966961423425970224471883089766686628494303754607610078540290169639965054537622480154516166692528169) (28095043925594009725569848147902956327026089169995084553514614816128676325543341527936267023541306934381322507424594831553989144588581316373974792190033920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (28095043925594009725569848147902956327026089169995084553514614816128676325543341527936267023541306934381322507424594831553989144588581316373974792190033920 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (929266030372 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (28095043925594009725569848147902956327026089169995084553514614816128676325543341527936267023541306934381322507424594831553989144588581316373974792190033920 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-4726326005815711836356679148181327728558553244768755668966961423425970224471883089766686628494303754607610078540290169639965054537622480154516166692528169 : Int) * 929266030372 + (1 : Int) * 28095043925594009725569848147902956327026089169995084553514614816128676325543341527936267023541306934381322507424594831553989144588581316373974792190033920) * (28095043925594009725569848147902956327026089169995084553514614816128676325543341527936267023541306934381322507424594831553989144588581316373974792190033920 : Int) = (-4726326005785478250916837861890093247892598276502788988817192600457373586249983676412475499351694584892786116019604022907872256259808033213803605560352809 : Int) * 28095043925594009725569848147902956327026089169995084553514614816128676325543341527936267023541306934381322507424594831553989144588581316373974792190033920 * 929266030372 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G012082F01LogY * q11EdgeS005G012082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G012082F01LogY) * q11EdgeS005G012082F01LogP6) / ((1 : Rat) - (q11EdgeS005G012082F01LogY ^ 2))))) + ((q11EdgeS005G012082F01LogUp - q11EdgeS005G012082F01LogDown) / q11EdgeS005G012082F01LogDown)) = N3.frac (-4726326005785478250916837861890093247892598276502788988817192600457373586249983676412475499351694584892786116019604022907872256259808033213803605560352809) (28095043925594009725569848147902956327026089169995084553514614816128676325543341527936267023541306934381322507424594831553989144588581316373974792190033920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G012082F01LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (28095043925594009725569848147902956327026089169995084553514614816128676325543341527936267023541306934381322507424594831553989144588581316373974792190033920 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (2679352181014443371350273909368796951964005391120441871024571878064029343180021431726099684099322026670582056753596766620062746485574847829244116992000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-4726326005785478250916837861890093247892598276502788988817192600457373586249983676412475499351694584892786116019604022907872256259808033213803605560352809 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 28095043925594009725569848147902956327026089169995084553514614816128676325543341527936267023541306934381322507424594831553989144588581316373974792190033920) * (2679352181014443371350273909368796951964005391120441871024571878064029343180021431726099684099322026670582056753596766620062746485574847829244116992000000000000000000000 : Int) = (5120818657723850149124548147587385910985723641629200393269302340590524489222162274667041933862879061583701239632113728423550852725992230390426699519396638174360197026343 : Int) * 28095043925594009725569848147902956327026089169995084553514614816128676325543341527936267023541306934381322507424594831553989144588581316373974792190033920 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G012082F01LogY * q11EdgeS005G012082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G012082F01LogY) * q11EdgeS005G012082F01LogP6) / ((1 : Rat) - (q11EdgeS005G012082F01LogY ^ 2))))) + ((q11EdgeS005G012082F01LogUp - q11EdgeS005G012082F01LogDown) / q11EdgeS005G012082F01LogDown)) + ((q11EdgeS005G012082F01LogK : Rat) * L2.hi)) = N3.frac (5120818657723850149124548147587385910985723641629200393269302340590524489222162274667041933862879061583701239632113728423550852725992230390426699519396638174360197026343) (2679352181014443371350273909368796951964005391120441871024571878064029343180021431726099684099322026670582056753596766620062746485574847829244116992000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2679352181014443371350273909368796951964005391120441871024571878064029343180021431726099684099322026670582056753596766620062746485574847829244116992000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (2101403353315 : Int) * 2679352181014443371350273909368796951964005391120441871024571878064029343180021431726099684099322026670582056753596766620062746485574847829244116992000000000000000000000 ≤ (5120818657720856417074419245296605978183947830086194370626645918924255788709630500703048505109553985880366348154134270776184279106032027913657148671982108951001859206617 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (5120818657720856417074419245296605978183947830086194370626645918924255788709630500703048505109553985880366348154134270776184279106032027913657148671982108951001859206617 : Int) * 1099511627776 < ((2101403353315 : Int)+1) * 2679352181014443371350273909368796951964005391120441871024571878064029343180021431726099684099322026670582056753596766620062746485574847829244116992000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G012082F01LogY * q11EdgeS005G012082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G012082F01LogY) * q11EdgeS005G012082F01LogP6) / ((1 : Rat) - (q11EdgeS005G012082F01LogY ^ 2))))) + ((q11EdgeS005G012082F01LogK : Rat) * L2.lo))) = N3.frac (2101403353315) 1099511627776 := root129_rdn_cert (2101403353315 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2679352181014443371350273909368796951964005391120441871024571878064029343180021431726099684099322026670582056753596766620062746485574847829244116992000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((2101403353317 : Int)-1) * 2679352181014443371350273909368796951964005391120441871024571878064029343180021431726099684099322026670582056753596766620062746485574847829244116992000000000000000000000 < (5120818657723850149124548147587385910985723641629200393269302340590524489222162274667041933862879061583701239632113728423550852725992230390426699519396638174360197026343 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (5120818657723850149124548147587385910985723641629200393269302340590524489222162274667041933862879061583701239632113728423550852725992230390426699519396638174360197026343 : Int) * 1099511627776 ≤ (2101403353317 : Int) * 2679352181014443371350273909368796951964005391120441871024571878064029343180021431726099684099322026670582056753596766620062746485574847829244116992000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G012082F01LogY * q11EdgeS005G012082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G012082F01LogY) * q11EdgeS005G012082F01LogP6) / ((1 : Rat) - (q11EdgeS005G012082F01LogY ^ 2))))) + ((q11EdgeS005G012082F01LogUp - q11EdgeS005G012082F01LogDown) / q11EdgeS005G012082F01LogDown)) + ((q11EdgeS005G012082F01LogK : Rat) * L2.hi))) = N3.frac (2101403353317) 1099511627776 := root129_rup_cert (2101403353317 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G012082F01LogPositive.lo = N3.frac (2101403353315) (1099511627776) := by simp only [q11EdgeS005G012082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G012082F01LogPositive.hi = N3.frac (2101403353317) (1099511627776) := by simp only [q11EdgeS005G012082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (2101403353315 : Int) * 1099511627776 = (2101403353315 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G012082F01LogY * q11EdgeS005G012082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G012082F01LogY) * q11EdgeS005G012082F01LogP6) / ((1 : Rat) - (q11EdgeS005G012082F01LogY ^ 2))))) + ((q11EdgeS005G012082F01LogK : Rat) * L2.lo))) = q11EdgeS005G012082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (2101403353317 : Int) * 1099511627776 = (2101403353317 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G012082F01LogY * q11EdgeS005G012082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G012082F01LogY) * q11EdgeS005G012082F01LogP6) / ((1 : Rat) - (q11EdgeS005G012082F01LogY ^ 2))))) + ((q11EdgeS005G012082F01LogUp - q11EdgeS005G012082F01LogDown) / q11EdgeS005G012082F01LogDown)) + ((q11EdgeS005G012082F01LogK : Rat) * L2.hi))) = q11EdgeS005G012082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G012082F01LogValue : QI := ⟨((2101403353315 : Rat) / 1099511627776), ((2101403353317 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G012082F01LogValue_exact : logI q11EdgeS005G012082F01LogArgument = q11EdgeS005G012082F01LogValue := by
  refine q11LogI082_exact q11EdgeS005G012082F01LogArgument q11EdgeS005G012082F01LogK q11EdgeS005G012082F01LogPositive q11EdgeS005G012082F01LogValue q11EdgeS005G012082F01LogK_exact q11EdgeS005G012082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G012082F01LogArgument = N3.frac (4331125722082790779740464819785672589197721) (640575860026164198494969842909218025000000) := by simp only [q11EdgeS005G012082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (640575860026164198494969842909218025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 640575860026164198494969842909218025000000 < (4331125722082790779740464819785672589197721 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G012082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G012082F01LogPositive.lo = N3.frac (2101403353315) (1099511627776) := by simp only [q11EdgeS005G012082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G012082F01LogPositive.hi = N3.frac (2101403353317) (1099511627776) := by simp only [q11EdgeS005G012082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G012082F01LogValue.lo = N3.frac (2101403353315) (1099511627776) := by simp only [q11EdgeS005G012082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G012082F01LogValue.hi = N3.frac (2101403353317) (1099511627776) := by simp only [q11EdgeS005G012082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (2101403353315 : Int) * 1099511627776 = (2101403353315 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G012082F01LogPositive.lo = q11EdgeS005G012082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2101403353317 : Int) * 1099511627776 = (2101403353317 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G012082F01LogPositive.hi = q11EdgeS005G012082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G012082F01AtanMagnitude : Rat := ((1879263200683041477061 : Rat) / 894145147412500000000)
def q11EdgeS005G012082F01AtanReduced : Rat := ((894145147412500000000 : Rat) / 1879263200683041477061)
def q11EdgeS005G012082F01AtanRatio : Rat := ((-90972905858041477061 : Rat) / 4652671548778582954122)
def q11EdgeS005G012082F01AtanDown : Rat := ((-21498566309 : Rat) / 1099511627776)
def q11EdgeS005G012082F01AtanUp : Rat := ((-5374641577 : Rat) / 274877906944)
def q11EdgeS005G012082F01AtanIndex : Nat := 2
theorem q11EdgeS005G012082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G012082F01AtanArgument = q11EdgeS005G012082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS005G012082F01AtanArgument = N3.frac (1879263200683041477061) (894145147412500000000) := by simp only [q11EdgeS005G012082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (894145147412500000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 894145147412500000000 ≤ (1879263200683041477061 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G012082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G012082F01AtanMagnitude = N3.frac (1879263200683041477061) (894145147412500000000) := by simp only [q11EdgeS005G012082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1879263200683041477061 : Int) * 894145147412500000000 = (1879263200683041477061 : Int) * 894145147412500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G012082F01AtanArgument = q11EdgeS005G012082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G012082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS005G012082F01AtanMagnitude = q11EdgeS005G012082F01AtanReduced := by
  have hBridge1 : q11EdgeS005G012082F01AtanMagnitude = N3.frac (1879263200683041477061) (894145147412500000000) := by simp only [q11EdgeS005G012082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (894145147412500000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 894145147412500000000 < (1879263200683041477061 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G012082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1879263200683041477061 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1879263200683041477061 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 894145147412500000000 * (1879263200683041477061 : Int) = (894145147412500000000 : Int) * 1 * (1879263200683041477061 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G012082F01AtanMagnitude) = N3.frac (894145147412500000000) (1879263200683041477061) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G012082F01AtanReduced = N3.frac (894145147412500000000) (1879263200683041477061) := by simp only [q11EdgeS005G012082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (1879263200683041477061 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1879263200683041477061 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (894145147412500000000 : Int) * 1879263200683041477061 = (894145147412500000000 : Int) * 1879263200683041477061 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G012082F01AtanMagnitude) = q11EdgeS005G012082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G012082F01AtanIndex_exact : atIdx q11EdgeS005G012082F01AtanReduced = q11EdgeS005G012082F01AtanIndex := by
  have hBridge1 : q11EdgeS005G012082F01AtanReduced = N3.frac (894145147412500000000) (1879263200683041477061) := by simp only [q11EdgeS005G012082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (1879263200683041477061 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 1879263200683041477061 ≤ (894145147412500000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G012082F01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (1879263200683041477061 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 1879263200683041477061 ≤ (894145147412500000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G012082F01AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (1879263200683041477061 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (894145147412500000000 : Int) * 8 < (5 : Int) * 1879263200683041477061 := by decide +kernel
  have hBridge37 : q11EdgeS005G012082F01AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G012082F01AtanIndex]
theorem q11EdgeS005G012082F01AtanRatio_exact : (q11EdgeS005G012082F01AtanReduced - (q11EdgeS005G012082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS005G012082F01AtanReduced * ((q11EdgeS005G012082F01AtanIndex : Rat) / 4)) = q11EdgeS005G012082F01AtanRatio := by
  have hBridge1 : q11EdgeS005G012082F01AtanReduced = N3.frac (894145147412500000000) (1879263200683041477061) := by simp only [q11EdgeS005G012082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G012082F01AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G012082F01AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G012082F01AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G012082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1879263200683041477061 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3758526401366082954122 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((894145147412500000000 : Int) * 2 - (1 : Int) * 1879263200683041477061) * (3758526401366082954122 : Int) = (-90972905858041477061 : Int) * 1879263200683041477061 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G012082F01AtanReduced - ((q11EdgeS005G012082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-90972905858041477061) (3758526401366082954122) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1879263200683041477061 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1879263200683041477061 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (894145147412500000000 : Int) * (1 : Int) * (1879263200683041477061 : Int) = (447072573706250000000 : Int) * 1879263200683041477061 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G012082F01AtanReduced * ((q11EdgeS005G012082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (447072573706250000000) (1879263200683041477061) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1879263200683041477061 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1879263200683041477061 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1879263200683041477061 + (447072573706250000000 : Int) * 1) * (1879263200683041477061 : Int) = (2326335774389291477061 : Int) * 1 * 1879263200683041477061 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G012082F01AtanReduced * ((q11EdgeS005G012082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2326335774389291477061) (1879263200683041477061) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3758526401366082954122 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1879263200683041477061 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4652671548778582954122 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2326335774389291477061 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-90972905858041477061 : Int) * 1879263200683041477061 * (4652671548778582954122 : Int) = (-90972905858041477061 : Int) * 3758526401366082954122 * (2326335774389291477061 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G012082F01AtanReduced - ((q11EdgeS005G012082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G012082F01AtanReduced * ((q11EdgeS005G012082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-90972905858041477061) (4652671548778582954122) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G012082F01AtanRatio = N3.frac (-90972905858041477061) (4652671548778582954122) := by simp only [q11EdgeS005G012082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (4652671548778582954122 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (4652671548778582954122 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-90972905858041477061 : Int) * 4652671548778582954122 = (-90972905858041477061 : Int) * 4652671548778582954122 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G012082F01AtanReduced - ((q11EdgeS005G012082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G012082F01AtanReduced * ((q11EdgeS005G012082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G012082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G012082F01AtanDown_exact : rdn q11EdgeS005G012082F01AtanRatio = q11EdgeS005G012082F01AtanDown := by
  have hBridge1 : q11EdgeS005G012082F01AtanRatio = N3.frac (-90972905858041477061) (4652671548778582954122) := by simp only [q11EdgeS005G012082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (4652671548778582954122 : Nat) := by decide +kernel
  have hInt3 : (-21498566309 : Int) * 4652671548778582954122 ≤ (-90972905858041477061 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-90972905858041477061 : Int) * 1099511627776 < ((-21498566309 : Int)+1) * 4652671548778582954122 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G012082F01AtanRatio) = N3.frac (-21498566309) 1099511627776 := root129_rdn_cert (-21498566309 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G012082F01AtanDown = N3.frac (-21498566309) (1099511627776) := by simp only [q11EdgeS005G012082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-21498566309 : Int) * 1099511627776 = (-21498566309 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G012082F01AtanRatio) = q11EdgeS005G012082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G012082F01AtanUp_exact : rup q11EdgeS005G012082F01AtanRatio = q11EdgeS005G012082F01AtanUp := by
  have hBridge1 : q11EdgeS005G012082F01AtanRatio = N3.frac (-90972905858041477061) (4652671548778582954122) := by simp only [q11EdgeS005G012082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (4652671548778582954122 : Nat) := by decide +kernel
  have hInt3 : ((-21498566308 : Int)-1) * 4652671548778582954122 < (-90972905858041477061 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-90972905858041477061 : Int) * 1099511627776 ≤ (-21498566308 : Int) * 4652671548778582954122 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G012082F01AtanRatio) = N3.frac (-21498566308) 1099511627776 := root129_rup_cert (-21498566308 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G012082F01AtanUp = N3.frac (-5374641577) (274877906944) := by simp only [q11EdgeS005G012082F01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-21498566308 : Int) * 274877906944 = (-5374641577 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G012082F01AtanRatio) = q11EdgeS005G012082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G012082F01AtanH0 : Rat := ((813305076394260424446589290522410478730551675146500682467383152315363902520809114904091946165746098727431493368119185874103 : Rat) / (315 * 2 ^ 400))
def q11EdgeS005G012082F01AtanH1 : Rat := ((224227206000126597549971404415883228369582339127639369546958083698754260502877681011289519916107377 : Rat) / (315 * 2 ^ 320))
def q11EdgeS005G012082F01AtanH2 : Rat := ((111280977110322635588462591196983400026260459409470808554031487473334669863 : Rat) / (315 * 2 ^ 240))
def q11EdgeS005G012082F01AtanH3 : Rat := ((13149604699389929169870256097740707266425489033805 : Rat) / (63 * 2 ^ 160))
def q11EdgeS005G012082F01AtanH4 : Rat := ((1208547665507348972074237 : Rat) / (9 * 2 ^ 80))
def q11EdgeS005G012082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G012082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G012082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G012082F01AtanP1 : Rat := ((462188353342469883481 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G012082F01AtanP2 : Rat := ((213618073965423791913656214677489716677361 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G012082F01AtanP3 : Rat := ((98731785850269158231961809709458432178837538240504524140573641 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G012082F01AtanP4 : Rat := ((45632681524697270045939543920701914231939246985852736576834937746078879497769924321 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G012082F01AtanP5 : Rat := ((21090893932501179190817687638712087466500327031197380142906064980611377456829271121093939094559058041401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G012082F01AtanP6 : Rat := ((9747965537183409168335708489379234098077311444069144235387220236553252682471442383432101856947761860355485251064716543996881 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G012082F01AtanH6_exact : hsum (-q11EdgeS005G012082F01AtanDown ^ 2) 6 0 = q11EdgeS005G012082F01AtanH6 := by
  have hBridge1 : q11EdgeS005G012082F01AtanDown = N3.frac (-21498566309) (1099511627776) := by simp only [q11EdgeS005G012082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21498566309 : Int) * (-21498566309 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (462188353342469883481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G012082F01AtanDown * q11EdgeS005G012082F01AtanDown) = N3.frac (462188353342469883481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082F01AtanDown ^ 2) = (q11EdgeS005G012082F01AtanDown * q11EdgeS005G012082F01AtanDown) := pow_two q11EdgeS005G012082F01AtanDown
  have hBridge8 : (q11EdgeS005G012082F01AtanDown ^ 2) = N3.frac (462188353342469883481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082F01AtanDown ^ 2)) = N3.frac (-462188353342469883481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (462188353342469883481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082F01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G012082F01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G012082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G012082F01AtanH5_exact : hsum (-q11EdgeS005G012082F01AtanDown ^ 2) 5 1 = q11EdgeS005G012082F01AtanH5 := by
  have hBridge1 : q11EdgeS005G012082F01AtanDown = N3.frac (-21498566309) (1099511627776) := by simp only [q11EdgeS005G012082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21498566309 : Int) * (-21498566309 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (462188353342469883481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G012082F01AtanDown * q11EdgeS005G012082F01AtanDown) = N3.frac (462188353342469883481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082F01AtanDown ^ 2) = (q11EdgeS005G012082F01AtanDown * q11EdgeS005G012082F01AtanDown) := pow_two q11EdgeS005G012082F01AtanDown
  have hBridge8 : (q11EdgeS005G012082F01AtanDown ^ 2) = N3.frac (462188353342469883481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082F01AtanDown ^ 2)) = N3.frac (-462188353342469883481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (462188353342469883481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082F01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G012082F01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G012082F01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G012082F01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-462188353342469883481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G012082F01AtanDown ^ 2)) * q11EdgeS005G012082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G012082F01AtanDown ^ 2)) * q11EdgeS005G012082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G012082F01AtanDown ^ 2)) * q11EdgeS005G012082F01AtanH6)) = q11EdgeS005G012082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G012082F01AtanDown ^ 2) 5 0 q11EdgeS005G012082F01AtanH6 q11EdgeS005G012082F01AtanH5 q11EdgeS005G012082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_dd19eb6248fe871a : q11EdgeS005G012082F01AtanH4 = N3.frac (1208547665507348972074237) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G012082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082F01AtanH4_exact : hsum (-q11EdgeS005G012082F01AtanDown ^ 2) 4 2 = q11EdgeS005G012082F01AtanH4 := by
  have hBridge1 : q11EdgeS005G012082F01AtanDown = N3.frac (-21498566309) (1099511627776) := by simp only [q11EdgeS005G012082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21498566309 : Int) * (-21498566309 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (462188353342469883481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G012082F01AtanDown * q11EdgeS005G012082F01AtanDown) = N3.frac (462188353342469883481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082F01AtanDown ^ 2) = (q11EdgeS005G012082F01AtanDown * q11EdgeS005G012082F01AtanDown) := pow_two q11EdgeS005G012082F01AtanDown
  have hBridge8 : (q11EdgeS005G012082F01AtanDown ^ 2) = N3.frac (462188353342469883481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082F01AtanDown ^ 2)) = N3.frac (-462188353342469883481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (462188353342469883481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082F01AtanH4 = N3.frac (1208547665507348972074237) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_dd19eb6248fe871a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G012082F01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G012082F01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-462188353342469883481 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-42017123031133625771 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G012082F01AtanDown ^ 2)) * q11EdgeS005G012082F01AtanH5) = N3.frac (-42017123031133625771) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-42017123031133625771 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1208547665507348972074237 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G012082F01AtanDown ^ 2)) * q11EdgeS005G012082F01AtanH5)) = N3.frac (1208547665507348972074237) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1208547665507348972074237 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1208547665507348972074237 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G012082F01AtanDown ^ 2)) * q11EdgeS005G012082F01AtanH5)) = q11EdgeS005G012082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G012082F01AtanDown ^ 2) 4 1 q11EdgeS005G012082F01AtanH5 q11EdgeS005G012082F01AtanH4 q11EdgeS005G012082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_847ff82eab105934 : q11EdgeS005G012082F01AtanH3 = N3.frac (13149604699389929169870256097740707266425489033805) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G012082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082F01AtanH3_exact : hsum (-q11EdgeS005G012082F01AtanDown ^ 2) 3 3 = q11EdgeS005G012082F01AtanH3 := by
  have hBridge1 : q11EdgeS005G012082F01AtanDown = N3.frac (-21498566309) (1099511627776) := by simp only [q11EdgeS005G012082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21498566309 : Int) * (-21498566309 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (462188353342469883481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G012082F01AtanDown * q11EdgeS005G012082F01AtanDown) = N3.frac (462188353342469883481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082F01AtanDown ^ 2) = (q11EdgeS005G012082F01AtanDown * q11EdgeS005G012082F01AtanDown) := pow_two q11EdgeS005G012082F01AtanDown
  have hBridge8 : (q11EdgeS005G012082F01AtanDown ^ 2) = N3.frac (462188353342469883481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082F01AtanDown ^ 2)) = N3.frac (-462188353342469883481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (462188353342469883481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082F01AtanH3 = N3.frac (13149604699389929169870256097740707266425489033805) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_847ff82eab105934
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G012082F01AtanH4 = N3.frac (1208547665507348972074237) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_dd19eb6248fe871a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-462188353342469883481 : Int) * (1208547665507348972074237 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-558576655456727708986770957977130068271978997 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G012082F01AtanDown ^ 2)) * q11EdgeS005G012082F01AtanH4) = N3.frac (-558576655456727708986770957977130068271978997) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-558576655456727708986770957977130068271978997 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13149604699389929169870256097740707266425489033805 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G012082F01AtanDown ^ 2)) * q11EdgeS005G012082F01AtanH4)) = N3.frac (13149604699389929169870256097740707266425489033805) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13149604699389929169870256097740707266425489033805 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13149604699389929169870256097740707266425489033805 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G012082F01AtanDown ^ 2)) * q11EdgeS005G012082F01AtanH4)) = q11EdgeS005G012082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G012082F01AtanDown ^ 2) 3 2 q11EdgeS005G012082F01AtanH4 q11EdgeS005G012082F01AtanH3 q11EdgeS005G012082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_46dc6c53c3e1f5ad : q11EdgeS005G012082F01AtanH2 = N3.frac (111280977110322635588462591196983400026260459409470808554031487473334669863) (((315 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G012082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082F01AtanH2_exact : hsum (-q11EdgeS005G012082F01AtanDown ^ 2) 2 4 = q11EdgeS005G012082F01AtanH2 := by
  have hBridge1 : q11EdgeS005G012082F01AtanDown = N3.frac (-21498566309) (1099511627776) := by simp only [q11EdgeS005G012082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21498566309 : Int) * (-21498566309 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (462188353342469883481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G012082F01AtanDown * q11EdgeS005G012082F01AtanDown) = N3.frac (462188353342469883481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082F01AtanDown ^ 2) = (q11EdgeS005G012082F01AtanDown * q11EdgeS005G012082F01AtanDown) := pow_two q11EdgeS005G012082F01AtanDown
  have hBridge8 : (q11EdgeS005G012082F01AtanDown ^ 2) = N3.frac (462188353342469883481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082F01AtanDown ^ 2)) = N3.frac (-462188353342469883481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (462188353342469883481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082F01AtanH2 = N3.frac (111280977110322635588462591196983400026260459409470808554031487473334669863) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_46dc6c53c3e1f5ad
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G012082F01AtanH3 = N3.frac (13149604699389929169870256097740707266425489033805) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_847ff82eab105934
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-462188353342469883481 : Int) * (13149604699389929169870256097740707266425489033805 : Int) * (((63 * 2 ^ 240 : Nat) : Int) : Int) = (-6077594143115435057030269964093294174205218738637161525940641620075205 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G012082F01AtanDown ^ 2)) * q11EdgeS005G012082F01AtanH3) = N3.frac (-6077594143115435057030269964093294174205218738637161525940641620075205) (((63 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 240 : Nat) : Int) + (-6077594143115435057030269964093294174205218738637161525940641620075205 : Int) * 5) * (((315 * 2 ^ 240 : Nat) : Int) : Int) = (111280977110322635588462591196983400026260459409470808554031487473334669863 : Int) * 5 * ((63 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G012082F01AtanDown ^ 2)) * q11EdgeS005G012082F01AtanH3)) = N3.frac (111280977110322635588462591196983400026260459409470808554031487473334669863) (((315 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (111280977110322635588462591196983400026260459409470808554031487473334669863 : Int) * ((315 * 2 ^ 240 : Nat) : Int) = (111280977110322635588462591196983400026260459409470808554031487473334669863 : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G012082F01AtanDown ^ 2)) * q11EdgeS005G012082F01AtanH3)) = q11EdgeS005G012082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G012082F01AtanDown ^ 2) 2 3 q11EdgeS005G012082F01AtanH3 q11EdgeS005G012082F01AtanH2 q11EdgeS005G012082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_3fe38208d0d9f5e0 : q11EdgeS005G012082F01AtanH1 = N3.frac (224227206000126597549971404415883228369582339127639369546958083698754260502877681011289519916107377) (((315 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G012082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082F01AtanH1_exact : hsum (-q11EdgeS005G012082F01AtanDown ^ 2) 1 5 = q11EdgeS005G012082F01AtanH1 := by
  have hBridge1 : q11EdgeS005G012082F01AtanDown = N3.frac (-21498566309) (1099511627776) := by simp only [q11EdgeS005G012082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21498566309 : Int) * (-21498566309 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (462188353342469883481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G012082F01AtanDown * q11EdgeS005G012082F01AtanDown) = N3.frac (462188353342469883481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082F01AtanDown ^ 2) = (q11EdgeS005G012082F01AtanDown * q11EdgeS005G012082F01AtanDown) := pow_two q11EdgeS005G012082F01AtanDown
  have hBridge8 : (q11EdgeS005G012082F01AtanDown ^ 2) = N3.frac (462188353342469883481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082F01AtanDown ^ 2)) = N3.frac (-462188353342469883481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (462188353342469883481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082F01AtanH1 = N3.frac (224227206000126597549971404415883228369582339127639369546958083698754260502877681011289519916107377) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3fe38208d0d9f5e0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G012082F01AtanH2 = N3.frac (111280977110322635588462591196983400026260459409470808554031487473334669863) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_46dc6c53c3e1f5ad
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-462188353342469883481 : Int) * (111280977110322635588462591196983400026260459409470808554031487473334669863 : Int) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (-51432771568961101505874731919743663701635719809171297481285122578810704089576741121499212233103 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G012082F01AtanDown ^ 2)) * q11EdgeS005G012082F01AtanH2) = N3.frac (-51432771568961101505874731919743663701635719809171297481285122578810704089576741121499212233103) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 320 : Nat) : Int) + (-51432771568961101505874731919743663701635719809171297481285122578810704089576741121499212233103 : Int) * 3) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (224227206000126597549971404415883228369582339127639369546958083698754260502877681011289519916107377 : Int) * 3 * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G012082F01AtanDown ^ 2)) * q11EdgeS005G012082F01AtanH2)) = N3.frac (224227206000126597549971404415883228369582339127639369546958083698754260502877681011289519916107377) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (224227206000126597549971404415883228369582339127639369546958083698754260502877681011289519916107377 : Int) * ((315 * 2 ^ 320 : Nat) : Int) = (224227206000126597549971404415883228369582339127639369546958083698754260502877681011289519916107377 : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G012082F01AtanDown ^ 2)) * q11EdgeS005G012082F01AtanH2)) = q11EdgeS005G012082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G012082F01AtanDown ^ 2) 1 4 q11EdgeS005G012082F01AtanH2 q11EdgeS005G012082F01AtanH1 q11EdgeS005G012082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b77b96b673f509c5 : q11EdgeS005G012082F01AtanH0 = N3.frac (813305076394260424446589290522410478730551675146500682467383152315363902520809114904091946165746098727431493368119185874103) (((315 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G012082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082F01AtanH0_exact : hsum (-q11EdgeS005G012082F01AtanDown ^ 2) 0 6 = q11EdgeS005G012082F01AtanH0 := by
  have hBridge1 : q11EdgeS005G012082F01AtanDown = N3.frac (-21498566309) (1099511627776) := by simp only [q11EdgeS005G012082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21498566309 : Int) * (-21498566309 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (462188353342469883481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G012082F01AtanDown * q11EdgeS005G012082F01AtanDown) = N3.frac (462188353342469883481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082F01AtanDown ^ 2) = (q11EdgeS005G012082F01AtanDown * q11EdgeS005G012082F01AtanDown) := pow_two q11EdgeS005G012082F01AtanDown
  have hBridge8 : (q11EdgeS005G012082F01AtanDown ^ 2) = N3.frac (462188353342469883481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082F01AtanDown ^ 2)) = N3.frac (-462188353342469883481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (462188353342469883481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082F01AtanH0 = N3.frac (813305076394260424446589290522410478730551675146500682467383152315363902520809114904091946165746098727431493368119185874103) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b77b96b673f509c5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G012082F01AtanH1 = N3.frac (224227206000126597549971404415883228369582339127639369546958083698754260502877681011289519916107377) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3fe38208d0d9f5e0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-462188353342469883481 : Int) * (224227206000126597549971404415883228369582339127639369546958083698754260502877681011289519916107377 : Int) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (-103635203115781295025248658538261683305649594704724074274544994940098414495861404246340117497318174878005803296274539337 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G012082F01AtanDown ^ 2)) * q11EdgeS005G012082F01AtanH1) = N3.frac (-103635203115781295025248658538261683305649594704724074274544994940098414495861404246340117497318174878005803296274539337) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 400 : Nat) : Int) + (-103635203115781295025248658538261683305649594704724074274544994940098414495861404246340117497318174878005803296274539337 : Int) * 1) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (813305076394260424446589290522410478730551675146500682467383152315363902520809114904091946165746098727431493368119185874103 : Int) * 1 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G012082F01AtanDown ^ 2)) * q11EdgeS005G012082F01AtanH1)) = N3.frac (813305076394260424446589290522410478730551675146500682467383152315363902520809114904091946165746098727431493368119185874103) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (813305076394260424446589290522410478730551675146500682467383152315363902520809114904091946165746098727431493368119185874103 : Int) * ((315 * 2 ^ 400 : Nat) : Int) = (813305076394260424446589290522410478730551675146500682467383152315363902520809114904091946165746098727431493368119185874103 : Int) * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G012082F01AtanDown ^ 2)) * q11EdgeS005G012082F01AtanH1)) = q11EdgeS005G012082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G012082F01AtanDown ^ 2) 0 5 q11EdgeS005G012082F01AtanH1 q11EdgeS005G012082F01AtanH0 q11EdgeS005G012082F01AtanH1_exact hBridge33
theorem q11EdgeS005G012082F01AtanP0_exact : (q11EdgeS005G012082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G012082F01AtanP0 := by
  have hBridge1 : q11EdgeS005G012082F01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G012082F01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G012082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_65bc81e7bb1d8daf : q11EdgeS005G012082F01AtanP1 = N3.frac (462188353342469883481) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G012082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082F01AtanP1_exact : (q11EdgeS005G012082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G012082F01AtanP1 := by
  have hBridge1 : q11EdgeS005G012082F01AtanP1 = N3.frac (462188353342469883481) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_65bc81e7bb1d8daf
  have hBridge2 : q11EdgeS005G012082F01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G012082F01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082F01AtanDown = N3.frac (-21498566309) (1099511627776) := by simp only [q11EdgeS005G012082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-21498566309 : Int) * (-21498566309 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (462188353342469883481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G012082F01AtanDown * q11EdgeS005G012082F01AtanDown) = N3.frac (462188353342469883481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082F01AtanDown ^ 2) = (q11EdgeS005G012082F01AtanDown * q11EdgeS005G012082F01AtanDown) := pow_two q11EdgeS005G012082F01AtanDown
  have hBridge10 : (q11EdgeS005G012082F01AtanDown ^ 2) = N3.frac (462188353342469883481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (462188353342469883481 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (462188353342469883481 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G012082F01AtanP0 * (q11EdgeS005G012082F01AtanDown ^ 2)) = N3.frac (462188353342469883481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (462188353342469883481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (462188353342469883481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G012082F01AtanP0 * (q11EdgeS005G012082F01AtanDown ^ 2)) = q11EdgeS005G012082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082F01AtanDown ^ 2) 0 q11EdgeS005G012082F01AtanP0 q11EdgeS005G012082F01AtanP1 q11EdgeS005G012082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e6fe47f38c627fba : q11EdgeS005G012082F01AtanP2 = N3.frac (213618073965423791913656214677489716677361) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G012082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082F01AtanP2_exact : (q11EdgeS005G012082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G012082F01AtanP2 := by
  have hBridge1 : q11EdgeS005G012082F01AtanP2 = N3.frac (213618073965423791913656214677489716677361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e6fe47f38c627fba
  have hBridge2 : q11EdgeS005G012082F01AtanP1 = N3.frac (462188353342469883481) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_65bc81e7bb1d8daf
  have hBridge3 : q11EdgeS005G012082F01AtanDown = N3.frac (-21498566309) (1099511627776) := by simp only [q11EdgeS005G012082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-21498566309 : Int) * (-21498566309 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (462188353342469883481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G012082F01AtanDown * q11EdgeS005G012082F01AtanDown) = N3.frac (462188353342469883481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082F01AtanDown ^ 2) = (q11EdgeS005G012082F01AtanDown * q11EdgeS005G012082F01AtanDown) := pow_two q11EdgeS005G012082F01AtanDown
  have hBridge10 : (q11EdgeS005G012082F01AtanDown ^ 2) = N3.frac (462188353342469883481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (462188353342469883481 : Int) * (462188353342469883481 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (213618073965423791913656214677489716677361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G012082F01AtanP1 * (q11EdgeS005G012082F01AtanDown ^ 2)) = N3.frac (213618073965423791913656214677489716677361) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (213618073965423791913656214677489716677361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (213618073965423791913656214677489716677361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G012082F01AtanP1 * (q11EdgeS005G012082F01AtanDown ^ 2)) = q11EdgeS005G012082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082F01AtanDown ^ 2) 1 q11EdgeS005G012082F01AtanP1 q11EdgeS005G012082F01AtanP2 q11EdgeS005G012082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_04e6b14b0403e69f : q11EdgeS005G012082F01AtanP3 = N3.frac (98731785850269158231961809709458432178837538240504524140573641) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G012082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082F01AtanP3_exact : (q11EdgeS005G012082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G012082F01AtanP3 := by
  have hBridge1 : q11EdgeS005G012082F01AtanP3 = N3.frac (98731785850269158231961809709458432178837538240504524140573641) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_04e6b14b0403e69f
  have hBridge2 : q11EdgeS005G012082F01AtanP2 = N3.frac (213618073965423791913656214677489716677361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e6fe47f38c627fba
  have hBridge3 : q11EdgeS005G012082F01AtanDown = N3.frac (-21498566309) (1099511627776) := by simp only [q11EdgeS005G012082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-21498566309 : Int) * (-21498566309 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (462188353342469883481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G012082F01AtanDown * q11EdgeS005G012082F01AtanDown) = N3.frac (462188353342469883481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082F01AtanDown ^ 2) = (q11EdgeS005G012082F01AtanDown * q11EdgeS005G012082F01AtanDown) := pow_two q11EdgeS005G012082F01AtanDown
  have hBridge10 : (q11EdgeS005G012082F01AtanDown ^ 2) = N3.frac (462188353342469883481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (213618073965423791913656214677489716677361 : Int) * (462188353342469883481 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (98731785850269158231961809709458432178837538240504524140573641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G012082F01AtanP2 * (q11EdgeS005G012082F01AtanDown ^ 2)) = N3.frac (98731785850269158231961809709458432178837538240504524140573641) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (98731785850269158231961809709458432178837538240504524140573641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (98731785850269158231961809709458432178837538240504524140573641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G012082F01AtanP2 * (q11EdgeS005G012082F01AtanDown ^ 2)) = q11EdgeS005G012082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082F01AtanDown ^ 2) 2 q11EdgeS005G012082F01AtanP2 q11EdgeS005G012082F01AtanP3 q11EdgeS005G012082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_fa6c40e9e74e5259 : q11EdgeS005G012082F01AtanP4 = N3.frac (45632681524697270045939543920701914231939246985852736576834937746078879497769924321) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G012082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082F01AtanP4_exact : (q11EdgeS005G012082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G012082F01AtanP4 := by
  have hBridge1 : q11EdgeS005G012082F01AtanP4 = N3.frac (45632681524697270045939543920701914231939246985852736576834937746078879497769924321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fa6c40e9e74e5259
  have hBridge2 : q11EdgeS005G012082F01AtanP3 = N3.frac (98731785850269158231961809709458432178837538240504524140573641) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_04e6b14b0403e69f
  have hBridge3 : q11EdgeS005G012082F01AtanDown = N3.frac (-21498566309) (1099511627776) := by simp only [q11EdgeS005G012082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-21498566309 : Int) * (-21498566309 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (462188353342469883481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G012082F01AtanDown * q11EdgeS005G012082F01AtanDown) = N3.frac (462188353342469883481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082F01AtanDown ^ 2) = (q11EdgeS005G012082F01AtanDown * q11EdgeS005G012082F01AtanDown) := pow_two q11EdgeS005G012082F01AtanDown
  have hBridge10 : (q11EdgeS005G012082F01AtanDown ^ 2) = N3.frac (462188353342469883481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (98731785850269158231961809709458432178837538240504524140573641 : Int) * (462188353342469883481 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (45632681524697270045939543920701914231939246985852736576834937746078879497769924321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G012082F01AtanP3 * (q11EdgeS005G012082F01AtanDown ^ 2)) = N3.frac (45632681524697270045939543920701914231939246985852736576834937746078879497769924321) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (45632681524697270045939543920701914231939246985852736576834937746078879497769924321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (45632681524697270045939543920701914231939246985852736576834937746078879497769924321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G012082F01AtanP3 * (q11EdgeS005G012082F01AtanDown ^ 2)) = q11EdgeS005G012082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082F01AtanDown ^ 2) 3 q11EdgeS005G012082F01AtanP3 q11EdgeS005G012082F01AtanP4 q11EdgeS005G012082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5d564bc1715b2ac0 : q11EdgeS005G012082F01AtanP5 = N3.frac (21090893932501179190817687638712087466500327031197380142906064980611377456829271121093939094559058041401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G012082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082F01AtanP5_exact : (q11EdgeS005G012082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G012082F01AtanP5 := by
  have hBridge1 : q11EdgeS005G012082F01AtanP5 = N3.frac (21090893932501179190817687638712087466500327031197380142906064980611377456829271121093939094559058041401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5d564bc1715b2ac0
  have hBridge2 : q11EdgeS005G012082F01AtanP4 = N3.frac (45632681524697270045939543920701914231939246985852736576834937746078879497769924321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fa6c40e9e74e5259
  have hBridge3 : q11EdgeS005G012082F01AtanDown = N3.frac (-21498566309) (1099511627776) := by simp only [q11EdgeS005G012082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-21498566309 : Int) * (-21498566309 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (462188353342469883481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G012082F01AtanDown * q11EdgeS005G012082F01AtanDown) = N3.frac (462188353342469883481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082F01AtanDown ^ 2) = (q11EdgeS005G012082F01AtanDown * q11EdgeS005G012082F01AtanDown) := pow_two q11EdgeS005G012082F01AtanDown
  have hBridge10 : (q11EdgeS005G012082F01AtanDown ^ 2) = N3.frac (462188353342469883481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (45632681524697270045939543920701914231939246985852736576834937746078879497769924321 : Int) * (462188353342469883481 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (21090893932501179190817687638712087466500327031197380142906064980611377456829271121093939094559058041401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G012082F01AtanP4 * (q11EdgeS005G012082F01AtanDown ^ 2)) = N3.frac (21090893932501179190817687638712087466500327031197380142906064980611377456829271121093939094559058041401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21090893932501179190817687638712087466500327031197380142906064980611377456829271121093939094559058041401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (21090893932501179190817687638712087466500327031197380142906064980611377456829271121093939094559058041401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G012082F01AtanP4 * (q11EdgeS005G012082F01AtanDown ^ 2)) = q11EdgeS005G012082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082F01AtanDown ^ 2) 4 q11EdgeS005G012082F01AtanP4 q11EdgeS005G012082F01AtanP5 q11EdgeS005G012082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d49d680dd238ec14 : q11EdgeS005G012082F01AtanP6 = N3.frac (9747965537183409168335708489379234098077311444069144235387220236553252682471442383432101856947761860355485251064716543996881) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G012082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082F01AtanP6_exact : (q11EdgeS005G012082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G012082F01AtanP6 := by
  have hBridge1 : q11EdgeS005G012082F01AtanP6 = N3.frac (9747965537183409168335708489379234098077311444069144235387220236553252682471442383432101856947761860355485251064716543996881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d49d680dd238ec14
  have hBridge2 : q11EdgeS005G012082F01AtanP5 = N3.frac (21090893932501179190817687638712087466500327031197380142906064980611377456829271121093939094559058041401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5d564bc1715b2ac0
  have hBridge3 : q11EdgeS005G012082F01AtanDown = N3.frac (-21498566309) (1099511627776) := by simp only [q11EdgeS005G012082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-21498566309 : Int) * (-21498566309 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (462188353342469883481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G012082F01AtanDown * q11EdgeS005G012082F01AtanDown) = N3.frac (462188353342469883481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082F01AtanDown ^ 2) = (q11EdgeS005G012082F01AtanDown * q11EdgeS005G012082F01AtanDown) := pow_two q11EdgeS005G012082F01AtanDown
  have hBridge10 : (q11EdgeS005G012082F01AtanDown ^ 2) = N3.frac (462188353342469883481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21090893932501179190817687638712087466500327031197380142906064980611377456829271121093939094559058041401 : Int) * (462188353342469883481 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (9747965537183409168335708489379234098077311444069144235387220236553252682471442383432101856947761860355485251064716543996881 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G012082F01AtanP5 * (q11EdgeS005G012082F01AtanDown ^ 2)) = N3.frac (9747965537183409168335708489379234098077311444069144235387220236553252682471442383432101856947761860355485251064716543996881) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9747965537183409168335708489379234098077311444069144235387220236553252682471442383432101856947761860355485251064716543996881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (9747965537183409168335708489379234098077311444069144235387220236553252682471442383432101856947761860355485251064716543996881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G012082F01AtanP5 * (q11EdgeS005G012082F01AtanDown ^ 2)) = q11EdgeS005G012082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082F01AtanDown ^ 2) 5 q11EdgeS005G012082F01AtanP5 q11EdgeS005G012082F01AtanP6 q11EdgeS005G012082F01AtanP5_exact hBridge19
def q11EdgeS005G012082F01AtanSeries : QI := ⟨((-274793203608161807646309516728997390627923681704172896322476922848989852349580079787239624911585778148064926382444323425922983312102241906174735504552447760311 : Rat) / (4095 * 2 ^ 520)), ((-274793203595378247332633501152897989845847575105689596305765622185843682623375207443888246833098765667590101292339207043837307224616794063241064031120549685321 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS005G012082F01AtanShifted : QI := ⟨((595291716832715897951252239529068844268324295182821755457911276994089455816288358074779491002943710550058965369756615313136034159029699241398497143142453526930595405720304633 : Rat) / (390529632568359375 * 2 ^ 520)), ((119058343366787006653386199416151919339151872824493932783878673959612522883837582585186644999037184821788445714377185271630687557763037948937442477179312351183776958549724571 : Rat) / (78105926513671875 * 2 ^ 520))⟩
def q11EdgeS005G012082F01AtanPositive : QI := ⟨((302057528968858392073395048363218961695928723792450186450444641070798698101338811098606190413688039750696587485583780081282570905141181967555353376977322996879585218398384741 : Rat) / (78105926513671875 * 2 ^ 520)), ((1510287644845511095689356266637452911385930693806153349977868872747239824266060649420361520008820983463489696144085500213196698641242579586456854460418423555662905639259489287 : Rat) / (390529632568359375 * 2 ^ 520))⟩
def q11EdgeS005G012082F01AtanValue : QI := ⟨((1238818716099 : Rat) / 1099511627776), ((1238818716101 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_b3d885bf09f006d2 : q11EdgeS005G012082F01AtanSeries.lo = N3.frac (-274793203608161807646309516728997390627923681704172896322476922848989852349580079787239624911585778148064926382444323425922983312102241906174735504552447760311) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G012082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9ea57ad7a8948f2b : q11EdgeS005G012082F01AtanSeries.hi = N3.frac (-274793203595378247332633501152897989845847575105689596305765622185843682623375207443888246833098765667590101292339207043837307224616794063241064031120549685321) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G012082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082F01AtanSeries_exact : atser q11EdgeS005G012082F01AtanRatio = q11EdgeS005G012082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G012082F01AtanRatio q11EdgeS005G012082F01AtanDown q11EdgeS005G012082F01AtanUp q11EdgeS005G012082F01AtanH0 q11EdgeS005G012082F01AtanP6 q11EdgeS005G012082F01AtanSeries
    q11EdgeS005G012082F01AtanDown_exact q11EdgeS005G012082F01AtanUp_exact q11EdgeS005G012082F01AtanH0_exact q11EdgeS005G012082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G012082F01AtanDown = N3.frac (-21498566309) (1099511627776) := by simp only [q11EdgeS005G012082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G012082F01AtanUp = N3.frac (-5374641577) (274877906944) := by simp only [q11EdgeS005G012082F01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G012082F01AtanH0 = N3.frac (813305076394260424446589290522410478730551675146500682467383152315363902520809114904091946165746098727431493368119185874103) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b77b96b673f509c5
  have hBridge7 : q11EdgeS005G012082F01AtanP6 = N3.frac (9747965537183409168335708489379234098077311444069144235387220236553252682471442383432101856947761860355485251064716543996881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d49d680dd238ec14
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-21498566309 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G012082F01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (-21498566309 : Int) * (813305076394260424446589290522410478730551675146500682467383152315363902520809114904091946165746098727431493368119185874103 : Int) * (((315 * 2 ^ 440 : Nat) : Int) : Int) = (-17484893114308318361979484491185306927505199332288072211338790429761297737808627009097220880077150807949746477429404064129499471395827 : Int) * 1099511627776 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G012082F01AtanDown * q11EdgeS005G012082F01AtanH0) = N3.frac (-17484893114308318361979484491185306927505199332288072211338790429761297737808627009097220880077150807949746477429404064129499471395827) (((315 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G012082F01AtanDown) = N3.frac (21498566309) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-21498566309) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (21498566309 : Int) * (9747965537183409168335708489379234098077311444069144235387220236553252682471442383432101856947761860355485251064716543996881 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (209567283478984327100143772131413686505148889488765042125357258546726768403744426079088044770833490703993597981886321471406262067682229 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G012082F01AtanDown) * q11EdgeS005G012082F01AtanP6) = N3.frac (209567283478984327100143772131413686505148889488765042125357258546726768403744426079088044770833490703993597981886321471406262067682229) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (209567283478984327100143772131413686505148889488765042125357258546726768403744426079088044770833490703993597981886321471406262067682229 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (209567283478984327100143772131413686505148889488765042125357258546726768403744426079088044770833490703993597981886321471406262067682229 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G012082F01AtanDown) * q11EdgeS005G012082F01AtanP6) / (13 : Rat)) = N3.frac (209567283478984327100143772131413686505148889488765042125357258546726768403744426079088044770833490703993597981886321471406262067682229) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt33 : ((-17484893114308318361979484491185306927505199332288072211338790429761297737808627009097220880077150807949746477429404064129499471395827 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (209567283478984327100143772131413686505148889488765042125357258546726768403744426079088044770833490703993597981886321471406262067682229 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (-274793203608161807646309516728997390627923681704172896322476922848989852349580079787239624911585778148064926382444323425922983312102241906174735504552447760311 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G012082F01AtanDown * q11EdgeS005G012082F01AtanH0) - (((-q11EdgeS005G012082F01AtanDown) * q11EdgeS005G012082F01AtanP6) / (13 : Rat))) = N3.frac (-274793203608161807646309516728997390627923681704172896322476922848989852349580079787239624911585778148064926382444323425922983312102241906174735504552447760311) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt38 : ((-17484893114308318361979484491185306927505199332288072211338790429761297737808627009097220880077150807949746477429404064129499471395827 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (209567283478984327100143772131413686505148889488765042125357258546726768403744426079088044770833490703993597981886321471406262067682229 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (-274793203608161807646177489340405630501850591127730105699978679048611930373041104714355187047491419159635100914238698326779467345373653523647749559449807956041 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G012082F01AtanDown * q11EdgeS005G012082F01AtanH0) + (((-q11EdgeS005G012082F01AtanDown) * q11EdgeS005G012082F01AtanP6) / (13 : Rat))) = N3.frac (-274793203608161807646177489340405630501850591127730105699978679048611930373041104714355187047491419159635100914238698326779467345373653523647749559449807956041) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-5374641577 : Int) * 1099511627776 - (-21498566309 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G012082F01AtanUp - q11EdgeS005G012082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt48 : ((-274793203608161807646177489340405630501850591127730105699978679048611930373041104714355187047491419159635100914238698326779467345373653523647749559449807956041 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 520 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (-274793203595378247332633501152897989845847575105689596305765622185843682623375207443888246833098765667590101292339207043837307224616794063241064031120549685321 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G012082F01AtanDown * q11EdgeS005G012082F01AtanH0) + (((-q11EdgeS005G012082F01AtanDown) * q11EdgeS005G012082F01AtanP6) / (13 : Rat))) + (q11EdgeS005G012082F01AtanUp - q11EdgeS005G012082F01AtanDown)) = N3.frac (-274793203595378247332633501152897989845847575105689596305765622185843682623375207443888246833098765667590101292339207043837307224616794063241064031120549685321) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G012082F01AtanSeries.lo = N3.frac (-274793203608161807646309516728997390627923681704172896322476922848989852349580079787239624911585778148064926382444323425922983312102241906174735504552447760311) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b3d885bf09f006d2
  have hBridge53 : q11EdgeS005G012082F01AtanSeries.hi = N3.frac (-274793203595378247332633501152897989845847575105689596305765622185843682623375207443888246833098765667590101292339207043837307224616794063241064031120549685321) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9ea57ad7a8948f2b
  have hInt54 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt56 : (-274793203608161807646309516728997390627923681704172896322476922848989852349580079787239624911585778148064926382444323425922983312102241906174735504552447760311 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (-274793203608161807646309516728997390627923681704172896322476922848989852349580079787239624911585778148064926382444323425922983312102241906174735504552447760311 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G012082F01AtanDown * q11EdgeS005G012082F01AtanH0) - (((-q11EdgeS005G012082F01AtanDown) * q11EdgeS005G012082F01AtanP6) / (13 : Rat))) = q11EdgeS005G012082F01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt60 : (-274793203595378247332633501152897989845847575105689596305765622185843682623375207443888246833098765667590101292339207043837307224616794063241064031120549685321 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (-274793203595378247332633501152897989845847575105689596305765622185843682623375207443888246833098765667590101292339207043837307224616794063241064031120549685321 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G012082F01AtanDown * q11EdgeS005G012082F01AtanH0) + (((-q11EdgeS005G012082F01AtanDown) * q11EdgeS005G012082F01AtanP6) / (13 : Rat))) + (q11EdgeS005G012082F01AtanUp - q11EdgeS005G012082F01AtanDown)) = q11EdgeS005G012082F01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_012bfe183901494d : q11EdgeS005G012082F01AtanShifted.lo = N3.frac (595291716832715897951252239529068844268324295182821755457911276994089455816288358074779491002943710550058965369756615313136034159029699241398497143142453526930595405720304633) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G012082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2f5dd06d2134c9ea : q11EdgeS005G012082F01AtanShifted.hi = N3.frac (119058343366787006653386199416151919339151872824493932783878673959612522883837582585186644999037184821788445714377185271630687557763037948937442477179312351183776958549724571) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G012082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082F01AtanShifted_exact : atanS q11EdgeS005G012082F01AtanReduced = q11EdgeS005G012082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G012082F01AtanReduced q11EdgeS005G012082F01AtanRatio q11EdgeS005G012082F01AtanIndex q11EdgeS005G012082F01AtanSeries q11EdgeS005G012082F01AtanShifted
    q11EdgeS005G012082F01AtanIndex_exact q11EdgeS005G012082F01AtanRatio_exact q11EdgeS005G012082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G012082F01AtanSeries.lo = N3.frac (-274793203608161807646309516728997390627923681704172896322476922848989852349580079787239624911585778148064926382444323425922983312102241906174735504552447760311) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b3d885bf09f006d2
  have hBridge9 : q11EdgeS005G012082F01AtanSeries.hi = N3.frac (-274793203595378247332633501152897989845847575105689596305765622185843682623375207443888246833098765667590101292339207043837307224616794063241064031120549685321) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9ea57ad7a8948f2b
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt12 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt13 : ((463647609000806116214 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (-274793203608161807646309516728997390627923681704172896322476922848989852349580079787239624911585778148064926382444323425922983312102241906174735504552447760311 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (595291716832715897951252239529068844268324295182821755457911276994089455816288358074779491002943710550058965369756615313136034159029699241398497143142453526930595405720304633 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G012082F01AtanSeries.lo) = N3.frac (595291716832715897951252239529068844268324295182821755457911276994089455816288358074779491002943710550058965369756615313136034159029699241398497143142453526930595405720304633) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt17 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt18 : ((463647609000806116215 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (-274793203595378247332633501152897989845847575105689596305765622185843682623375207443888246833098765667590101292339207043837307224616794063241064031120549685321 : Int) * 1000000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (119058343366787006653386199416151919339151872824493932783878673959612522883837582585186644999037184821788445714377185271630687557763037948937442477179312351183776958549724571 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G012082F01AtanSeries.hi) = N3.frac (119058343366787006653386199416151919339151872824493932783878673959612522883837582585186644999037184821788445714377185271630687557763037948937442477179312351183776958549724571) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G012082F01AtanShifted.lo = N3.frac (595291716832715897951252239529068844268324295182821755457911276994089455816288358074779491002943710550058965369756615313136034159029699241398497143142453526930595405720304633) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_012bfe183901494d
  have hBridge21 : q11EdgeS005G012082F01AtanShifted.hi = N3.frac (119058343366787006653386199416151919339151872824493932783878673959612522883837582585186644999037184821788445714377185271630687557763037948937442477179312351183776958549724571) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2f5dd06d2134c9ea
  have hInt22 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt23 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt24 : (595291716832715897951252239529068844268324295182821755457911276994089455816288358074779491002943710550058965369756615313136034159029699241398497143142453526930595405720304633 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (595291716832715897951252239529068844268324295182821755457911276994089455816288358074779491002943710550058965369756615313136034159029699241398497143142453526930595405720304633 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G012082F01AtanSeries.lo) = q11EdgeS005G012082F01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt27 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt28 : (119058343366787006653386199416151919339151872824493932783878673959612522883837582585186644999037184821788445714377185271630687557763037948937442477179312351183776958549724571 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (119058343366787006653386199416151919339151872824493932783878673959612522883837582585186644999037184821788445714377185271630687557763037948937442477179312351183776958549724571 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G012082F01AtanSeries.hi) = q11EdgeS005G012082F01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G012082F01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_e68d5b718bfafdfb : q11EdgeS005G012082F01AtanPositive.lo = N3.frac (302057528968858392073395048363218961695928723792450186450444641070798698101338811098606190413688039750696587485583780081282570905141181967555353376977322996879585218398384741) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G012082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4f3943c08b9c9236 : q11EdgeS005G012082F01AtanPositive.hi = N3.frac (1510287644845511095689356266637452911385930693806153349977868872747239824266060649420361520008820983463489696144085500213196698641242579586456854460418423555662905639259489287) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G012082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082F01AtanPositive_exact : atanP q11EdgeS005G012082F01AtanMagnitude = q11EdgeS005G012082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G012082F01AtanMagnitude q11EdgeS005G012082F01AtanReduced q11EdgeS005G012082F01AtanShifted q11EdgeS005G012082F01AtanPositive
    q11EdgeS005G012082F01AtanReduced_exact q11EdgeS005G012082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G012082F01AtanMagnitude = N3.frac (1879263200683041477061) (894145147412500000000) := by simp only [q11EdgeS005G012082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (894145147412500000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 894145147412500000000 < (1879263200683041477061 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G012082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G012082F01AtanShifted.lo = N3.frac (595291716832715897951252239529068844268324295182821755457911276994089455816288358074779491002943710550058965369756615313136034159029699241398497143142453526930595405720304633) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_012bfe183901494d
  have hBridge24 : q11EdgeS005G012082F01AtanShifted.hi = N3.frac (119058343366787006653386199416151919339151872824493932783878673959612522883837582585186644999037184821788445714377185271630687557763037948937442477179312351183776958549724571) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2f5dd06d2134c9ea
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt32 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) - (119058343366787006653386199416151919339151872824493932783878673959612522883837582585186644999037184821788445714377185271630687557763037948937442477179312351183776958549724571 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (302057528968858392073395048363218961695928723792450186450444641070798698101338811098606190413688039750696587485583780081282570905141181967555353376977322996879585218398384741 : Int) * 100000000000000000000 * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G012082F01AtanShifted.hi) = N3.frac (302057528968858392073395048363218961695928723792450186450444641070798698101338811098606190413688039750696587485583780081282570905141181967555353376977322996879585218398384741) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt42 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt43 : ((314159265358979323847 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) - (595291716832715897951252239529068844268324295182821755457911276994089455816288358074779491002943710550058965369756615313136034159029699241398497143142453526930595405720304633 : Int) * 200000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (1510287644845511095689356266637452911385930693806153349977868872747239824266060649420361520008820983463489696144085500213196698641242579586456854460418423555662905639259489287 : Int) * 200000000000000000000 * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G012082F01AtanShifted.lo) = N3.frac (1510287644845511095689356266637452911385930693806153349977868872747239824266060649420361520008820983463489696144085500213196698641242579586456854460418423555662905639259489287) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G012082F01AtanPositive.lo = N3.frac (302057528968858392073395048363218961695928723792450186450444641070798698101338811098606190413688039750696587485583780081282570905141181967555353376977322996879585218398384741) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e68d5b718bfafdfb
  have hBridge46 : q11EdgeS005G012082F01AtanPositive.hi = N3.frac (1510287644845511095689356266637452911385930693806153349977868872747239824266060649420361520008820983463489696144085500213196698641242579586456854460418423555662905639259489287) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4f3943c08b9c9236
  have hInt47 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (302057528968858392073395048363218961695928723792450186450444641070798698101338811098606190413688039750696587485583780081282570905141181967555353376977322996879585218398384741 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (302057528968858392073395048363218961695928723792450186450444641070798698101338811098606190413688039750696587485583780081282570905141181967555353376977322996879585218398384741 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G012082F01AtanShifted.hi) = q11EdgeS005G012082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt52 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt53 : (1510287644845511095689356266637452911385930693806153349977868872747239824266060649420361520008820983463489696144085500213196698641242579586456854460418423555662905639259489287 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (1510287644845511095689356266637452911385930693806153349977868872747239824266060649420361520008820983463489696144085500213196698641242579586456854460418423555662905639259489287 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G012082F01AtanShifted.lo) = q11EdgeS005G012082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G012082F01AtanValue_exact : atanI q11EdgeS005G012082F01AtanArgument = q11EdgeS005G012082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G012082F01AtanArgument q11EdgeS005G012082F01AtanMagnitude q11EdgeS005G012082F01AtanPositive q11EdgeS005G012082F01AtanValue
    q11EdgeS005G012082F01AtanMagnitude_exact q11EdgeS005G012082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G012082F01AtanArgument = N3.frac (1879263200683041477061) (894145147412500000000) := by simp only [q11EdgeS005G012082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (894145147412500000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 894145147412500000000 ≤ (1879263200683041477061 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G012082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G012082F01AtanPositive.lo = N3.frac (302057528968858392073395048363218961695928723792450186450444641070798698101338811098606190413688039750696587485583780081282570905141181967555353376977322996879585218398384741) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e68d5b718bfafdfb
  have hBridge10 : q11EdgeS005G012082F01AtanPositive.hi = N3.frac (1510287644845511095689356266637452911385930693806153349977868872747239824266060649420361520008820983463489696144085500213196698641242579586456854460418423555662905639259489287) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4f3943c08b9c9236
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1238818716099 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) ≤ (302057528968858392073395048363218961695928723792450186450444641070798698101338811098606190413688039750696587485583780081282570905141181967555353376977322996879585218398384741 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 79472399836813058967577526902356496878560286897455456272000645034962220906298702837939583254066861619821916755983683196266176360918813990795243526981366544916470226030166016 rfl
  have hInt13 : (302057528968858392073395048363218961695928723792450186450444641070798698101338811098606190413688039750696587485583780081282570905141181967555353376977322996879585218398384741 : Int) * 1099511627776 < ((1238818716099 : Int)+1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 188618290949880960186502709267823873687982696673471549986680918012111137019244143207000237307424688850835702674063486619388716950189199700272362882588527855083529773969833983 rfl
  have hBridge14 : (rdn q11EdgeS005G012082F01AtanPositive.lo) = N3.frac (1238818716099) 1099511627776 := root129_rdn_cert (1238818716099 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((390529632568359375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt16 : ((1238818716101 : Int)-1) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) < (1510287644845511095689356266637452911385930693806153349977868872747239824266060649420361520008820983463489696144085500213196698641242579586456854460418423555662905639259489287 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 397362008040974324493993791159898677528774938259225786216758550644789490659808694535635131234619947719835606989754097755419182438433919149850376643843922164090917203803635711 rfl
  have hInt17 : (1510287644845511095689356266637452911385930693806153349977868872747239824266060649420361520008820983463489696144085500213196698641242579586456854460418423555662905639259489287 : Int) * 1099511627776 ≤ (1238818716101 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 943091445892495771276407389691003175303939979595409245076649264590577298967905535689063971572837804633452490160481751322855284117106149305487655404005549835909082796196364288 rfl
  have hBridge18 : (rup q11EdgeS005G012082F01AtanPositive.hi) = N3.frac (1238818716101) 1099511627776 := root129_rup_cert (1238818716101 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G012082F01AtanValue.lo = N3.frac (1238818716099) (1099511627776) := by simp only [q11EdgeS005G012082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G012082F01AtanValue.hi = N3.frac (1238818716101) (1099511627776) := by simp only [q11EdgeS005G012082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1238818716099 : Int) * 1099511627776 = (1238818716099 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G012082F01AtanPositive.lo) = q11EdgeS005G012082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1238818716101 : Int) * 1099511627776 = (1238818716101 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G012082F01AtanPositive.hi) = q11EdgeS005G012082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G012082F01 : EV := ⟨⟨((317343824133 : Rat) / 274877906944), ((1269375296537 : Rat) / 1099511627776)⟩, ⟨((2101403353315 : Rat) / 2199023255552), ((2101403353317 : Rat) / 2199023255552)⟩, ⟨((1238818716099 : Rat) / 1099511627776), ((1238818716101 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G012082F01AtU_exact : edge q11EdgeS005G012082F01U q11EdgeS005G012082Y = q11EdgeS005G012082F01 := by
  refine q11Edge082_exact q11EdgeS005G012082F01U q11EdgeS005G012082Y q11EdgeS005G012082F01LogArgument q11EdgeS005G012082F01AtanArgument q11EdgeS005G012082F01LogValue q11EdgeS005G012082F01AtanValue q11EdgeS005G012082F01
    q11EdgeS005G012082F01LogArgument_exact q11EdgeS005G012082F01AtanArgument_exact q11EdgeS005G012082F01LogValue_exact q11EdgeS005G012082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G012082F01U = N3.frac (1879263200683041477061) (800359831592118445000) := by simp only [q11EdgeS005G012082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (1 : Int) := by decide +kernel
  have hInt17 : 0 < (800359831592118445000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 800359831592118445000 ≤ (1879263200683041477061 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G012082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (160071966318423689 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 160071966318423689 ≤ (178829029482500000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G012082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G012082F01LogValue.lo = N3.frac (2101403353315) (1099511627776) := by simp only [q11EdgeS005G012082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G012082F01LogValue.hi = N3.frac (2101403353317) (1099511627776) := by simp only [q11EdgeS005G012082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (2101403353315 : Int) * (2199023255552 : Int) = (2101403353315 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082F01LogValue.lo) = N3.frac (2101403353315) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (2101403353317 : Int) * (2199023255552 : Int) = (2101403353317 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082F01LogValue.hi) = N3.frac (2101403353317) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G012082F01AtanValue.lo = N3.frac (1238818716099) (1099511627776) := by simp only [q11EdgeS005G012082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G012082F01AtanValue.hi = N3.frac (1238818716101) (1099511627776) := by simp only [q11EdgeS005G012082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((2101403353315 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-97619902237 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082F01LogValue.lo) - (1 : Rat)) = N3.frac (-97619902237) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1760009882480750762308287856640000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1879263200683041477061 : Int) * (-97619902237 : Int) * (1760009882480750762308287856640000 : Int) = (-183453489928270220614510898085457 : Int) * 800359831592118445000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G012082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082F01LogValue.lo) - (1 : Rat))) = N3.frac (-183453489928270220614510898085457) (1760009882480750762308287856640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (160071966318423689 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (5500030882752346132213399552 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (178829029482500000 : Int) * (1238818716099 : Int) * (5500030882752346132213399552 : Int) = (6923023397023152137148984375 : Int) * 160071966318423689 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G012082Y * q11EdgeS005G012082F01AtanValue.lo) = N3.frac (6923023397023152137148984375) (5500030882752346132213399552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1760009882480750762308287856640000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (5500030882752346132213399552 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (1760009882480750762308287856640000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-183453489928270220614510898085457 : Int) * 5500030882752346132213399552 + (6923023397023152137148984375 : Int) * 1760009882480750762308287856640000) * (1760009882480750762308287856640000 : Int) = (2031913997119138463273164101914543 : Int) * 1760009882480750762308287856640000 * 5500030882752346132213399552 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G012082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G012082Y * q11EdgeS005G012082F01AtanValue.lo)) = N3.frac (2031913997119138463273164101914543) (1760009882480750762308287856640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((2101403353317 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-97619902235 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082F01LogValue.hi) - (1 : Rat)) = N3.frac (-97619902235) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (352001976496150152461657571328000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (1879263200683041477061 : Int) * (-97619902235 : Int) * (352001976496150152461657571328000 : Int) = (-36690697984902338842628963026267 : Int) * 800359831592118445000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G012082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082F01LogValue.hi) - (1 : Rat))) = N3.frac (-36690697984902338842628963026267) (352001976496150152461657571328000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (160071966318423689 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (5500030882752346132213399552 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (178829029482500000 : Int) * (1238818716101 : Int) * (5500030882752346132213399552 : Int) = (6923023397034328951491640625 : Int) * 160071966318423689 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G012082Y * q11EdgeS005G012082F01AtanValue.hi) = N3.frac (6923023397034328951491640625) (5500030882752346132213399552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (352001976496150152461657571328000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (5500030882752346132213399552 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (352001976496150152461657571328000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-36690697984902338842628963026267 : Int) * 5500030882752346132213399552 + (6923023397034328951491640625 : Int) * 352001976496150152461657571328000) * (352001976496150152461657571328000 : Int) = (406382799425294714052836036973733 : Int) * 352001976496150152461657571328000 * 5500030882752346132213399552 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G012082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G012082Y * q11EdgeS005G012082F01AtanValue.hi)) = N3.frac (406382799425294714052836036973733) (352001976496150152461657571328000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1760009882480750762308287856640000 : Nat) := by decide +kernel
  have hInt79 : (1269375296532 : Int) * 1760009882480750762308287856640000 ≤ (2031913997119138463273164101914543 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (2031913997119138463273164101914543 : Int) * 1099511627776 < ((1269375296532 : Int)+1) * 1760009882480750762308287856640000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G012082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G012082Y * q11EdgeS005G012082F01AtanValue.lo))) = N3.frac (1269375296532) 1099511627776 := root129_rdn_cert (1269375296532 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (352001976496150152461657571328000 : Nat) := by decide +kernel
  have hInt83 : ((1269375296537 : Int)-1) * 352001976496150152461657571328000 < (406382799425294714052836036973733 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (406382799425294714052836036973733 : Int) * 1099511627776 ≤ (1269375296537 : Int) * 352001976496150152461657571328000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G012082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G012082Y * q11EdgeS005G012082F01AtanValue.hi))) = N3.frac (1269375296537) 1099511627776 := root129_rup_cert (1269375296537 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G012082F01.g.lo = N3.frac (317343824133) (274877906944) := by simp only [q11EdgeS005G012082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1269375296532 : Int) * 274877906944 = (317343824133 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G012082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G012082Y * q11EdgeS005G012082F01AtanValue.lo))) = q11EdgeS005G012082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G012082F01.g.hi = N3.frac (1269375296537) (1099511627776) := by simp only [q11EdgeS005G012082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1269375296537 : Int) * 1099511627776 = (1269375296537 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G012082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G012082Y * q11EdgeS005G012082F01AtanValue.hi))) = q11EdgeS005G012082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G012082F01.l.lo = N3.frac (2101403353315) (2199023255552) := by simp only [q11EdgeS005G012082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (2101403353315 : Int) * 2199023255552 = (2101403353315 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082F01LogValue.lo) = q11EdgeS005G012082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G012082F01.l.hi = N3.frac (2101403353317) (2199023255552) := by simp only [q11EdgeS005G012082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (2101403353317 : Int) * 2199023255552 = (2101403353317 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082F01LogValue.hi) = q11EdgeS005G012082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G012082F01.a.lo = N3.frac (1238818716099) (1099511627776) := by simp only [q11EdgeS005G012082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1238818716099 : Int) * 1099511627776 = (1238818716099 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G012082F01AtanValue.lo = q11EdgeS005G012082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G012082F01.a.hi = N3.frac (1238818716101) (1099511627776) := by simp only [q11EdgeS005G012082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (1238818716101 : Int) * 1099511627776 = (1238818716101 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G012082F01AtanValue.hi = q11EdgeS005G012082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G012082F01_exact : edge (q11EdgeS005G012082X + frequencyEdge 1) q11EdgeS005G012082Y = q11EdgeS005G012082F01 := by
  rw [q11EdgeS005G012082F01U_exact]
  exact q11EdgeS005G012082F01AtU_exact

end Li2Lean.P0.Q11Data
end
