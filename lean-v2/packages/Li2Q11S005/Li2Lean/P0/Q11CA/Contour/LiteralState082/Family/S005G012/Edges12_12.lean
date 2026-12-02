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

def q11EdgeS005G012082F03U : Rat := ((3479982863867278367061 : Rat) / 800359831592118445000)
def q11EdgeS005G012082F03LogArgument : Rat := ((12909776277451225834843135367257994649777721 : Rat) / 640575860026164198494969842909218025000000)
def q11EdgeS005G012082F03AtanArgument : Rat := ((3479982863867278367061 : Rat) / 894145147412500000000)
theorem q11EdgeS005G012082F03U_exact : q11EdgeS005G012082X + frequencyEdge 3 = q11EdgeS005G012082F03U := by
  have hBridge1 : q11EdgeS005G012082X = N3.frac (678723453294863809561) (800359831592118445000) := by simp only [q11EdgeS005G012082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((678723453294863809561 : Int) * 2 + (7 : Int) * 800359831592118445000) * (800359831592118445000 : Int) = (3479982863867278367061 : Int) * 800359831592118445000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G012082X + frequencyEdge 3) = N3.frac (3479982863867278367061) (800359831592118445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G012082F03U = N3.frac (3479982863867278367061) (800359831592118445000) := by simp only [q11EdgeS005G012082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (3479982863867278367061 : Int) * 800359831592118445000 = (3479982863867278367061 : Int) * 800359831592118445000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G012082X + frequencyEdge 3) = q11EdgeS005G012082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G012082F03LogArgument_exact : q11EdgeS005G012082F03U ^ 2 + q11EdgeS005G012082Y ^ 2 = q11EdgeS005G012082F03LogArgument := by
  have hBridge1 : q11EdgeS005G012082F03U = N3.frac (3479982863867278367061) (800359831592118445000) := by simp only [q11EdgeS005G012082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (640575860026164198494969842909218025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (3479982863867278367061 : Int) * (3479982863867278367061 : Int) * (640575860026164198494969842909218025000000 : Int) = (12110280732809904479397979117257994649777721 : Int) * 800359831592118445000 * 800359831592118445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082F03U * q11EdgeS005G012082F03U) = N3.frac (12110280732809904479397979117257994649777721) (640575860026164198494969842909218025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082F03U ^ 2) = (q11EdgeS005G012082F03U * q11EdgeS005G012082F03U) := pow_two q11EdgeS005G012082F03U
  have hBridge8 : (q11EdgeS005G012082F03U ^ 2) = N3.frac (12110280732809904479397979117257994649777721) (640575860026164198494969842909218025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((12110280732809904479397979117257994649777721 : Int) * 25623034401046567939798793716368721 + (31979821785652854217806250000000000 : Int) * 640575860026164198494969842909218025000000) * (640575860026164198494969842909218025000000 : Int) = (12909776277451225834843135367257994649777721 : Int) * 640575860026164198494969842909218025000000 * 25623034401046567939798793716368721 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G012082F03U ^ 2) + (q11EdgeS005G012082Y ^ 2)) = N3.frac (12909776277451225834843135367257994649777721) (640575860026164198494969842909218025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G012082F03LogArgument = N3.frac (12909776277451225834843135367257994649777721) (640575860026164198494969842909218025000000) := by simp only [q11EdgeS005G012082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (640575860026164198494969842909218025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (640575860026164198494969842909218025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (12909776277451225834843135367257994649777721 : Int) * 640575860026164198494969842909218025000000 = (12909776277451225834843135367257994649777721 : Int) * 640575860026164198494969842909218025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G012082F03U ^ 2) + (q11EdgeS005G012082Y ^ 2)) = q11EdgeS005G012082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G012082F03AtanArgument_exact : q11EdgeS005G012082F03U / q11EdgeS005G012082Y = q11EdgeS005G012082F03AtanArgument := by
  have hBridge1 : q11EdgeS005G012082F03U = N3.frac (3479982863867278367061) (800359831592118445000) := by simp only [q11EdgeS005G012082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082Y = N3.frac (178829029482500000) (160071966318423689) := by simp only [q11EdgeS005G012082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (160071966318423689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (178829029482500000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (3479982863867278367061 : Int) * 160071966318423689 * (894145147412500000000 : Int) = (3479982863867278367061 : Int) * 800359831592118445000 * (178829029482500000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082F03U / q11EdgeS005G012082Y) = N3.frac (3479982863867278367061) (894145147412500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G012082F03AtanArgument = N3.frac (3479982863867278367061) (894145147412500000000) := by simp only [q11EdgeS005G012082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3479982863867278367061 : Int) * 894145147412500000000 = (3479982863867278367061 : Int) * 894145147412500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G012082F03U / q11EdgeS005G012082Y) = q11EdgeS005G012082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G012082F03LogK : Int := 4
def q11EdgeS005G012082F03LogDown : Rat := ((692465269085 : Rat) / 549755813888)
def q11EdgeS005G012082F03LogUp : Rat := ((1384930538171 : Rat) / 1099511627776)
def q11EdgeS005G012082F03LogY : Rat := ((142709455197 : Rat) / 1242221082973)
theorem q11EdgeS005G012082F03LogK_exact : logRed q11EdgeS005G012082F03LogArgument = q11EdgeS005G012082F03LogK := by
  have hBridge1 : q11EdgeS005G012082F03LogArgument = N3.frac (12909776277451225834843135367257994649777721) (640575860026164198494969842909218025000000) := by simp only [q11EdgeS005G012082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (640575860026164198494969842909218025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-47025081153815618231971429007374386667319 : Int) * 12909776277451225834843135367257994649777721 + (947714884385358179800428591962443429676613 : Int) * 640575860026164198494969842909218025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G012082F03LogArgument.num = (12909776277451225834843135367257994649777721 : Int) ∧ q11EdgeS005G012082F03LogArgument.den = (640575860026164198494969842909218025000000 : Nat) := N3.canonical hInt2 (-47025081153815618231971429007374386667319) (947714884385358179800428591962443429676613) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 12909776277451225834843135367257994649777721 := by decide +kernel
  have hInt6 : (12909776277451225834843135367257994649777721 : Nat) < 2 ^ (143 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 12909776277451225834843135367257994649777721 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 640575860026164198494969842909218025000000 := by decide +kernel
  have hInt9 : (640575860026164198494969842909218025000000 : Nat) < 2 ^ (138 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 640575860026164198494969842909218025000000 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (640575860026164198494969842909218025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (20498427520837254351839034973094976800000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (12909776277451225834843135367257994649777721 : Int) * 1 * (20498427520837254351839034973094976800000000 : Int) = (12909776277451225834843135367257994649777721 : Int) * 640575860026164198494969842909218025000000 * (32 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G012082F03LogArgument / pow2z (5 : Int)) = N3.frac (12909776277451225834843135367257994649777721) (20498427520837254351839034973094976800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (20498427520837254351839034973094976800000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (12909776277451225834843135367257994649777721 : Int) * 3 ≤ (4 : Int) * 20498427520837254351839034973094976800000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G012082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (20498427520837254351839034973094976800000000 : Int) := by decide +kernel
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : (12909776277451225834843135367257994649777721 : Int) * 3 < (2 : Int) * 20498427520837254351839034973094976800000000 := by decide +kernel
  have hBridge46 : (q11EdgeS005G012082F03LogArgument / pow2z (5 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 138 = 5 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G012082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G012082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 12909776277451225834843135367257994649777721 : Int) - (Nat.log2 640575860026164198494969842909218025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS005G012082F03LogArgument 5 he hBridge42 hBridge46
theorem q11EdgeS005G012082F03LogDown_exact : rdn (q11EdgeS005G012082F03LogArgument / pow2z q11EdgeS005G012082F03LogK) = q11EdgeS005G012082F03LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G012082F03LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G012082F03LogK]
  have hBridge8 : pow2z q11EdgeS005G012082F03LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082F03LogArgument = N3.frac (12909776277451225834843135367257994649777721) (640575860026164198494969842909218025000000) := by simp only [q11EdgeS005G012082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (640575860026164198494969842909218025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (10249213760418627175919517486547488400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (12909776277451225834843135367257994649777721 : Int) * 1 * (10249213760418627175919517486547488400000000 : Int) = (12909776277451225834843135367257994649777721 : Int) * 640575860026164198494969842909218025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082F03LogArgument / pow2z q11EdgeS005G012082F03LogK) = N3.frac (12909776277451225834843135367257994649777721) (10249213760418627175919517486547488400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (10249213760418627175919517486547488400000000 : Nat) := by decide +kernel
  have hInt17 : (1384930538170 : Int) * 10249213760418627175919517486547488400000000 ≤ (12909776277451225834843135367257994649777721 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (12909776277451225834843135367257994649777721 : Int) * 1099511627776 < ((1384930538170 : Int)+1) * 10249213760418627175919517486547488400000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G012082F03LogArgument / pow2z q11EdgeS005G012082F03LogK)) = N3.frac (1384930538170) 1099511627776 := root129_rdn_cert (1384930538170 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G012082F03LogDown = N3.frac (692465269085) (549755813888) := by simp only [q11EdgeS005G012082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1384930538170 : Int) * 549755813888 = (692465269085 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G012082F03LogArgument / pow2z q11EdgeS005G012082F03LogK)) = q11EdgeS005G012082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G012082F03LogUp_exact : rup (q11EdgeS005G012082F03LogArgument / pow2z q11EdgeS005G012082F03LogK) = q11EdgeS005G012082F03LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G012082F03LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G012082F03LogK]
  have hBridge8 : pow2z q11EdgeS005G012082F03LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082F03LogArgument = N3.frac (12909776277451225834843135367257994649777721) (640575860026164198494969842909218025000000) := by simp only [q11EdgeS005G012082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (640575860026164198494969842909218025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (10249213760418627175919517486547488400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (12909776277451225834843135367257994649777721 : Int) * 1 * (10249213760418627175919517486547488400000000 : Int) = (12909776277451225834843135367257994649777721 : Int) * 640575860026164198494969842909218025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082F03LogArgument / pow2z q11EdgeS005G012082F03LogK) = N3.frac (12909776277451225834843135367257994649777721) (10249213760418627175919517486547488400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (10249213760418627175919517486547488400000000 : Nat) := by decide +kernel
  have hInt17 : ((1384930538171 : Int)-1) * 10249213760418627175919517486547488400000000 < (12909776277451225834843135367257994649777721 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (12909776277451225834843135367257994649777721 : Int) * 1099511627776 ≤ (1384930538171 : Int) * 10249213760418627175919517486547488400000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G012082F03LogArgument / pow2z q11EdgeS005G012082F03LogK)) = N3.frac (1384930538171) 1099511627776 := root129_rup_cert (1384930538171 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G012082F03LogUp = N3.frac (1384930538171) (1099511627776) := by simp only [q11EdgeS005G012082F03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1384930538171 : Int) * 1099511627776 = (1384930538171 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G012082F03LogArgument / pow2z q11EdgeS005G012082F03LogK)) = q11EdgeS005G012082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G012082F03LogY_exact : logCoordinate q11EdgeS005G012082F03LogDown = q11EdgeS005G012082F03LogY := by
  have hBridge1 : q11EdgeS005G012082F03LogDown = N3.frac (692465269085) (549755813888) := by simp only [q11EdgeS005G012082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((692465269085 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (142709455197 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G012082F03LogDown - (1 : Rat)) = N3.frac (142709455197) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((692465269085 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1242221082973 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G012082F03LogDown + (1 : Rat)) = N3.frac (1242221082973) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1242221082973 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1242221082973 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (142709455197 : Int) * 549755813888 * (1242221082973 : Int) = (142709455197 : Int) * 549755813888 * (1242221082973 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G012082F03LogDown - (1 : Rat)) / (q11EdgeS005G012082F03LogDown + (1 : Rat))) = N3.frac (142709455197) (1242221082973) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G012082F03LogDown = ((q11EdgeS005G012082F03LogDown - (1 : Rat)) / (q11EdgeS005G012082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G012082F03LogDown = N3.frac (142709455197) (1242221082973) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G012082F03LogY = N3.frac (142709455197) (1242221082973) := by simp only [q11EdgeS005G012082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1242221082973 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1242221082973 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (142709455197 : Int) * 1242221082973 = (142709455197 : Int) * 1242221082973 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G012082F03LogDown = q11EdgeS005G012082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G012082F03LogH0 : Rat := ((3383539946947889539296056857685452547764404809543481885820744547828161256971439339229973410717121044143102394821904063932908 : Rat) / 3368601887657827137028922956221211274790075943920786571839693718549158650766224640490030570387949695378350004495495235589865)
def q11EdgeS005G012082F03LogH1 : Rat := ((2200442057814568153055342872722782630326849958710662668023599366650212749711672898200836705605788481 : Rat) / 6548972258585355761765568510652177131922081720046396903443806434250726982875266753984853110689875555)
def q11EdgeS005G012082F03LogH2 : Rat := ((285628248371797052711047564646957283971788271381901453876214330954651012448 : Rat) / 1414666614223581563617506471450623936549953584342717716230404038788622778265)
def q11EdgeS005G012082F03LogH3 : Rat := ((26464961555889772740279607895304117832261039646951 : Rat) / 183352277308113882369353996385416394793563842708957)
def q11EdgeS005G012082F03LogH4 : Rat := ((17157539306232363408485300 : Rat) / 152768208679278682101354171)
def q11EdgeS005G012082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G012082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G012082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G012082F03LogP1 : Rat := ((20365988602624550308809 : Rat) / 1543113218982612950518729)
def q11EdgeS005G012082F03LogP2 : Rat := ((414773491762233083345549411478269417262998481 : Rat) / 2381198406598881589212389563446966166150179775441)
def q11EdgeS005G012082F03LogP3 : Rat := ((8447272205900426781848665231401142042457930474133819738877847919129 : Rat) / 3674458738243068996409107718053568666363515803487578483715335165684734489)
def q11EdgeS005G012082F03LogP4 : Rat := ((172037049468635235450854250770137829272657256807090202091720195895977531428679355008307361 : Rat) / 5670105851589052607589236805759460720278858632074802513804161414935694357467763423363509186744481)
def q11EdgeS005G012082F03LogP5 : Rat := ((3503704588707381154059909348008486199597299549733516978184733071247787648813435261706606523568180625072937843049 : Rat) / 8749615292617732823451747938236912402052145308885159926856347320906905586405778286987092390618051156826883128559727884649)
def q11EdgeS005G012082F03LogP6 : Rat := ((71356407720577862279706425040599864527658145524963647160312301061827816729347842139406122562215401816762648676145992905523115324118641 : Rat) / 13501647019050846639643755491785682297138487801923123016372358228973123548779994949283559590902950360398037312575196730074006916808872690426091121)
theorem q11EdgeS005G012082F03LogH6_exact : hsum (q11EdgeS005G012082F03LogY ^ 2) 6 0 = q11EdgeS005G012082F03LogH6 := by
  have hBridge1 : q11EdgeS005G012082F03LogY = N3.frac (142709455197) (1242221082973) := by simp only [q11EdgeS005G012082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1242221082973 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1242221082973 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1543113218982612950518729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (142709455197 : Int) * (142709455197 : Int) * (1543113218982612950518729 : Int) = (20365988602624550308809 : Int) * 1242221082973 * 1242221082973 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082F03LogY * q11EdgeS005G012082F03LogY) = N3.frac (20365988602624550308809) (1543113218982612950518729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082F03LogY ^ 2) = (q11EdgeS005G012082F03LogY * q11EdgeS005G012082F03LogY) := pow_two q11EdgeS005G012082F03LogY
  have hBridge8 : (q11EdgeS005G012082F03LogY ^ 2) = N3.frac (20365988602624550308809) (1543113218982612950518729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082F03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G012082F03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G012082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G012082F03LogH5_exact : hsum (q11EdgeS005G012082F03LogY ^ 2) 5 1 = q11EdgeS005G012082F03LogH5 := by
  have hBridge1 : q11EdgeS005G012082F03LogY = N3.frac (142709455197) (1242221082973) := by simp only [q11EdgeS005G012082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1242221082973 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1242221082973 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1543113218982612950518729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (142709455197 : Int) * (142709455197 : Int) * (1543113218982612950518729 : Int) = (20365988602624550308809 : Int) * 1242221082973 * 1242221082973 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082F03LogY * q11EdgeS005G012082F03LogY) = N3.frac (20365988602624550308809) (1543113218982612950518729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082F03LogY ^ 2) = (q11EdgeS005G012082F03LogY * q11EdgeS005G012082F03LogY) := pow_two q11EdgeS005G012082F03LogY
  have hBridge8 : (q11EdgeS005G012082F03LogY ^ 2) = N3.frac (20365988602624550308809) (1543113218982612950518729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082F03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G012082F03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G012082F03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G012082F03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1543113218982612950518729 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (20365988602624550308809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1543113218982612950518729 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G012082F03LogY ^ 2) * q11EdgeS005G012082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G012082F03LogY ^ 2) * q11EdgeS005G012082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G012082F03LogY ^ 2) * q11EdgeS005G012082F03LogH6)) = q11EdgeS005G012082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G012082F03LogY ^ 2) 5 0 q11EdgeS005G012082F03LogH6 q11EdgeS005G012082F03LogH5 q11EdgeS005G012082F03LogH6_exact hBridge32
theorem q11EdgeS005G012082F03LogH4_exact : hsum (q11EdgeS005G012082F03LogY ^ 2) 4 2 = q11EdgeS005G012082F03LogH4 := by
  have hBridge1 : q11EdgeS005G012082F03LogY = N3.frac (142709455197) (1242221082973) := by simp only [q11EdgeS005G012082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1242221082973 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1242221082973 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1543113218982612950518729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (142709455197 : Int) * (142709455197 : Int) * (1543113218982612950518729 : Int) = (20365988602624550308809 : Int) * 1242221082973 * 1242221082973 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082F03LogY * q11EdgeS005G012082F03LogY) = N3.frac (20365988602624550308809) (1543113218982612950518729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082F03LogY ^ 2) = (q11EdgeS005G012082F03LogY * q11EdgeS005G012082F03LogY) := pow_two q11EdgeS005G012082F03LogY
  have hBridge8 : (q11EdgeS005G012082F03LogY ^ 2) = N3.frac (20365988602624550308809) (1543113218982612950518729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082F03LogH4 = N3.frac (17157539306232363408485300) (152768208679278682101354171) := by simp only [q11EdgeS005G012082F03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G012082F03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G012082F03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1543113218982612950518729 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (16974245408808742455706019 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (20365988602624550308809 : Int) * (1 : Int) * (16974245408808742455706019 : Int) = (20365988602624550308809 : Int) * 1543113218982612950518729 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G012082F03LogY ^ 2) * q11EdgeS005G012082F03LogH5) = N3.frac (20365988602624550308809) (16974245408808742455706019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (16974245408808742455706019 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (152768208679278682101354171 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 16974245408808742455706019 + (20365988602624550308809 : Int) * 9) * (152768208679278682101354171 : Int) = (17157539306232363408485300 : Int) * 9 * 16974245408808742455706019 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G012082F03LogY ^ 2) * q11EdgeS005G012082F03LogH5)) = N3.frac (17157539306232363408485300) (152768208679278682101354171) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (152768208679278682101354171 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (152768208679278682101354171 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (17157539306232363408485300 : Int) * 152768208679278682101354171 = (17157539306232363408485300 : Int) * 152768208679278682101354171 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G012082F03LogY ^ 2) * q11EdgeS005G012082F03LogH5)) = q11EdgeS005G012082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G012082F03LogY ^ 2) 4 1 q11EdgeS005G012082F03LogH5 q11EdgeS005G012082F03LogH4 q11EdgeS005G012082F03LogH5_exact hBridge32
theorem q11EdgeS005G012082F03LogH3_exact : hsum (q11EdgeS005G012082F03LogY ^ 2) 3 3 = q11EdgeS005G012082F03LogH3 := by
  have hBridge1 : q11EdgeS005G012082F03LogY = N3.frac (142709455197) (1242221082973) := by simp only [q11EdgeS005G012082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1242221082973 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1242221082973 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1543113218982612950518729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (142709455197 : Int) * (142709455197 : Int) * (1543113218982612950518729 : Int) = (20365988602624550308809 : Int) * 1242221082973 * 1242221082973 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082F03LogY * q11EdgeS005G012082F03LogY) = N3.frac (20365988602624550308809) (1543113218982612950518729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082F03LogY ^ 2) = (q11EdgeS005G012082F03LogY * q11EdgeS005G012082F03LogY) := pow_two q11EdgeS005G012082F03LogY
  have hBridge8 : (q11EdgeS005G012082F03LogY ^ 2) = N3.frac (20365988602624550308809) (1543113218982612950518729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082F03LogH3 = N3.frac (26464961555889772740279607895304117832261039646951) (183352277308113882369353996385416394793563842708957) := by simp only [q11EdgeS005G012082F03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G012082F03LogH4 = N3.frac (17157539306232363408485300) (152768208679278682101354171) := by simp only [q11EdgeS005G012082F03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1543113218982612950518729 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (152768208679278682101354171 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (26193182472587697481336285197916627827651977529851 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (20365988602624550308809 : Int) * (17157539306232363408485300 : Int) * (26193182472587697481336285197916627827651977529851 : Int) = (38825583328867894134760385341070000658437445300 : Int) * 1543113218982612950518729 * 152768208679278682101354171 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G012082F03LogY ^ 2) * q11EdgeS005G012082F03LogH4) = N3.frac (38825583328867894134760385341070000658437445300) (26193182472587697481336285197916627827651977529851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (26193182472587697481336285197916627827651977529851 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (183352277308113882369353996385416394793563842708957 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 26193182472587697481336285197916627827651977529851 + (38825583328867894134760385341070000658437445300 : Int) * 7) * (183352277308113882369353996385416394793563842708957 : Int) = (26464961555889772740279607895304117832261039646951 : Int) * 7 * 26193182472587697481336285197916627827651977529851 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G012082F03LogY ^ 2) * q11EdgeS005G012082F03LogH4)) = N3.frac (26464961555889772740279607895304117832261039646951) (183352277308113882369353996385416394793563842708957) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (183352277308113882369353996385416394793563842708957 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (183352277308113882369353996385416394793563842708957 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (26464961555889772740279607895304117832261039646951 : Int) * 183352277308113882369353996385416394793563842708957 = (26464961555889772740279607895304117832261039646951 : Int) * 183352277308113882369353996385416394793563842708957 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G012082F03LogY ^ 2) * q11EdgeS005G012082F03LogH4)) = q11EdgeS005G012082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G012082F03LogY ^ 2) 3 2 q11EdgeS005G012082F03LogH4 q11EdgeS005G012082F03LogH3 q11EdgeS005G012082F03LogH4_exact hBridge32
theorem q11EdgeS005G012082F03LogH2_exact : hsum (q11EdgeS005G012082F03LogY ^ 2) 2 4 = q11EdgeS005G012082F03LogH2 := by
  have hBridge1 : q11EdgeS005G012082F03LogY = N3.frac (142709455197) (1242221082973) := by simp only [q11EdgeS005G012082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1242221082973 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1242221082973 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1543113218982612950518729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (142709455197 : Int) * (142709455197 : Int) * (1543113218982612950518729 : Int) = (20365988602624550308809 : Int) * 1242221082973 * 1242221082973 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082F03LogY * q11EdgeS005G012082F03LogY) = N3.frac (20365988602624550308809) (1543113218982612950518729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082F03LogY ^ 2) = (q11EdgeS005G012082F03LogY * q11EdgeS005G012082F03LogY) := pow_two q11EdgeS005G012082F03LogY
  have hBridge8 : (q11EdgeS005G012082F03LogY ^ 2) = N3.frac (20365988602624550308809) (1543113218982612950518729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082F03LogH2 = N3.frac (285628248371797052711047564646957283971788271381901453876214330954651012448) (1414666614223581563617506471450623936549953584342717716230404038788622778265) := by simp only [q11EdgeS005G012082F03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G012082F03LogH3 = N3.frac (26464961555889772740279607895304117832261039646951) (183352277308113882369353996385416394793563842708957) := by simp only [q11EdgeS005G012082F03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1543113218982612950518729 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (183352277308113882369353996385416394793563842708957 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (282933322844716312723501294290124787309990716868543543246080807757724555653 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (20365988602624550308809 : Int) * (26464961555889772740279607895304117832261039646951 : Int) * (282933322844716312723501294290124787309990716868543543246080807757724555653 : Int) = (538985105416147997509254071366499332359510902671582126026704639385291359 : Int) * 1543113218982612950518729 * 183352277308113882369353996385416394793563842708957 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G012082F03LogY ^ 2) * q11EdgeS005G012082F03LogH3) = N3.frac (538985105416147997509254071366499332359510902671582126026704639385291359) (282933322844716312723501294290124787309990716868543543246080807757724555653) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (282933322844716312723501294290124787309990716868543543246080807757724555653 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1414666614223581563617506471450623936549953584342717716230404038788622778265 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 282933322844716312723501294290124787309990716868543543246080807757724555653 + (538985105416147997509254071366499332359510902671582126026704639385291359 : Int) * 5) * (1414666614223581563617506471450623936549953584342717716230404038788622778265 : Int) = (285628248371797052711047564646957283971788271381901453876214330954651012448 : Int) * 5 * 282933322844716312723501294290124787309990716868543543246080807757724555653 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G012082F03LogY ^ 2) * q11EdgeS005G012082F03LogH3)) = N3.frac (285628248371797052711047564646957283971788271381901453876214330954651012448) (1414666614223581563617506471450623936549953584342717716230404038788622778265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1414666614223581563617506471450623936549953584342717716230404038788622778265 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1414666614223581563617506471450623936549953584342717716230404038788622778265 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (285628248371797052711047564646957283971788271381901453876214330954651012448 : Int) * 1414666614223581563617506471450623936549953584342717716230404038788622778265 = (285628248371797052711047564646957283971788271381901453876214330954651012448 : Int) * 1414666614223581563617506471450623936549953584342717716230404038788622778265 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G012082F03LogY ^ 2) * q11EdgeS005G012082F03LogH3)) = q11EdgeS005G012082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G012082F03LogY ^ 2) 2 3 q11EdgeS005G012082F03LogH3 q11EdgeS005G012082F03LogH2 q11EdgeS005G012082F03LogH3_exact hBridge32
theorem q11EdgeS005G012082F03LogH1_exact : hsum (q11EdgeS005G012082F03LogY ^ 2) 1 5 = q11EdgeS005G012082F03LogH1 := by
  have hBridge1 : q11EdgeS005G012082F03LogY = N3.frac (142709455197) (1242221082973) := by simp only [q11EdgeS005G012082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1242221082973 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1242221082973 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1543113218982612950518729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (142709455197 : Int) * (142709455197 : Int) * (1543113218982612950518729 : Int) = (20365988602624550308809 : Int) * 1242221082973 * 1242221082973 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082F03LogY * q11EdgeS005G012082F03LogY) = N3.frac (20365988602624550308809) (1543113218982612950518729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082F03LogY ^ 2) = (q11EdgeS005G012082F03LogY * q11EdgeS005G012082F03LogY) := pow_two q11EdgeS005G012082F03LogY
  have hBridge8 : (q11EdgeS005G012082F03LogY ^ 2) = N3.frac (20365988602624550308809) (1543113218982612950518729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082F03LogH1 = N3.frac (2200442057814568153055342872722782630326849958710662668023599366650212749711672898200836705605788481) (6548972258585355761765568510652177131922081720046396903443806434250726982875266753984853110689875555) := by simp only [q11EdgeS005G012082F03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G012082F03LogH2 = N3.frac (285628248371797052711047564646957283971788271381901453876214330954651012448) (1414666614223581563617506471450623936549953584342717716230404038788622778265) := by simp only [q11EdgeS005G012082F03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1543113218982612950518729 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1414666614223581563617506471450623936549953584342717716230404038788622778265 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2182990752861785253921856170217392377307360573348798967814602144750242327625088917994951036896625185 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (20365988602624550308809 : Int) * (285628248371797052711047564646957283971788271381901453876214330954651012448 : Int) * (2182990752861785253921856170217392377307360573348798967814602144750242327625088917994951036896625185 : Int) = (5817101650927633044495567501796751006496461787287900069665740633323474028861326735295222903054432 : Int) * 1543113218982612950518729 * 1414666614223581563617506471450623936549953584342717716230404038788622778265 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G012082F03LogY ^ 2) * q11EdgeS005G012082F03LogH2) = N3.frac (5817101650927633044495567501796751006496461787287900069665740633323474028861326735295222903054432) (2182990752861785253921856170217392377307360573348798967814602144750242327625088917994951036896625185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2182990752861785253921856170217392377307360573348798967814602144750242327625088917994951036896625185 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (6548972258585355761765568510652177131922081720046396903443806434250726982875266753984853110689875555 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2182990752861785253921856170217392377307360573348798967814602144750242327625088917994951036896625185 + (5817101650927633044495567501796751006496461787287900069665740633323474028861326735295222903054432 : Int) * 3) * (6548972258585355761765568510652177131922081720046396903443806434250726982875266753984853110689875555 : Int) = (2200442057814568153055342872722782630326849958710662668023599366650212749711672898200836705605788481 : Int) * 3 * 2182990752861785253921856170217392377307360573348798967814602144750242327625088917994951036896625185 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G012082F03LogY ^ 2) * q11EdgeS005G012082F03LogH2)) = N3.frac (2200442057814568153055342872722782630326849958710662668023599366650212749711672898200836705605788481) (6548972258585355761765568510652177131922081720046396903443806434250726982875266753984853110689875555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6548972258585355761765568510652177131922081720046396903443806434250726982875266753984853110689875555 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (6548972258585355761765568510652177131922081720046396903443806434250726982875266753984853110689875555 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2200442057814568153055342872722782630326849958710662668023599366650212749711672898200836705605788481 : Int) * 6548972258585355761765568510652177131922081720046396903443806434250726982875266753984853110689875555 = (2200442057814568153055342872722782630326849958710662668023599366650212749711672898200836705605788481 : Int) * 6548972258585355761765568510652177131922081720046396903443806434250726982875266753984853110689875555 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G012082F03LogY ^ 2) * q11EdgeS005G012082F03LogH2)) = q11EdgeS005G012082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G012082F03LogY ^ 2) 1 4 q11EdgeS005G012082F03LogH2 q11EdgeS005G012082F03LogH1 q11EdgeS005G012082F03LogH2_exact hBridge32
theorem q11EdgeS005G012082F03LogH0_exact : hsum (q11EdgeS005G012082F03LogY ^ 2) 0 6 = q11EdgeS005G012082F03LogH0 := by
  have hBridge1 : q11EdgeS005G012082F03LogY = N3.frac (142709455197) (1242221082973) := by simp only [q11EdgeS005G012082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1242221082973 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1242221082973 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1543113218982612950518729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (142709455197 : Int) * (142709455197 : Int) * (1543113218982612950518729 : Int) = (20365988602624550308809 : Int) * 1242221082973 * 1242221082973 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082F03LogY * q11EdgeS005G012082F03LogY) = N3.frac (20365988602624550308809) (1543113218982612950518729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082F03LogY ^ 2) = (q11EdgeS005G012082F03LogY * q11EdgeS005G012082F03LogY) := pow_two q11EdgeS005G012082F03LogY
  have hBridge8 : (q11EdgeS005G012082F03LogY ^ 2) = N3.frac (20365988602624550308809) (1543113218982612950518729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082F03LogH0 = N3.frac (3383539946947889539296056857685452547764404809543481885820744547828161256971439339229973410717121044143102394821904063932908) (3368601887657827137028922956221211274790075943920786571839693718549158650766224640490030570387949695378350004495495235589865) := by simp only [q11EdgeS005G012082F03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G012082F03LogH1 = N3.frac (2200442057814568153055342872722782630326849958710662668023599366650212749711672898200836705605788481) (6548972258585355761765568510652177131922081720046396903443806434250726982875266753984853110689875555) := by simp only [q11EdgeS005G012082F03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1543113218982612950518729 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (6548972258585355761765568510652177131922081720046396903443806434250726982875266753984853110689875555 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3368601887657827137028922956221211274790075943920786571839693718549158650766224640490030570387949695378350004495495235589865 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (20365988602624550308809 : Int) * (2200442057814568153055342872722782630326849958710662668023599366650212749711672898200836705605788481 : Int) * (3368601887657827137028922956221211274790075943920786571839693718549158650766224640490030570387949695378350004495495235589865 : Int) = (14938059290062402267133901464241272974328865622695313981050829279002606205214698739942840329171348764752390326408828343043 : Int) * 1543113218982612950518729 * 6548972258585355761765568510652177131922081720046396903443806434250726982875266753984853110689875555 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G012082F03LogY ^ 2) * q11EdgeS005G012082F03LogH1) = N3.frac (14938059290062402267133901464241272974328865622695313981050829279002606205214698739942840329171348764752390326408828343043) (3368601887657827137028922956221211274790075943920786571839693718549158650766224640490030570387949695378350004495495235589865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3368601887657827137028922956221211274790075943920786571839693718549158650766224640490030570387949695378350004495495235589865 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3368601887657827137028922956221211274790075943920786571839693718549158650766224640490030570387949695378350004495495235589865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3368601887657827137028922956221211274790075943920786571839693718549158650766224640490030570387949695378350004495495235589865 + (14938059290062402267133901464241272974328865622695313981050829279002606205214698739942840329171348764752390326408828343043 : Int) * 1) * (3368601887657827137028922956221211274790075943920786571839693718549158650766224640490030570387949695378350004495495235589865 : Int) = (3383539946947889539296056857685452547764404809543481885820744547828161256971439339229973410717121044143102394821904063932908 : Int) * 1 * 3368601887657827137028922956221211274790075943920786571839693718549158650766224640490030570387949695378350004495495235589865 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G012082F03LogY ^ 2) * q11EdgeS005G012082F03LogH1)) = N3.frac (3383539946947889539296056857685452547764404809543481885820744547828161256971439339229973410717121044143102394821904063932908) (3368601887657827137028922956221211274790075943920786571839693718549158650766224640490030570387949695378350004495495235589865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3368601887657827137028922956221211274790075943920786571839693718549158650766224640490030570387949695378350004495495235589865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3368601887657827137028922956221211274790075943920786571839693718549158650766224640490030570387949695378350004495495235589865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3383539946947889539296056857685452547764404809543481885820744547828161256971439339229973410717121044143102394821904063932908 : Int) * 3368601887657827137028922956221211274790075943920786571839693718549158650766224640490030570387949695378350004495495235589865 = (3383539946947889539296056857685452547764404809543481885820744547828161256971439339229973410717121044143102394821904063932908 : Int) * 3368601887657827137028922956221211274790075943920786571839693718549158650766224640490030570387949695378350004495495235589865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G012082F03LogY ^ 2) * q11EdgeS005G012082F03LogH1)) = q11EdgeS005G012082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G012082F03LogY ^ 2) 0 5 q11EdgeS005G012082F03LogH1 q11EdgeS005G012082F03LogH0 q11EdgeS005G012082F03LogH1_exact hBridge32
theorem q11EdgeS005G012082F03LogP0_exact : (q11EdgeS005G012082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G012082F03LogP0 := by
  have hBridge1 : q11EdgeS005G012082F03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G012082F03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G012082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G012082F03LogP1_exact : (q11EdgeS005G012082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G012082F03LogP1 := by
  have hBridge1 : q11EdgeS005G012082F03LogP1 = N3.frac (20365988602624550308809) (1543113218982612950518729) := by simp only [q11EdgeS005G012082F03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082F03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G012082F03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082F03LogY = N3.frac (142709455197) (1242221082973) := by simp only [q11EdgeS005G012082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1242221082973 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1242221082973 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1543113218982612950518729 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (142709455197 : Int) * (142709455197 : Int) * (1543113218982612950518729 : Int) = (20365988602624550308809 : Int) * 1242221082973 * 1242221082973 := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082F03LogY * q11EdgeS005G012082F03LogY) = N3.frac (20365988602624550308809) (1543113218982612950518729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082F03LogY ^ 2) = (q11EdgeS005G012082F03LogY * q11EdgeS005G012082F03LogY) := pow_two q11EdgeS005G012082F03LogY
  have hBridge10 : (q11EdgeS005G012082F03LogY ^ 2) = N3.frac (20365988602624550308809) (1543113218982612950518729) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1543113218982612950518729 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1543113218982612950518729 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (20365988602624550308809 : Int) * (1543113218982612950518729 : Int) = (20365988602624550308809 : Int) * 1 * 1543113218982612950518729 := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082F03LogP0 * (q11EdgeS005G012082F03LogY ^ 2)) = N3.frac (20365988602624550308809) (1543113218982612950518729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1543113218982612950518729 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1543113218982612950518729 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (20365988602624550308809 : Int) * 1543113218982612950518729 = (20365988602624550308809 : Int) * 1543113218982612950518729 := by decide +kernel
  have hBridge19 : (q11EdgeS005G012082F03LogP0 * (q11EdgeS005G012082F03LogY ^ 2)) = q11EdgeS005G012082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082F03LogY ^ 2) 0 q11EdgeS005G012082F03LogP0 q11EdgeS005G012082F03LogP1 q11EdgeS005G012082F03LogP0_exact hBridge19
theorem q11EdgeS005G012082F03LogP2_exact : (q11EdgeS005G012082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G012082F03LogP2 := by
  have hBridge1 : q11EdgeS005G012082F03LogP2 = N3.frac (414773491762233083345549411478269417262998481) (2381198406598881589212389563446966166150179775441) := by simp only [q11EdgeS005G012082F03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082F03LogP1 = N3.frac (20365988602624550308809) (1543113218982612950518729) := by simp only [q11EdgeS005G012082F03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082F03LogY = N3.frac (142709455197) (1242221082973) := by simp only [q11EdgeS005G012082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1242221082973 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1242221082973 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1543113218982612950518729 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (142709455197 : Int) * (142709455197 : Int) * (1543113218982612950518729 : Int) = (20365988602624550308809 : Int) * 1242221082973 * 1242221082973 := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082F03LogY * q11EdgeS005G012082F03LogY) = N3.frac (20365988602624550308809) (1543113218982612950518729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082F03LogY ^ 2) = (q11EdgeS005G012082F03LogY * q11EdgeS005G012082F03LogY) := pow_two q11EdgeS005G012082F03LogY
  have hBridge10 : (q11EdgeS005G012082F03LogY ^ 2) = N3.frac (20365988602624550308809) (1543113218982612950518729) := hBridge9.trans hBridge8
  have hInt11 : (1543113218982612950518729 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1543113218982612950518729 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2381198406598881589212389563446966166150179775441 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (20365988602624550308809 : Int) * (20365988602624550308809 : Int) * (2381198406598881589212389563446966166150179775441 : Int) = (414773491762233083345549411478269417262998481 : Int) * 1543113218982612950518729 * 1543113218982612950518729 := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082F03LogP1 * (q11EdgeS005G012082F03LogY ^ 2)) = N3.frac (414773491762233083345549411478269417262998481) (2381198406598881589212389563446966166150179775441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2381198406598881589212389563446966166150179775441 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2381198406598881589212389563446966166150179775441 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (414773491762233083345549411478269417262998481 : Int) * 2381198406598881589212389563446966166150179775441 = (414773491762233083345549411478269417262998481 : Int) * 2381198406598881589212389563446966166150179775441 := by decide +kernel
  have hBridge19 : (q11EdgeS005G012082F03LogP1 * (q11EdgeS005G012082F03LogY ^ 2)) = q11EdgeS005G012082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082F03LogY ^ 2) 1 q11EdgeS005G012082F03LogP1 q11EdgeS005G012082F03LogP2 q11EdgeS005G012082F03LogP1_exact hBridge19
theorem q11EdgeS005G012082F03LogP3_exact : (q11EdgeS005G012082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G012082F03LogP3 := by
  have hBridge1 : q11EdgeS005G012082F03LogP3 = N3.frac (8447272205900426781848665231401142042457930474133819738877847919129) (3674458738243068996409107718053568666363515803487578483715335165684734489) := by simp only [q11EdgeS005G012082F03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082F03LogP2 = N3.frac (414773491762233083345549411478269417262998481) (2381198406598881589212389563446966166150179775441) := by simp only [q11EdgeS005G012082F03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082F03LogY = N3.frac (142709455197) (1242221082973) := by simp only [q11EdgeS005G012082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1242221082973 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1242221082973 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1543113218982612950518729 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (142709455197 : Int) * (142709455197 : Int) * (1543113218982612950518729 : Int) = (20365988602624550308809 : Int) * 1242221082973 * 1242221082973 := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082F03LogY * q11EdgeS005G012082F03LogY) = N3.frac (20365988602624550308809) (1543113218982612950518729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082F03LogY ^ 2) = (q11EdgeS005G012082F03LogY * q11EdgeS005G012082F03LogY) := pow_two q11EdgeS005G012082F03LogY
  have hBridge10 : (q11EdgeS005G012082F03LogY ^ 2) = N3.frac (20365988602624550308809) (1543113218982612950518729) := hBridge9.trans hBridge8
  have hInt11 : (2381198406598881589212389563446966166150179775441 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1543113218982612950518729 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3674458738243068996409107718053568666363515803487578483715335165684734489 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (414773491762233083345549411478269417262998481 : Int) * (20365988602624550308809 : Int) * (3674458738243068996409107718053568666363515803487578483715335165684734489 : Int) = (8447272205900426781848665231401142042457930474133819738877847919129 : Int) * 2381198406598881589212389563446966166150179775441 * 1543113218982612950518729 := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082F03LogP2 * (q11EdgeS005G012082F03LogY ^ 2)) = N3.frac (8447272205900426781848665231401142042457930474133819738877847919129) (3674458738243068996409107718053568666363515803487578483715335165684734489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3674458738243068996409107718053568666363515803487578483715335165684734489 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3674458738243068996409107718053568666363515803487578483715335165684734489 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8447272205900426781848665231401142042457930474133819738877847919129 : Int) * 3674458738243068996409107718053568666363515803487578483715335165684734489 = (8447272205900426781848665231401142042457930474133819738877847919129 : Int) * 3674458738243068996409107718053568666363515803487578483715335165684734489 := by decide +kernel
  have hBridge19 : (q11EdgeS005G012082F03LogP2 * (q11EdgeS005G012082F03LogY ^ 2)) = q11EdgeS005G012082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082F03LogY ^ 2) 2 q11EdgeS005G012082F03LogP2 q11EdgeS005G012082F03LogP3 q11EdgeS005G012082F03LogP2_exact hBridge19
theorem q11EdgeS005G012082F03LogP4_exact : (q11EdgeS005G012082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G012082F03LogP4 := by
  have hBridge1 : q11EdgeS005G012082F03LogP4 = N3.frac (172037049468635235450854250770137829272657256807090202091720195895977531428679355008307361) (5670105851589052607589236805759460720278858632074802513804161414935694357467763423363509186744481) := by simp only [q11EdgeS005G012082F03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082F03LogP3 = N3.frac (8447272205900426781848665231401142042457930474133819738877847919129) (3674458738243068996409107718053568666363515803487578483715335165684734489) := by simp only [q11EdgeS005G012082F03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082F03LogY = N3.frac (142709455197) (1242221082973) := by simp only [q11EdgeS005G012082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1242221082973 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1242221082973 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1543113218982612950518729 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (142709455197 : Int) * (142709455197 : Int) * (1543113218982612950518729 : Int) = (20365988602624550308809 : Int) * 1242221082973 * 1242221082973 := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082F03LogY * q11EdgeS005G012082F03LogY) = N3.frac (20365988602624550308809) (1543113218982612950518729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082F03LogY ^ 2) = (q11EdgeS005G012082F03LogY * q11EdgeS005G012082F03LogY) := pow_two q11EdgeS005G012082F03LogY
  have hBridge10 : (q11EdgeS005G012082F03LogY ^ 2) = N3.frac (20365988602624550308809) (1543113218982612950518729) := hBridge9.trans hBridge8
  have hInt11 : (3674458738243068996409107718053568666363515803487578483715335165684734489 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1543113218982612950518729 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5670105851589052607589236805759460720278858632074802513804161414935694357467763423363509186744481 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8447272205900426781848665231401142042457930474133819738877847919129 : Int) * (20365988602624550308809 : Int) * (5670105851589052607589236805759460720278858632074802513804161414935694357467763423363509186744481 : Int) = (172037049468635235450854250770137829272657256807090202091720195895977531428679355008307361 : Int) * 3674458738243068996409107718053568666363515803487578483715335165684734489 * 1543113218982612950518729 := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082F03LogP3 * (q11EdgeS005G012082F03LogY ^ 2)) = N3.frac (172037049468635235450854250770137829272657256807090202091720195895977531428679355008307361) (5670105851589052607589236805759460720278858632074802513804161414935694357467763423363509186744481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5670105851589052607589236805759460720278858632074802513804161414935694357467763423363509186744481 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5670105851589052607589236805759460720278858632074802513804161414935694357467763423363509186744481 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (172037049468635235450854250770137829272657256807090202091720195895977531428679355008307361 : Int) * 5670105851589052607589236805759460720278858632074802513804161414935694357467763423363509186744481 = (172037049468635235450854250770137829272657256807090202091720195895977531428679355008307361 : Int) * 5670105851589052607589236805759460720278858632074802513804161414935694357467763423363509186744481 := by decide +kernel
  have hBridge19 : (q11EdgeS005G012082F03LogP3 * (q11EdgeS005G012082F03LogY ^ 2)) = q11EdgeS005G012082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082F03LogY ^ 2) 3 q11EdgeS005G012082F03LogP3 q11EdgeS005G012082F03LogP4 q11EdgeS005G012082F03LogP3_exact hBridge19
theorem q11EdgeS005G012082F03LogP5_exact : (q11EdgeS005G012082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G012082F03LogP5 := by
  have hBridge1 : q11EdgeS005G012082F03LogP5 = N3.frac (3503704588707381154059909348008486199597299549733516978184733071247787648813435261706606523568180625072937843049) (8749615292617732823451747938236912402052145308885159926856347320906905586405778286987092390618051156826883128559727884649) := by simp only [q11EdgeS005G012082F03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082F03LogP4 = N3.frac (172037049468635235450854250770137829272657256807090202091720195895977531428679355008307361) (5670105851589052607589236805759460720278858632074802513804161414935694357467763423363509186744481) := by simp only [q11EdgeS005G012082F03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082F03LogY = N3.frac (142709455197) (1242221082973) := by simp only [q11EdgeS005G012082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1242221082973 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1242221082973 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1543113218982612950518729 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (142709455197 : Int) * (142709455197 : Int) * (1543113218982612950518729 : Int) = (20365988602624550308809 : Int) * 1242221082973 * 1242221082973 := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082F03LogY * q11EdgeS005G012082F03LogY) = N3.frac (20365988602624550308809) (1543113218982612950518729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082F03LogY ^ 2) = (q11EdgeS005G012082F03LogY * q11EdgeS005G012082F03LogY) := pow_two q11EdgeS005G012082F03LogY
  have hBridge10 : (q11EdgeS005G012082F03LogY ^ 2) = N3.frac (20365988602624550308809) (1543113218982612950518729) := hBridge9.trans hBridge8
  have hInt11 : (5670105851589052607589236805759460720278858632074802513804161414935694357467763423363509186744481 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1543113218982612950518729 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8749615292617732823451747938236912402052145308885159926856347320906905586405778286987092390618051156826883128559727884649 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (172037049468635235450854250770137829272657256807090202091720195895977531428679355008307361 : Int) * (20365988602624550308809 : Int) * (8749615292617732823451747938236912402052145308885159926856347320906905586405778286987092390618051156826883128559727884649 : Int) = (3503704588707381154059909348008486199597299549733516978184733071247787648813435261706606523568180625072937843049 : Int) * 5670105851589052607589236805759460720278858632074802513804161414935694357467763423363509186744481 * 1543113218982612950518729 := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082F03LogP4 * (q11EdgeS005G012082F03LogY ^ 2)) = N3.frac (3503704588707381154059909348008486199597299549733516978184733071247787648813435261706606523568180625072937843049) (8749615292617732823451747938236912402052145308885159926856347320906905586405778286987092390618051156826883128559727884649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8749615292617732823451747938236912402052145308885159926856347320906905586405778286987092390618051156826883128559727884649 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (8749615292617732823451747938236912402052145308885159926856347320906905586405778286987092390618051156826883128559727884649 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3503704588707381154059909348008486199597299549733516978184733071247787648813435261706606523568180625072937843049 : Int) * 8749615292617732823451747938236912402052145308885159926856347320906905586405778286987092390618051156826883128559727884649 = (3503704588707381154059909348008486199597299549733516978184733071247787648813435261706606523568180625072937843049 : Int) * 8749615292617732823451747938236912402052145308885159926856347320906905586405778286987092390618051156826883128559727884649 := by decide +kernel
  have hBridge19 : (q11EdgeS005G012082F03LogP4 * (q11EdgeS005G012082F03LogY ^ 2)) = q11EdgeS005G012082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082F03LogY ^ 2) 4 q11EdgeS005G012082F03LogP4 q11EdgeS005G012082F03LogP5 q11EdgeS005G012082F03LogP4_exact hBridge19
theorem q11EdgeS005G012082F03LogP6_exact : (q11EdgeS005G012082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G012082F03LogP6 := by
  have hBridge1 : q11EdgeS005G012082F03LogP6 = N3.frac (71356407720577862279706425040599864527658145524963647160312301061827816729347842139406122562215401816762648676145992905523115324118641) (13501647019050846639643755491785682297138487801923123016372358228973123548779994949283559590902950360398037312575196730074006916808872690426091121) := by simp only [q11EdgeS005G012082F03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082F03LogP5 = N3.frac (3503704588707381154059909348008486199597299549733516978184733071247787648813435261706606523568180625072937843049) (8749615292617732823451747938236912402052145308885159926856347320906905586405778286987092390618051156826883128559727884649) := by simp only [q11EdgeS005G012082F03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082F03LogY = N3.frac (142709455197) (1242221082973) := by simp only [q11EdgeS005G012082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1242221082973 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1242221082973 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1543113218982612950518729 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (142709455197 : Int) * (142709455197 : Int) * (1543113218982612950518729 : Int) = (20365988602624550308809 : Int) * 1242221082973 * 1242221082973 := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082F03LogY * q11EdgeS005G012082F03LogY) = N3.frac (20365988602624550308809) (1543113218982612950518729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082F03LogY ^ 2) = (q11EdgeS005G012082F03LogY * q11EdgeS005G012082F03LogY) := pow_two q11EdgeS005G012082F03LogY
  have hBridge10 : (q11EdgeS005G012082F03LogY ^ 2) = N3.frac (20365988602624550308809) (1543113218982612950518729) := hBridge9.trans hBridge8
  have hInt11 : (8749615292617732823451747938236912402052145308885159926856347320906905586405778286987092390618051156826883128559727884649 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1543113218982612950518729 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (13501647019050846639643755491785682297138487801923123016372358228973123548779994949283559590902950360398037312575196730074006916808872690426091121 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3503704588707381154059909348008486199597299549733516978184733071247787648813435261706606523568180625072937843049 : Int) * (20365988602624550308809 : Int) * (13501647019050846639643755491785682297138487801923123016372358228973123548779994949283559590902950360398037312575196730074006916808872690426091121 : Int) = (71356407720577862279706425040599864527658145524963647160312301061827816729347842139406122562215401816762648676145992905523115324118641 : Int) * 8749615292617732823451747938236912402052145308885159926856347320906905586405778286987092390618051156826883128559727884649 * 1543113218982612950518729 := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082F03LogP5 * (q11EdgeS005G012082F03LogY ^ 2)) = N3.frac (71356407720577862279706425040599864527658145524963647160312301061827816729347842139406122562215401816762648676145992905523115324118641) (13501647019050846639643755491785682297138487801923123016372358228973123548779994949283559590902950360398037312575196730074006916808872690426091121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13501647019050846639643755491785682297138487801923123016372358228973123548779994949283559590902950360398037312575196730074006916808872690426091121 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (13501647019050846639643755491785682297138487801923123016372358228973123548779994949283559590902950360398037312575196730074006916808872690426091121 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (71356407720577862279706425040599864527658145524963647160312301061827816729347842139406122562215401816762648676145992905523115324118641 : Int) * 13501647019050846639643755491785682297138487801923123016372358228973123548779994949283559590902950360398037312575196730074006916808872690426091121 = (71356407720577862279706425040599864527658145524963647160312301061827816729347842139406122562215401816762648676145992905523115324118641 : Int) * 13501647019050846639643755491785682297138487801923123016372358228973123548779994949283559590902950360398037312575196730074006916808872690426091121 := by decide +kernel
  have hBridge19 : (q11EdgeS005G012082F03LogP5 * (q11EdgeS005G012082F03LogY ^ 2)) = q11EdgeS005G012082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082F03LogY ^ 2) 5 q11EdgeS005G012082F03LogP5 q11EdgeS005G012082F03LogP6 q11EdgeS005G012082F03LogP5_exact hBridge19
def q11EdgeS005G012082F03LogPositive : QI := ⟨((103195096799 : Rat) / 34359738368), ((3302243097573 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G012082F03LogPositive_exact : logPos q11EdgeS005G012082F03LogArgument q11EdgeS005G012082F03LogK = q11EdgeS005G012082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G012082F03LogArgument q11EdgeS005G012082F03LogK q11EdgeS005G012082F03LogDown q11EdgeS005G012082F03LogUp q11EdgeS005G012082F03LogY q11EdgeS005G012082F03LogH0 q11EdgeS005G012082F03LogP6 q11EdgeS005G012082F03LogPositive
    q11EdgeS005G012082F03LogDown_exact q11EdgeS005G012082F03LogUp_exact q11EdgeS005G012082F03LogY_exact q11EdgeS005G012082F03LogH0_exact q11EdgeS005G012082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G012082F03LogDown = N3.frac (692465269085) (549755813888) := by simp only [q11EdgeS005G012082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G012082F03LogUp = N3.frac (1384930538171) (1099511627776) := by simp only [q11EdgeS005G012082F03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G012082F03LogY = N3.frac (142709455197) (1242221082973) := by simp only [q11EdgeS005G012082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G012082F03LogH0 = N3.frac (3383539946947889539296056857685452547764404809543481885820744547828161256971439339229973410717121044143102394821904063932908) (3368601887657827137028922956221211274790075943920786571839693718549158650766224640490030570387949695378350004495495235589865) := by simp only [q11EdgeS005G012082F03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G012082F03LogP6 = N3.frac (71356407720577862279706425040599864527658145524963647160312301061827816729347842139406122562215401816762648676145992905523115324118641) (13501647019050846639643755491785682297138487801923123016372358228973123548779994949283559590902950360398037312575196730074006916808872690426091121) := by simp only [q11EdgeS005G012082F03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (692465269085 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G012082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (1242221082973 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 1242221082973 ≤ (142709455197 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G012082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1242221082973 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3368601887657827137028922956221211274790075943920786571839693718549158650766224640490030570387949695378350004495495235589865 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4184548284991198108620096744300893737523566032290194710996700396004761317492811069160123360557195775341939395562233510054403872762868645 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (142709455197 : Int) * (3383539946947889539296056857685452547764404809543481885820744547828161256971439339229973410717121044143102394821904063932908 : Int) * (4184548284991198108620096744300893737523566032290194710996700396004761317492811069160123360557195775341939395562233510054403872762868645 : Int) = (482863142466219599101875597050626695483853830678916846207916613621465002556656826290443174936236265289965930470419922806065557839922876 : Int) * 1242221082973 * 3368601887657827137028922956221211274790075943920786571839693718549158650766224640490030570387949695378350004495495235589865 := by decide +kernel
  have hBridge21 : (q11EdgeS005G012082F03LogY * q11EdgeS005G012082F03LogH0) = N3.frac (482863142466219599101875597050626695483853830678916846207916613621465002556656826290443174936236265289965930470419922806065557839922876) (4184548284991198108620096744300893737523566032290194710996700396004761317492811069160123360557195775341939395562233510054403872762868645) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (4184548284991198108620096744300893737523566032290194710996700396004761317492811069160123360557195775341939395562233510054403872762868645 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (4184548284991198108620096744300893737523566032290194710996700396004761317492811069160123360557195775341939395562233510054403872762868645 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (482863142466219599101875597050626695483853830678916846207916613621465002556656826290443174936236265289965930470419922806065557839922876 : Int) * (4184548284991198108620096744300893737523566032290194710996700396004761317492811069160123360557195775341939395562233510054403872762868645 : Int) = (965726284932439198203751194101253390967707661357833692415833227242930005113313652580886349872472530579931860940839845612131115679845752 : Int) * 1 * 4184548284991198108620096744300893737523566032290194710996700396004761317492811069160123360557195775341939395562233510054403872762868645 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G012082F03LogY * q11EdgeS005G012082F03LogH0)) = N3.frac (965726284932439198203751194101253390967707661357833692415833227242930005113313652580886349872472530579931860940839845612131115679845752) (4184548284991198108620096744300893737523566032290194710996700396004761317492811069160123360557195775341939395562233510054403872762868645) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1242221082973 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (13501647019050846639643755491785682297138487801923123016372358228973123548779994949283559590902950360398037312575196730074006916808872690426091121 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (16772030581924519875250803821922826468767086696264492185488373249016901840476014318816493605475843835634510561770823393531061230635810550756383081143799582733 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (142709455197 : Int) * (71356407720577862279706425040599864527658145524963647160312301061827816729347842139406122562215401816762648676145992905523115324118641 : Int) * (16772030581924519875250803821922826468767086696264492185488373249016901840476014318816493605475843835634510561770823393531061230635810550756383081143799582733 : Int) = (10183234070618671331955800346644525272814099686126905649478304604910892338465192952822206675979969730632641614831507937181830880195173331302027277 : Int) * 1242221082973 * 13501647019050846639643755491785682297138487801923123016372358228973123548779994949283559590902950360398037312575196730074006916808872690426091121 := by decide +kernel
  have hBridge31 : (q11EdgeS005G012082F03LogY * q11EdgeS005G012082F03LogP6) = N3.frac (10183234070618671331955800346644525272814099686126905649478304604910892338465192952822206675979969730632641614831507937181830880195173331302027277) (16772030581924519875250803821922826468767086696264492185488373249016901840476014318816493605475843835634510561770823393531061230635810550756383081143799582733) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1242221082973 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1242221082973 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1543113218982612950518729 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (142709455197 : Int) * (142709455197 : Int) * (1543113218982612950518729 : Int) = (20365988602624550308809 : Int) * 1242221082973 * 1242221082973 := by decide +kernel
  have hBridge36 : (q11EdgeS005G012082F03LogY * q11EdgeS005G012082F03LogY) = N3.frac (20365988602624550308809) (1543113218982612950518729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G012082F03LogY ^ 2) = (q11EdgeS005G012082F03LogY * q11EdgeS005G012082F03LogY) := pow_two q11EdgeS005G012082F03LogY
  have hBridge38 : (q11EdgeS005G012082F03LogY ^ 2) = N3.frac (20365988602624550308809) (1543113218982612950518729) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1543113218982612950518729 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1543113218982612950518729 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 1543113218982612950518729 - (20365988602624550308809 : Int) * 1) * (1543113218982612950518729 : Int) = (1522747230379988400209920 : Int) * 1 * 1543113218982612950518729 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G012082F03LogY ^ 2)) = N3.frac (1522747230379988400209920) (1543113218982612950518729) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (16772030581924519875250803821922826468767086696264492185488373249016901840476014318816493605475843835634510561770823393531061230635810550756383081143799582733 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1543113218982612950518729 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (16550673536004356630383016101504242342888295256746046713288629798895089936397328813044730023863108162827235180330843924740157860725484610449843757906751651840 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1522747230379988400209920 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (10183234070618671331955800346644525272814099686126905649478304604910892338465192952822206675979969730632641614831507937181830880195173331302027277 : Int) * 1543113218982612950518729 * (16550673536004356630383016101504242342888295256746046713288629798895089936397328813044730023863108162827235180330843924740157860725484610449843757906751651840 : Int) = (10183234070618671331955800346644525272814099686126905649478304604910892338465192952822206675979969730632641614831507937181830880195173331302027277 : Int) * 16772030581924519875250803821922826468767086696264492185488373249016901840476014318816493605475843835634510561770823393531061230635810550756383081143799582733 * (1522747230379988400209920 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G012082F03LogY * q11EdgeS005G012082F03LogP6) / ((1 : Rat) - (q11EdgeS005G012082F03LogY ^ 2))) = N3.frac (10183234070618671331955800346644525272814099686126905649478304604910892338465192952822206675979969730632641614831507937181830880195173331302027277) (16550673536004356630383016101504242342888295256746046713288629798895089936397328813044730023863108162827235180330843924740157860725484610449843757906751651840) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (16550673536004356630383016101504242342888295256746046713288629798895089936397328813044730023863108162827235180330843924740157860725484610449843757906751651840 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (8275336768002178315191508050752121171444147628373023356644314899447544968198664406522365011931554081413617590165421962370078930362742305224921878953375825920 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (10183234070618671331955800346644525272814099686126905649478304604910892338465192952822206675979969730632641614831507937181830880195173331302027277 : Int) * (8275336768002178315191508050752121171444147628373023356644314899447544968198664406522365011931554081413617590165421962370078930362742305224921878953375825920 : Int) = (10183234070618671331955800346644525272814099686126905649478304604910892338465192952822206675979969730632641614831507937181830880195173331302027277 : Int) * 1 * 16550673536004356630383016101504242342888295256746046713288629798895089936397328813044730023863108162827235180330843924740157860725484610449843757906751651840 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G012082F03LogY * q11EdgeS005G012082F03LogP6) / ((1 : Rat) - (q11EdgeS005G012082F03LogY ^ 2)))) = N3.frac (10183234070618671331955800346644525272814099686126905649478304604910892338465192952822206675979969730632641614831507937181830880195173331302027277) (8275336768002178315191508050752121171444147628373023356644314899447544968198664406522365011931554081413617590165421962370078930362742305224921878953375825920) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge60 : (q11EdgeS005G012082F03LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS005G012082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS005G012082F03LogK : Rat) = N3.frac (4) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (4 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G012082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1384930538171 : Int) * 549755813888 - (692465269085 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge70 : (q11EdgeS005G012082F03LogUp - q11EdgeS005G012082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1384930538170 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (692465269085 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 549755813888 * (1384930538170 : Int) = (1 : Int) * 1099511627776 * (692465269085 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G012082F03LogUp - q11EdgeS005G012082F03LogDown) / q11EdgeS005G012082F03LogDown) = N3.frac (1) (1384930538170) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (4184548284991198108620096744300893737523566032290194710996700396004761317492811069160123360557195775341939395562233510054403872762868645 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (8275336768002178315191508050752121171444147628373023356644314899447544968198664406522365011931554081413617590165421962370078930362742305224921878953375825920 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (127440186227233546053949223981582666040239873476944559692322449451492192510259431860444421183745932853769710888547498220499215527586231500463796935881987719168 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((965726284932439198203751194101253390967707661357833692415833227242930005113313652580886349872472530579931860940839845612131115679845752 : Int) * 8275336768002178315191508050752121171444147628373023356644314899447544968198664406522365011931554081413617590165421962370078930362742305224921878953375825920 - (10183234070618671331955800346644525272814099686126905649478304604910892338465192952822206675979969730632641614831507937181830880195173331302027277 : Int) * 4184548284991198108620096744300893737523566032290194710996700396004761317492811069160123360557195775341939395562233510054403872762868645) * (127440186227233546053949223981582666040239873476944559692322449451492192510259431860444421183745932853769710888547498220499215527586231500463796935881987719168 : Int) = (29411140513563724440519073405140278021776474820329624698152211641909099184464238170118891637103979533416753232961414966067031470515329990716294797753749185131 : Int) * 4184548284991198108620096744300893737523566032290194710996700396004761317492811069160123360557195775341939395562233510054403872762868645 * 8275336768002178315191508050752121171444147628373023356644314899447544968198664406522365011931554081413617590165421962370078930362742305224921878953375825920 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G012082F03LogY * q11EdgeS005G012082F03LogH0)) - ((2 : Rat) * ((q11EdgeS005G012082F03LogY * q11EdgeS005G012082F03LogP6) / ((1 : Rat) - (q11EdgeS005G012082F03LogY ^ 2))))) = N3.frac (29411140513563724440519073405140278021776474820329624698152211641909099184464238170118891637103979533416753232961414966067031470515329990716294797753749185131) (127440186227233546053949223981582666040239873476944559692322449451492192510259431860444421183745932853769710888547498220499215527586231500463796935881987719168) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G012082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (127440186227233546053949223981582666040239873476944559692322449451492192510259431860444421183745932853769710888547498220499215527586231500463796935881987719168 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (60768216241471074130034076681891758937950073946449546667252754903551193480615344934675417510865179468998771137498616323709113849442592382652185886326784000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((29411140513563724440519073405140278021776474820329624698152211641909099184464238170118891637103979533416753232961414966067031470515329990716294797753749185131 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 127440186227233546053949223981582666040239873476944559692322449451492192510259431860444421183745932853769710888547498220499215527586231500463796935881987719168) * (60768216241471074130034076681891758937950073946449546667252754903551193480615344934675417510865179468998771137498616323709113849442592382652185886326784000000000000000000000 : Int) = (182509595683731531654344922322098129282555572842501100289462431890762243469373022980720280684587344093853190542167154326364841834194433593469174450519315435195498026745834087 : Int) * 127440186227233546053949223981582666040239873476944559692322449451492192510259431860444421183745932853769710888547498220499215527586231500463796935881987719168 * 250000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G012082F03LogY * q11EdgeS005G012082F03LogH0)) - ((2 : Rat) * ((q11EdgeS005G012082F03LogY * q11EdgeS005G012082F03LogP6) / ((1 : Rat) - (q11EdgeS005G012082F03LogY ^ 2))))) + ((q11EdgeS005G012082F03LogK : Rat) * L2.lo)) = N3.frac (182509595683731531654344922322098129282555572842501100289462431890762243469373022980720280684587344093853190542167154326364841834194433593469174450519315435195498026745834087) (60768216241471074130034076681891758937950073946449546667252754903551193480615344934675417510865179468998771137498616323709113849442592382652185886326784000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (4184548284991198108620096744300893737523566032290194710996700396004761317492811069160123360557195775341939395562233510054403872762868645 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (8275336768002178315191508050752121171444147628373023356644314899447544968198664406522365011931554081413617590165421962370078930362742305224921878953375825920 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (637200931136167730269746119907913330201199367384722798461612247257460962551297159302222105918729664268848554442737491102496077637931157502318984679409938595840 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((965726284932439198203751194101253390967707661357833692415833227242930005113313652580886349872472530579931860940839845612131115679845752 : Int) * 8275336768002178315191508050752121171444147628373023356644314899447544968198664406522365011931554081413617590165421962370078930362742305224921878953375825920 + (10183234070618671331955800346644525272814099686126905649478304604910892338465192952822206675979969730632641614831507937181830880195173331302027277 : Int) * 4184548284991198108620096744300893737523566032290194710996700396004761317492811069160123360557195775341939395562233510054403872762868645) * (637200931136167730269746119907913330201199367384722798461612247257460962551297159302222105918729664268848554442737491102496077637931157502318984679409938595840 : Int) = (147055702569386840249470642410822583362265630993661494842424601679565154831477468270718097900254517495184681503324501639019209574902651909131530681789258126313 : Int) * 4184548284991198108620096744300893737523566032290194710996700396004761317492811069160123360557195775341939395562233510054403872762868645 * 8275336768002178315191508050752121171444147628373023356644314899447544968198664406522365011931554081413617590165421962370078930362742305224921878953375825920 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G012082F03LogY * q11EdgeS005G012082F03LogH0)) + ((2 : Rat) * ((q11EdgeS005G012082F03LogY * q11EdgeS005G012082F03LogP6) / ((1 : Rat) - (q11EdgeS005G012082F03LogY ^ 2))))) = N3.frac (147055702569386840249470642410822583362265630993661494842424601679565154831477468270718097900254517495184681503324501639019209574902651909131530681789258126313) (637200931136167730269746119907913330201199367384722798461612247257460962551297159302222105918729664268848554442737491102496077637931157502318984679409938595840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (637200931136167730269746119907913330201199367384722798461612247257460962551297159302222105918729664268848554442737491102496077637931157502318984679409938595840 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1384930538170 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (127440186227233546053949223981582666040239873476944559692322449451492192510259431860444421183745932853769710888547498220499215527586231500463796935881987719168 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((147055702569386840249470642410822583362265630993661494842424601679565154831477468270718097900254517495184681503324501639019209574902651909131530681789258126313 : Int) * 1384930538170 + (1 : Int) * 637200931136167730269746119907913330201199367384722798461612247257460962551297159302222105918729664268848554442737491102496077637931157502318984679409938595840) * (127440186227233546053949223981582666040239873476944559692322449451492192510259431860444421183745932853769710888547498220499215527586231500463796935881987719168 : Int) = (29411140513969387239820887309809344173023383673221821780071392611190870325091017232608477160887509062024040414290822851560149373327533015115482538244156054933 : Int) * 637200931136167730269746119907913330201199367384722798461612247257460962551297159302222105918729664268848554442737491102496077637931157502318984679409938595840 * 1384930538170 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G012082F03LogY * q11EdgeS005G012082F03LogH0)) + ((2 : Rat) * ((q11EdgeS005G012082F03LogY * q11EdgeS005G012082F03LogP6) / ((1 : Rat) - (q11EdgeS005G012082F03LogY ^ 2))))) + ((q11EdgeS005G012082F03LogUp - q11EdgeS005G012082F03LogDown) / q11EdgeS005G012082F03LogDown)) = N3.frac (29411140513969387239820887309809344173023383673221821780071392611190870325091017232608477160887509062024040414290822851560149373327533015115482538244156054933) (127440186227233546053949223981582666040239873476944559692322449451492192510259431860444421183745932853769710888547498220499215527586231500463796935881987719168) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G012082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (127440186227233546053949223981582666040239873476944559692322449451492192510259431860444421183745932853769710888547498220499215527586231500463796935881987719168 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (60768216241471074130034076681891758937950073946449546667252754903551193480615344934675417510865179468998771137498616323709113849442592382652185886326784000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((29411140513969387239820887309809344173023383673221821780071392611190870325091017232608477160887509062024040414290822851560149373327533015115482538244156054933 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 127440186227233546053949223981582666040239873476944559692322449451492192510259431860444421183745932853769710888547498220499215527586231500463796935881987719168) * (60768216241471074130034076681891758937950073946449546667252754903551193480615344934675417510865179468998771137498616323709113849442592382652185886326784000000000000000000000 : Int) = (182509595683924966750995796769719474962536187384898851022876195157892880342330285430125738321336882160740600165343915770889700664821108730646252984932057952573282368435672473 : Int) * 127440186227233546053949223981582666040239873476944559692322449451492192510259431860444421183745932853769710888547498220499215527586231500463796935881987719168 * 125000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G012082F03LogY * q11EdgeS005G012082F03LogH0)) + ((2 : Rat) * ((q11EdgeS005G012082F03LogY * q11EdgeS005G012082F03LogP6) / ((1 : Rat) - (q11EdgeS005G012082F03LogY ^ 2))))) + ((q11EdgeS005G012082F03LogUp - q11EdgeS005G012082F03LogDown) / q11EdgeS005G012082F03LogDown)) + ((q11EdgeS005G012082F03LogK : Rat) * L2.hi)) = N3.frac (182509595683924966750995796769719474962536187384898851022876195157892880342330285430125738321336882160740600165343915770889700664821108730646252984932057952573282368435672473) (60768216241471074130034076681891758937950073946449546667252754903551193480615344934675417510865179468998771137498616323709113849442592382652185886326784000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (60768216241471074130034076681891758937950073946449546667252754903551193480615344934675417510865179468998771137498616323709113849442592382652185886326784000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (3302243097568 : Int) * 60768216241471074130034076681891758937950073946449546667252754903551193480615344934675417510865179468998771137498616323709113849442592382652185886326784000000000000000000000 ≤ (182509595683731531654344922322098129282555572842501100289462431890762243469373022980720280684587344093853190542167154326364841834194433593469174450519315435195498026745834087 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (182509595683731531654344922322098129282555572842501100289462431890762243469373022980720280684587344093853190542167154326364841834194433593469174450519315435195498026745834087 : Int) * 1099511627776 < ((3302243097568 : Int)+1) * 60768216241471074130034076681891758937950073946449546667252754903551193480615344934675417510865179468998771137498616323709113849442592382652185886326784000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G012082F03LogY * q11EdgeS005G012082F03LogH0)) - ((2 : Rat) * ((q11EdgeS005G012082F03LogY * q11EdgeS005G012082F03LogP6) / ((1 : Rat) - (q11EdgeS005G012082F03LogY ^ 2))))) + ((q11EdgeS005G012082F03LogK : Rat) * L2.lo))) = N3.frac (3302243097568) 1099511627776 := root129_rdn_cert (3302243097568 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (60768216241471074130034076681891758937950073946449546667252754903551193480615344934675417510865179468998771137498616323709113849442592382652185886326784000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((3302243097573 : Int)-1) * 60768216241471074130034076681891758937950073946449546667252754903551193480615344934675417510865179468998771137498616323709113849442592382652185886326784000000000000000000000 < (182509595683924966750995796769719474962536187384898851022876195157892880342330285430125738321336882160740600165343915770889700664821108730646252984932057952573282368435672473 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (182509595683924966750995796769719474962536187384898851022876195157892880342330285430125738321336882160740600165343915770889700664821108730646252984932057952573282368435672473 : Int) * 1099511627776 ≤ (3302243097573 : Int) * 60768216241471074130034076681891758937950073946449546667252754903551193480615344934675417510865179468998771137498616323709113849442592382652185886326784000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G012082F03LogY * q11EdgeS005G012082F03LogH0)) + ((2 : Rat) * ((q11EdgeS005G012082F03LogY * q11EdgeS005G012082F03LogP6) / ((1 : Rat) - (q11EdgeS005G012082F03LogY ^ 2))))) + ((q11EdgeS005G012082F03LogUp - q11EdgeS005G012082F03LogDown) / q11EdgeS005G012082F03LogDown)) + ((q11EdgeS005G012082F03LogK : Rat) * L2.hi))) = N3.frac (3302243097573) 1099511627776 := root129_rup_cert (3302243097573 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G012082F03LogPositive.lo = N3.frac (103195096799) (34359738368) := by simp only [q11EdgeS005G012082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G012082F03LogPositive.hi = N3.frac (3302243097573) (1099511627776) := by simp only [q11EdgeS005G012082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (3302243097568 : Int) * 34359738368 = (103195096799 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G012082F03LogY * q11EdgeS005G012082F03LogH0)) - ((2 : Rat) * ((q11EdgeS005G012082F03LogY * q11EdgeS005G012082F03LogP6) / ((1 : Rat) - (q11EdgeS005G012082F03LogY ^ 2))))) + ((q11EdgeS005G012082F03LogK : Rat) * L2.lo))) = q11EdgeS005G012082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (3302243097573 : Int) * 1099511627776 = (3302243097573 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G012082F03LogY * q11EdgeS005G012082F03LogH0)) + ((2 : Rat) * ((q11EdgeS005G012082F03LogY * q11EdgeS005G012082F03LogP6) / ((1 : Rat) - (q11EdgeS005G012082F03LogY ^ 2))))) + ((q11EdgeS005G012082F03LogUp - q11EdgeS005G012082F03LogDown) / q11EdgeS005G012082F03LogDown)) + ((q11EdgeS005G012082F03LogK : Rat) * L2.hi))) = q11EdgeS005G012082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G012082F03LogValue : QI := ⟨((103195096799 : Rat) / 34359738368), ((3302243097573 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G012082F03LogValue_exact : logI q11EdgeS005G012082F03LogArgument = q11EdgeS005G012082F03LogValue := by
  refine q11LogI082_exact q11EdgeS005G012082F03LogArgument q11EdgeS005G012082F03LogK q11EdgeS005G012082F03LogPositive q11EdgeS005G012082F03LogValue q11EdgeS005G012082F03LogK_exact q11EdgeS005G012082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G012082F03LogArgument = N3.frac (12909776277451225834843135367257994649777721) (640575860026164198494969842909218025000000) := by simp only [q11EdgeS005G012082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (640575860026164198494969842909218025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 640575860026164198494969842909218025000000 < (12909776277451225834843135367257994649777721 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G012082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G012082F03LogPositive.lo = N3.frac (103195096799) (34359738368) := by simp only [q11EdgeS005G012082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G012082F03LogPositive.hi = N3.frac (3302243097573) (1099511627776) := by simp only [q11EdgeS005G012082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G012082F03LogValue.lo = N3.frac (103195096799) (34359738368) := by simp only [q11EdgeS005G012082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G012082F03LogValue.hi = N3.frac (3302243097573) (1099511627776) := by simp only [q11EdgeS005G012082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (103195096799 : Int) * 34359738368 = (103195096799 : Int) * 34359738368 := by decide +kernel
  have hBridge16 : q11EdgeS005G012082F03LogPositive.lo = q11EdgeS005G012082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3302243097573 : Int) * 1099511627776 = (3302243097573 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G012082F03LogPositive.hi = q11EdgeS005G012082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G012082F03AtanMagnitude : Rat := ((3479982863867278367061 : Rat) / 894145147412500000000)
def q11EdgeS005G012082F03AtanReduced : Rat := ((894145147412500000000 : Rat) / 3479982863867278367061)
def q11EdgeS005G012082F03AtanRatio : Rat := ((96597725782721632939 : Rat) / 14814076602881613468244)
def q11EdgeS005G012082F03AtanDown : Rat := ((7169554037 : Rat) / 1099511627776)
def q11EdgeS005G012082F03AtanUp : Rat := ((3584777019 : Rat) / 549755813888)
def q11EdgeS005G012082F03AtanIndex : Nat := 1
theorem q11EdgeS005G012082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G012082F03AtanArgument = q11EdgeS005G012082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS005G012082F03AtanArgument = N3.frac (3479982863867278367061) (894145147412500000000) := by simp only [q11EdgeS005G012082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (894145147412500000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 894145147412500000000 ≤ (3479982863867278367061 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G012082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G012082F03AtanMagnitude = N3.frac (3479982863867278367061) (894145147412500000000) := by simp only [q11EdgeS005G012082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3479982863867278367061 : Int) * 894145147412500000000 = (3479982863867278367061 : Int) * 894145147412500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G012082F03AtanArgument = q11EdgeS005G012082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G012082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS005G012082F03AtanMagnitude = q11EdgeS005G012082F03AtanReduced := by
  have hBridge1 : q11EdgeS005G012082F03AtanMagnitude = N3.frac (3479982863867278367061) (894145147412500000000) := by simp only [q11EdgeS005G012082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (894145147412500000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 894145147412500000000 < (3479982863867278367061 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G012082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (3479982863867278367061 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3479982863867278367061 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 894145147412500000000 * (3479982863867278367061 : Int) = (894145147412500000000 : Int) * 1 * (3479982863867278367061 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G012082F03AtanMagnitude) = N3.frac (894145147412500000000) (3479982863867278367061) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G012082F03AtanReduced = N3.frac (894145147412500000000) (3479982863867278367061) := by simp only [q11EdgeS005G012082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (3479982863867278367061 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3479982863867278367061 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (894145147412500000000 : Int) * 3479982863867278367061 = (894145147412500000000 : Int) * 3479982863867278367061 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G012082F03AtanMagnitude) = q11EdgeS005G012082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G012082F03AtanIndex_exact : atIdx q11EdgeS005G012082F03AtanReduced = q11EdgeS005G012082F03AtanIndex := by
  have hBridge1 : q11EdgeS005G012082F03AtanReduced = N3.frac (894145147412500000000) (3479982863867278367061) := by simp only [q11EdgeS005G012082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (3479982863867278367061 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 3479982863867278367061 ≤ (894145147412500000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G012082F03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (3479982863867278367061 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (894145147412500000000 : Int) * 8 < (3 : Int) * 3479982863867278367061 := by decide +kernel
  have hBridge25 : q11EdgeS005G012082F03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G012082F03AtanIndex]
theorem q11EdgeS005G012082F03AtanRatio_exact : (q11EdgeS005G012082F03AtanReduced - (q11EdgeS005G012082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS005G012082F03AtanReduced * ((q11EdgeS005G012082F03AtanIndex : Rat) / 4)) = q11EdgeS005G012082F03AtanRatio := by
  have hBridge1 : q11EdgeS005G012082F03AtanReduced = N3.frac (894145147412500000000) (3479982863867278367061) := by simp only [q11EdgeS005G012082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G012082F03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G012082F03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G012082F03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G012082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3479982863867278367061 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (13919931455469113468244 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((894145147412500000000 : Int) * 4 - (1 : Int) * 3479982863867278367061) * (13919931455469113468244 : Int) = (96597725782721632939 : Int) * 3479982863867278367061 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G012082F03AtanReduced - ((q11EdgeS005G012082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (96597725782721632939) (13919931455469113468244) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3479982863867278367061 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3479982863867278367061 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (894145147412500000000 : Int) * (1 : Int) * (3479982863867278367061 : Int) = (223536286853125000000 : Int) * 3479982863867278367061 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G012082F03AtanReduced * ((q11EdgeS005G012082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (223536286853125000000) (3479982863867278367061) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (3479982863867278367061 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3479982863867278367061 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 3479982863867278367061 + (223536286853125000000 : Int) * 1) * (3479982863867278367061 : Int) = (3703519150720403367061 : Int) * 1 * 3479982863867278367061 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G012082F03AtanReduced * ((q11EdgeS005G012082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (3703519150720403367061) (3479982863867278367061) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (13919931455469113468244 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (3479982863867278367061 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (14814076602881613468244 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3703519150720403367061 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (96597725782721632939 : Int) * 3479982863867278367061 * (14814076602881613468244 : Int) = (96597725782721632939 : Int) * 13919931455469113468244 * (3703519150720403367061 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G012082F03AtanReduced - ((q11EdgeS005G012082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G012082F03AtanReduced * ((q11EdgeS005G012082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (96597725782721632939) (14814076602881613468244) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G012082F03AtanRatio = N3.frac (96597725782721632939) (14814076602881613468244) := by simp only [q11EdgeS005G012082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (14814076602881613468244 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (14814076602881613468244 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (96597725782721632939 : Int) * 14814076602881613468244 = (96597725782721632939 : Int) * 14814076602881613468244 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G012082F03AtanReduced - ((q11EdgeS005G012082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G012082F03AtanReduced * ((q11EdgeS005G012082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G012082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G012082F03AtanDown_exact : rdn q11EdgeS005G012082F03AtanRatio = q11EdgeS005G012082F03AtanDown := by
  have hBridge1 : q11EdgeS005G012082F03AtanRatio = N3.frac (96597725782721632939) (14814076602881613468244) := by simp only [q11EdgeS005G012082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (14814076602881613468244 : Nat) := by decide +kernel
  have hInt3 : (7169554037 : Int) * 14814076602881613468244 ≤ (96597725782721632939 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (96597725782721632939 : Int) * 1099511627776 < ((7169554037 : Int)+1) * 14814076602881613468244 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G012082F03AtanRatio) = N3.frac (7169554037) 1099511627776 := root129_rdn_cert (7169554037 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G012082F03AtanDown = N3.frac (7169554037) (1099511627776) := by simp only [q11EdgeS005G012082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (7169554037 : Int) * 1099511627776 = (7169554037 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G012082F03AtanRatio) = q11EdgeS005G012082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G012082F03AtanUp_exact : rup q11EdgeS005G012082F03AtanRatio = q11EdgeS005G012082F03AtanUp := by
  have hBridge1 : q11EdgeS005G012082F03AtanRatio = N3.frac (96597725782721632939) (14814076602881613468244) := by simp only [q11EdgeS005G012082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (14814076602881613468244 : Nat) := by decide +kernel
  have hInt3 : ((7169554038 : Int)-1) * 14814076602881613468244 < (96597725782721632939 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (96597725782721632939 : Int) * 1099511627776 ≤ (7169554038 : Int) * 14814076602881613468244 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G012082F03AtanRatio) = N3.frac (7169554038) 1099511627776 := root129_rup_cert (7169554038 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G012082F03AtanUp = N3.frac (3584777019) (549755813888) := by simp only [q11EdgeS005G012082F03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (7169554038 : Int) * 549755813888 = (3584777019 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G012082F03AtanRatio) = q11EdgeS005G012082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G012082F03AtanH0 : Rat := ((8947369017483657132254044365496953927344108725036251070335646346679594382703409099006234117498420308868718968695691862191613 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G012082F03AtanH1 : Rat := ((2467002089886971505351536081589307105451657776111241220780881580840918705292061438405483126097083483 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G012082F03AtanH2 : Rat := ((1224387830322713055933607515463626441383472878452908882677230410925074384013 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G012082F03AtanH3 : Rat := ((144683877342418237895391065363157496252024103928079 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G012082F03AtanH4 : Rat := ((13297721393215115754791615 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G012082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G012082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G012082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G012082F03AtanP1 : Rat := ((51402505089462997369 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G012082F03AtanP2 : Rat := ((2642217529472269347153646588245700922161 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G012082F03AtanP3 : Rat := ((135816600006166672365915367083398615242866381229850416794409 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G012082F03AtanP4 : Rat := ((6981313473050542536140540879728604227673274894550090558511351416486765780909921 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G012082F03AtanP5 : Rat := ((358857001329617106838361772587717773593393716587861971567081037817530832816841069032968492848997849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G012082F03AtanP6 : Rat := ((18446148837235072948143189938106776965008459984576477675667768101461741414801387533541939536300683828221534879373659281 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G012082F03AtanH6_exact : hsum (-q11EdgeS005G012082F03AtanDown ^ 2) 6 0 = q11EdgeS005G012082F03AtanH6 := by
  have hBridge1 : q11EdgeS005G012082F03AtanDown = N3.frac (7169554037) (1099511627776) := by simp only [q11EdgeS005G012082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7169554037 : Int) * (7169554037 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (51402505089462997369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G012082F03AtanDown * q11EdgeS005G012082F03AtanDown) = N3.frac (51402505089462997369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082F03AtanDown ^ 2) = (q11EdgeS005G012082F03AtanDown * q11EdgeS005G012082F03AtanDown) := pow_two q11EdgeS005G012082F03AtanDown
  have hBridge8 : (q11EdgeS005G012082F03AtanDown ^ 2) = N3.frac (51402505089462997369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082F03AtanDown ^ 2)) = N3.frac (-51402505089462997369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (51402505089462997369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082F03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G012082F03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G012082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G012082F03AtanH5_exact : hsum (-q11EdgeS005G012082F03AtanDown ^ 2) 5 1 = q11EdgeS005G012082F03AtanH5 := by
  have hBridge1 : q11EdgeS005G012082F03AtanDown = N3.frac (7169554037) (1099511627776) := by simp only [q11EdgeS005G012082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7169554037 : Int) * (7169554037 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (51402505089462997369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G012082F03AtanDown * q11EdgeS005G012082F03AtanDown) = N3.frac (51402505089462997369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082F03AtanDown ^ 2) = (q11EdgeS005G012082F03AtanDown * q11EdgeS005G012082F03AtanDown) := pow_two q11EdgeS005G012082F03AtanDown
  have hBridge8 : (q11EdgeS005G012082F03AtanDown ^ 2) = N3.frac (51402505089462997369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082F03AtanDown ^ 2)) = N3.frac (-51402505089462997369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (51402505089462997369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082F03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G012082F03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G012082F03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G012082F03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-51402505089462997369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G012082F03AtanDown ^ 2)) * q11EdgeS005G012082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G012082F03AtanDown ^ 2)) * q11EdgeS005G012082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G012082F03AtanDown ^ 2)) * q11EdgeS005G012082F03AtanH6)) = q11EdgeS005G012082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G012082F03AtanDown ^ 2) 5 0 q11EdgeS005G012082F03AtanH6 q11EdgeS005G012082F03AtanH5 q11EdgeS005G012082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e3e9f06ddb9c4f9b : q11EdgeS005G012082F03AtanH4 = N3.frac (13297721393215115754791615) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G012082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082F03AtanH4_exact : hsum (-q11EdgeS005G012082F03AtanDown ^ 2) 4 2 = q11EdgeS005G012082F03AtanH4 := by
  have hBridge1 : q11EdgeS005G012082F03AtanDown = N3.frac (7169554037) (1099511627776) := by simp only [q11EdgeS005G012082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7169554037 : Int) * (7169554037 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (51402505089462997369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G012082F03AtanDown * q11EdgeS005G012082F03AtanDown) = N3.frac (51402505089462997369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082F03AtanDown ^ 2) = (q11EdgeS005G012082F03AtanDown * q11EdgeS005G012082F03AtanDown) := pow_two q11EdgeS005G012082F03AtanDown
  have hBridge8 : (q11EdgeS005G012082F03AtanDown ^ 2) = N3.frac (51402505089462997369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082F03AtanDown ^ 2)) = N3.frac (-51402505089462997369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (51402505089462997369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082F03AtanH4 = N3.frac (13297721393215115754791615) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e3e9f06ddb9c4f9b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G012082F03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G012082F03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-51402505089462997369 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-51402505089462997369 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G012082F03AtanDown ^ 2)) * q11EdgeS005G012082F03AtanH5) = N3.frac (-51402505089462997369) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-51402505089462997369 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297721393215115754791615 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G012082F03AtanDown ^ 2)) * q11EdgeS005G012082F03AtanH5)) = N3.frac (13297721393215115754791615) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297721393215115754791615 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297721393215115754791615 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G012082F03AtanDown ^ 2)) * q11EdgeS005G012082F03AtanH5)) = q11EdgeS005G012082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G012082F03AtanDown ^ 2) 4 1 q11EdgeS005G012082F03AtanH5 q11EdgeS005G012082F03AtanH4 q11EdgeS005G012082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_16e7c8e4ab91f502 : q11EdgeS005G012082F03AtanH3 = N3.frac (144683877342418237895391065363157496252024103928079) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G012082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082F03AtanH3_exact : hsum (-q11EdgeS005G012082F03AtanDown ^ 2) 3 3 = q11EdgeS005G012082F03AtanH3 := by
  have hBridge1 : q11EdgeS005G012082F03AtanDown = N3.frac (7169554037) (1099511627776) := by simp only [q11EdgeS005G012082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7169554037 : Int) * (7169554037 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (51402505089462997369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G012082F03AtanDown * q11EdgeS005G012082F03AtanDown) = N3.frac (51402505089462997369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082F03AtanDown ^ 2) = (q11EdgeS005G012082F03AtanDown * q11EdgeS005G012082F03AtanDown) := pow_two q11EdgeS005G012082F03AtanDown
  have hBridge8 : (q11EdgeS005G012082F03AtanDown ^ 2) = N3.frac (51402505089462997369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082F03AtanDown ^ 2)) = N3.frac (-51402505089462997369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (51402505089462997369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082F03AtanH3 = N3.frac (144683877342418237895391065363157496252024103928079) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_16e7c8e4ab91f502
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G012082F03AtanH4 = N3.frac (13297721393215115754791615) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e3e9f06ddb9c4f9b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-51402505089462997369 : Int) * (13297721393215115754791615 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-683536191593000967676153679217527701888260935 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G012082F03AtanDown ^ 2)) * q11EdgeS005G012082F03AtanH4) = N3.frac (-683536191593000967676153679217527701888260935) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-683536191593000967676153679217527701888260935 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144683877342418237895391065363157496252024103928079 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G012082F03AtanDown ^ 2)) * q11EdgeS005G012082F03AtanH4)) = N3.frac (144683877342418237895391065363157496252024103928079) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144683877342418237895391065363157496252024103928079 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144683877342418237895391065363157496252024103928079 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G012082F03AtanDown ^ 2)) * q11EdgeS005G012082F03AtanH4)) = q11EdgeS005G012082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G012082F03AtanDown ^ 2) 3 2 q11EdgeS005G012082F03AtanH4 q11EdgeS005G012082F03AtanH3 q11EdgeS005G012082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_19fbd698acb073f0 : q11EdgeS005G012082F03AtanH2 = N3.frac (1224387830322713055933607515463626441383472878452908882677230410925074384013) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G012082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082F03AtanH2_exact : hsum (-q11EdgeS005G012082F03AtanDown ^ 2) 2 4 = q11EdgeS005G012082F03AtanH2 := by
  have hBridge1 : q11EdgeS005G012082F03AtanDown = N3.frac (7169554037) (1099511627776) := by simp only [q11EdgeS005G012082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7169554037 : Int) * (7169554037 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (51402505089462997369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G012082F03AtanDown * q11EdgeS005G012082F03AtanDown) = N3.frac (51402505089462997369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082F03AtanDown ^ 2) = (q11EdgeS005G012082F03AtanDown * q11EdgeS005G012082F03AtanDown) := pow_two q11EdgeS005G012082F03AtanDown
  have hBridge8 : (q11EdgeS005G012082F03AtanDown ^ 2) = N3.frac (51402505089462997369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082F03AtanDown ^ 2)) = N3.frac (-51402505089462997369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (51402505089462997369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082F03AtanH2 = N3.frac (1224387830322713055933607515463626441383472878452908882677230410925074384013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_19fbd698acb073f0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G012082F03AtanH3 = N3.frac (144683877342418237895391065363157496252024103928079) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_16e7c8e4ab91f502
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-51402505089462997369 : Int) * (144683877342418237895391065363157496252024103928079 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-7437113741456893523530510243218016994692416379011060208537314142224151 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G012082F03AtanDown ^ 2)) * q11EdgeS005G012082F03AtanH3) = N3.frac (-7437113741456893523530510243218016994692416379011060208537314142224151) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-7437113741456893523530510243218016994692416379011060208537314142224151 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224387830322713055933607515463626441383472878452908882677230410925074384013 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G012082F03AtanDown ^ 2)) * q11EdgeS005G012082F03AtanH3)) = N3.frac (1224387830322713055933607515463626441383472878452908882677230410925074384013) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224387830322713055933607515463626441383472878452908882677230410925074384013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224387830322713055933607515463626441383472878452908882677230410925074384013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G012082F03AtanDown ^ 2)) * q11EdgeS005G012082F03AtanH3)) = q11EdgeS005G012082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G012082F03AtanDown ^ 2) 2 3 q11EdgeS005G012082F03AtanH3 q11EdgeS005G012082F03AtanH2 q11EdgeS005G012082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c1b76967ebb3218a : q11EdgeS005G012082F03AtanH1 = N3.frac (2467002089886971505351536081589307105451657776111241220780881580840918705292061438405483126097083483) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G012082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082F03AtanH1_exact : hsum (-q11EdgeS005G012082F03AtanDown ^ 2) 1 5 = q11EdgeS005G012082F03AtanH1 := by
  have hBridge1 : q11EdgeS005G012082F03AtanDown = N3.frac (7169554037) (1099511627776) := by simp only [q11EdgeS005G012082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7169554037 : Int) * (7169554037 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (51402505089462997369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G012082F03AtanDown * q11EdgeS005G012082F03AtanDown) = N3.frac (51402505089462997369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082F03AtanDown ^ 2) = (q11EdgeS005G012082F03AtanDown * q11EdgeS005G012082F03AtanDown) := pow_two q11EdgeS005G012082F03AtanDown
  have hBridge8 : (q11EdgeS005G012082F03AtanDown ^ 2) = N3.frac (51402505089462997369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082F03AtanDown ^ 2)) = N3.frac (-51402505089462997369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (51402505089462997369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082F03AtanH1 = N3.frac (2467002089886971505351536081589307105451657776111241220780881580840918705292061438405483126097083483) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c1b76967ebb3218a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G012082F03AtanH2 = N3.frac (1224387830322713055933607515463626441383472878452908882677230410925074384013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_19fbd698acb073f0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-51402505089462997369 : Int) * (1224387830322713055933607515463626441383472878452908882677230410925074384013 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-62936601679639814713989036525586914465947210692728507951476193745077984578396871038084314661797 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G012082F03AtanDown ^ 2)) * q11EdgeS005G012082F03AtanH2) = N3.frac (-62936601679639814713989036525586914465947210692728507951476193745077984578396871038084314661797) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-62936601679639814713989036525586914465947210692728507951476193745077984578396871038084314661797 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2467002089886971505351536081589307105451657776111241220780881580840918705292061438405483126097083483 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G012082F03AtanDown ^ 2)) * q11EdgeS005G012082F03AtanH2)) = N3.frac (2467002089886971505351536081589307105451657776111241220780881580840918705292061438405483126097083483) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2467002089886971505351536081589307105451657776111241220780881580840918705292061438405483126097083483 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2467002089886971505351536081589307105451657776111241220780881580840918705292061438405483126097083483 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G012082F03AtanDown ^ 2)) * q11EdgeS005G012082F03AtanH2)) = q11EdgeS005G012082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G012082F03AtanDown ^ 2) 1 4 q11EdgeS005G012082F03AtanH2 q11EdgeS005G012082F03AtanH1 q11EdgeS005G012082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0d7c038551233956 : q11EdgeS005G012082F03AtanH0 = N3.frac (8947369017483657132254044365496953927344108725036251070335646346679594382703409099006234117498420308868718968695691862191613) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G012082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082F03AtanH0_exact : hsum (-q11EdgeS005G012082F03AtanDown ^ 2) 0 6 = q11EdgeS005G012082F03AtanH0 := by
  have hBridge1 : q11EdgeS005G012082F03AtanDown = N3.frac (7169554037) (1099511627776) := by simp only [q11EdgeS005G012082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7169554037 : Int) * (7169554037 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (51402505089462997369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G012082F03AtanDown * q11EdgeS005G012082F03AtanDown) = N3.frac (51402505089462997369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082F03AtanDown ^ 2) = (q11EdgeS005G012082F03AtanDown * q11EdgeS005G012082F03AtanDown) := pow_two q11EdgeS005G012082F03AtanDown
  have hBridge8 : (q11EdgeS005G012082F03AtanDown ^ 2) = N3.frac (51402505089462997369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082F03AtanDown ^ 2)) = N3.frac (-51402505089462997369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (51402505089462997369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082F03AtanH0 = N3.frac (8947369017483657132254044365496953927344108725036251070335646346679594382703409099006234117498420308868718968695691862191613) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0d7c038551233956
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G012082F03AtanH1 = N3.frac (2467002089886971505351536081589307105451657776111241220780881580840918705292061438405483126097083483) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c1b76967ebb3218a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-51402505089462997369 : Int) * (2467002089886971505351536081589307105451657776111241220780881580840918705292061438405483126097083483 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-126810087481130903715565493482217208321847117008401622588323733749627584945640385487031617257277056685522189878202356227 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G012082F03AtanDown ^ 2)) * q11EdgeS005G012082F03AtanH1) = N3.frac (-126810087481130903715565493482217208321847117008401622588323733749627584945640385487031617257277056685522189878202356227) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-126810087481130903715565493482217208321847117008401622588323733749627584945640385487031617257277056685522189878202356227 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947369017483657132254044365496953927344108725036251070335646346679594382703409099006234117498420308868718968695691862191613 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G012082F03AtanDown ^ 2)) * q11EdgeS005G012082F03AtanH1)) = N3.frac (8947369017483657132254044365496953927344108725036251070335646346679594382703409099006234117498420308868718968695691862191613) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947369017483657132254044365496953927344108725036251070335646346679594382703409099006234117498420308868718968695691862191613 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947369017483657132254044365496953927344108725036251070335646346679594382703409099006234117498420308868718968695691862191613 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G012082F03AtanDown ^ 2)) * q11EdgeS005G012082F03AtanH1)) = q11EdgeS005G012082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G012082F03AtanDown ^ 2) 0 5 q11EdgeS005G012082F03AtanH1 q11EdgeS005G012082F03AtanH0 q11EdgeS005G012082F03AtanH1_exact hBridge33
theorem q11EdgeS005G012082F03AtanP0_exact : (q11EdgeS005G012082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G012082F03AtanP0 := by
  have hBridge1 : q11EdgeS005G012082F03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G012082F03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G012082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b8ede81e2547191c : q11EdgeS005G012082F03AtanP1 = N3.frac (51402505089462997369) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G012082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082F03AtanP1_exact : (q11EdgeS005G012082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G012082F03AtanP1 := by
  have hBridge1 : q11EdgeS005G012082F03AtanP1 = N3.frac (51402505089462997369) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b8ede81e2547191c
  have hBridge2 : q11EdgeS005G012082F03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G012082F03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082F03AtanDown = N3.frac (7169554037) (1099511627776) := by simp only [q11EdgeS005G012082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7169554037 : Int) * (7169554037 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (51402505089462997369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G012082F03AtanDown * q11EdgeS005G012082F03AtanDown) = N3.frac (51402505089462997369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082F03AtanDown ^ 2) = (q11EdgeS005G012082F03AtanDown * q11EdgeS005G012082F03AtanDown) := pow_two q11EdgeS005G012082F03AtanDown
  have hBridge10 : (q11EdgeS005G012082F03AtanDown ^ 2) = N3.frac (51402505089462997369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (51402505089462997369 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (51402505089462997369 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G012082F03AtanP0 * (q11EdgeS005G012082F03AtanDown ^ 2)) = N3.frac (51402505089462997369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (51402505089462997369 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (51402505089462997369 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G012082F03AtanP0 * (q11EdgeS005G012082F03AtanDown ^ 2)) = q11EdgeS005G012082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082F03AtanDown ^ 2) 0 q11EdgeS005G012082F03AtanP0 q11EdgeS005G012082F03AtanP1 q11EdgeS005G012082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ff8cd2e60ddb9d8a : q11EdgeS005G012082F03AtanP2 = N3.frac (2642217529472269347153646588245700922161) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G012082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082F03AtanP2_exact : (q11EdgeS005G012082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G012082F03AtanP2 := by
  have hBridge1 : q11EdgeS005G012082F03AtanP2 = N3.frac (2642217529472269347153646588245700922161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ff8cd2e60ddb9d8a
  have hBridge2 : q11EdgeS005G012082F03AtanP1 = N3.frac (51402505089462997369) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b8ede81e2547191c
  have hBridge3 : q11EdgeS005G012082F03AtanDown = N3.frac (7169554037) (1099511627776) := by simp only [q11EdgeS005G012082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7169554037 : Int) * (7169554037 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (51402505089462997369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G012082F03AtanDown * q11EdgeS005G012082F03AtanDown) = N3.frac (51402505089462997369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082F03AtanDown ^ 2) = (q11EdgeS005G012082F03AtanDown * q11EdgeS005G012082F03AtanDown) := pow_two q11EdgeS005G012082F03AtanDown
  have hBridge10 : (q11EdgeS005G012082F03AtanDown ^ 2) = N3.frac (51402505089462997369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (51402505089462997369 : Int) * (51402505089462997369 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (2642217529472269347153646588245700922161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G012082F03AtanP1 * (q11EdgeS005G012082F03AtanDown ^ 2)) = N3.frac (2642217529472269347153646588245700922161) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2642217529472269347153646588245700922161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (2642217529472269347153646588245700922161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G012082F03AtanP1 * (q11EdgeS005G012082F03AtanDown ^ 2)) = q11EdgeS005G012082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082F03AtanDown ^ 2) 1 q11EdgeS005G012082F03AtanP1 q11EdgeS005G012082F03AtanP2 q11EdgeS005G012082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5b9f717318b39769 : q11EdgeS005G012082F03AtanP3 = N3.frac (135816600006166672365915367083398615242866381229850416794409) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G012082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082F03AtanP3_exact : (q11EdgeS005G012082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G012082F03AtanP3 := by
  have hBridge1 : q11EdgeS005G012082F03AtanP3 = N3.frac (135816600006166672365915367083398615242866381229850416794409) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5b9f717318b39769
  have hBridge2 : q11EdgeS005G012082F03AtanP2 = N3.frac (2642217529472269347153646588245700922161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ff8cd2e60ddb9d8a
  have hBridge3 : q11EdgeS005G012082F03AtanDown = N3.frac (7169554037) (1099511627776) := by simp only [q11EdgeS005G012082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7169554037 : Int) * (7169554037 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (51402505089462997369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G012082F03AtanDown * q11EdgeS005G012082F03AtanDown) = N3.frac (51402505089462997369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082F03AtanDown ^ 2) = (q11EdgeS005G012082F03AtanDown * q11EdgeS005G012082F03AtanDown) := pow_two q11EdgeS005G012082F03AtanDown
  have hBridge10 : (q11EdgeS005G012082F03AtanDown ^ 2) = N3.frac (51402505089462997369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2642217529472269347153646588245700922161 : Int) * (51402505089462997369 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (135816600006166672365915367083398615242866381229850416794409 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G012082F03AtanP2 * (q11EdgeS005G012082F03AtanDown ^ 2)) = N3.frac (135816600006166672365915367083398615242866381229850416794409) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (135816600006166672365915367083398615242866381229850416794409 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (135816600006166672365915367083398615242866381229850416794409 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G012082F03AtanP2 * (q11EdgeS005G012082F03AtanDown ^ 2)) = q11EdgeS005G012082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082F03AtanDown ^ 2) 2 q11EdgeS005G012082F03AtanP2 q11EdgeS005G012082F03AtanP3 q11EdgeS005G012082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ca875852876ac226 : q11EdgeS005G012082F03AtanP4 = N3.frac (6981313473050542536140540879728604227673274894550090558511351416486765780909921) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G012082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082F03AtanP4_exact : (q11EdgeS005G012082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G012082F03AtanP4 := by
  have hBridge1 : q11EdgeS005G012082F03AtanP4 = N3.frac (6981313473050542536140540879728604227673274894550090558511351416486765780909921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ca875852876ac226
  have hBridge2 : q11EdgeS005G012082F03AtanP3 = N3.frac (135816600006166672365915367083398615242866381229850416794409) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5b9f717318b39769
  have hBridge3 : q11EdgeS005G012082F03AtanDown = N3.frac (7169554037) (1099511627776) := by simp only [q11EdgeS005G012082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7169554037 : Int) * (7169554037 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (51402505089462997369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G012082F03AtanDown * q11EdgeS005G012082F03AtanDown) = N3.frac (51402505089462997369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082F03AtanDown ^ 2) = (q11EdgeS005G012082F03AtanDown * q11EdgeS005G012082F03AtanDown) := pow_two q11EdgeS005G012082F03AtanDown
  have hBridge10 : (q11EdgeS005G012082F03AtanDown ^ 2) = N3.frac (51402505089462997369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (135816600006166672365915367083398615242866381229850416794409 : Int) * (51402505089462997369 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (6981313473050542536140540879728604227673274894550090558511351416486765780909921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G012082F03AtanP3 * (q11EdgeS005G012082F03AtanDown ^ 2)) = N3.frac (6981313473050542536140540879728604227673274894550090558511351416486765780909921) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6981313473050542536140540879728604227673274894550090558511351416486765780909921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (6981313473050542536140540879728604227673274894550090558511351416486765780909921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G012082F03AtanP3 * (q11EdgeS005G012082F03AtanDown ^ 2)) = q11EdgeS005G012082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082F03AtanDown ^ 2) 3 q11EdgeS005G012082F03AtanP3 q11EdgeS005G012082F03AtanP4 q11EdgeS005G012082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a10b29adf047c5b5 : q11EdgeS005G012082F03AtanP5 = N3.frac (358857001329617106838361772587717773593393716587861971567081037817530832816841069032968492848997849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G012082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082F03AtanP5_exact : (q11EdgeS005G012082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G012082F03AtanP5 := by
  have hBridge1 : q11EdgeS005G012082F03AtanP5 = N3.frac (358857001329617106838361772587717773593393716587861971567081037817530832816841069032968492848997849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a10b29adf047c5b5
  have hBridge2 : q11EdgeS005G012082F03AtanP4 = N3.frac (6981313473050542536140540879728604227673274894550090558511351416486765780909921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ca875852876ac226
  have hBridge3 : q11EdgeS005G012082F03AtanDown = N3.frac (7169554037) (1099511627776) := by simp only [q11EdgeS005G012082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7169554037 : Int) * (7169554037 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (51402505089462997369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G012082F03AtanDown * q11EdgeS005G012082F03AtanDown) = N3.frac (51402505089462997369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082F03AtanDown ^ 2) = (q11EdgeS005G012082F03AtanDown * q11EdgeS005G012082F03AtanDown) := pow_two q11EdgeS005G012082F03AtanDown
  have hBridge10 : (q11EdgeS005G012082F03AtanDown ^ 2) = N3.frac (51402505089462997369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6981313473050542536140540879728604227673274894550090558511351416486765780909921 : Int) * (51402505089462997369 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (358857001329617106838361772587717773593393716587861971567081037817530832816841069032968492848997849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G012082F03AtanP4 * (q11EdgeS005G012082F03AtanDown ^ 2)) = N3.frac (358857001329617106838361772587717773593393716587861971567081037817530832816841069032968492848997849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (358857001329617106838361772587717773593393716587861971567081037817530832816841069032968492848997849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (358857001329617106838361772587717773593393716587861971567081037817530832816841069032968492848997849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G012082F03AtanP4 * (q11EdgeS005G012082F03AtanDown ^ 2)) = q11EdgeS005G012082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082F03AtanDown ^ 2) 4 q11EdgeS005G012082F03AtanP4 q11EdgeS005G012082F03AtanP5 q11EdgeS005G012082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f582c77caacf3f03 : q11EdgeS005G012082F03AtanP6 = N3.frac (18446148837235072948143189938106776965008459984576477675667768101461741414801387533541939536300683828221534879373659281) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G012082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082F03AtanP6_exact : (q11EdgeS005G012082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G012082F03AtanP6 := by
  have hBridge1 : q11EdgeS005G012082F03AtanP6 = N3.frac (18446148837235072948143189938106776965008459984576477675667768101461741414801387533541939536300683828221534879373659281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f582c77caacf3f03
  have hBridge2 : q11EdgeS005G012082F03AtanP5 = N3.frac (358857001329617106838361772587717773593393716587861971567081037817530832816841069032968492848997849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a10b29adf047c5b5
  have hBridge3 : q11EdgeS005G012082F03AtanDown = N3.frac (7169554037) (1099511627776) := by simp only [q11EdgeS005G012082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7169554037 : Int) * (7169554037 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (51402505089462997369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G012082F03AtanDown * q11EdgeS005G012082F03AtanDown) = N3.frac (51402505089462997369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082F03AtanDown ^ 2) = (q11EdgeS005G012082F03AtanDown * q11EdgeS005G012082F03AtanDown) := pow_two q11EdgeS005G012082F03AtanDown
  have hBridge10 : (q11EdgeS005G012082F03AtanDown ^ 2) = N3.frac (51402505089462997369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (358857001329617106838361772587717773593393716587861971567081037817530832816841069032968492848997849 : Int) * (51402505089462997369 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (18446148837235072948143189938106776965008459984576477675667768101461741414801387533541939536300683828221534879373659281 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G012082F03AtanP5 * (q11EdgeS005G012082F03AtanDown ^ 2)) = N3.frac (18446148837235072948143189938106776965008459984576477675667768101461741414801387533541939536300683828221534879373659281) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18446148837235072948143189938106776965008459984576477675667768101461741414801387533541939536300683828221534879373659281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (18446148837235072948143189938106776965008459984576477675667768101461741414801387533541939536300683828221534879373659281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G012082F03AtanP5 * (q11EdgeS005G012082F03AtanDown ^ 2)) = q11EdgeS005G012082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082F03AtanDown ^ 2) 5 q11EdgeS005G012082F03AtanP5 q11EdgeS005G012082F03AtanP6 q11EdgeS005G012082F03AtanP5_exact hBridge19
def q11EdgeS005G012082F03AtanSeries : QI := ⟨((1008162402409198511492497622878776425039223791167793678904458952627479064649689016739625009610986228718346106148378816691382287027531709360615160766612967253523 : Rat) / (45045 * 2 ^ 520)), ((1008162402549817674941481493857857552036550869501551310829244352998817423205516462470693220565226353698309002231321323397016765556207360503604309200058355292653 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G012082F03AtanShifted : QI := ⟨((3708353305406907487031181620004109128238421224919632218727851325539213715774681122327601107491578171386344363700547946322502681437498632593226094614230246993370317621625940899 : Rat) / (4295825958251953125 * 2 ^ 520)), ((3708353305420317975518254438910861184513663725208440944981044905543552318863250863791270026449325396370305811902350936962626696375405365762140060638904912850653661614276285533 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G012082F03AtanPositive : QI := ⟨((19453019673040178954454714188954537272415769088723485612906737421129064835321450788817335921250561955116371014095502157447602519084326729644963711339710031292831258117869726627 : Rat) / (4295825958251953125 * 2 ^ 520)), ((19453019673053589443015511947827630183958383653959093941065730321615408365131157960118950013637833462762690912951715324467157379365496434513182773024939400915158193873151792221 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G012082F03AtanValue : QI := ⟨((1450582485087 : Rat) / 1099511627776), ((1450582485089 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_8a74df9ed0ae6c37 : q11EdgeS005G012082F03AtanSeries.lo = N3.frac (1008162402409198511492497622878776425039223791167793678904458952627479064649689016739625009610986228718346106148378816691382287027531709360615160766612967253523) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G012082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2e362cf42dce9d13 : q11EdgeS005G012082F03AtanSeries.hi = N3.frac (1008162402549817674941481493857857552036550869501551310829244352998817423205516462470693220565226353698309002231321323397016765556207360503604309200058355292653) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G012082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082F03AtanSeries_exact : atser q11EdgeS005G012082F03AtanRatio = q11EdgeS005G012082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G012082F03AtanRatio q11EdgeS005G012082F03AtanDown q11EdgeS005G012082F03AtanUp q11EdgeS005G012082F03AtanH0 q11EdgeS005G012082F03AtanP6 q11EdgeS005G012082F03AtanSeries
    q11EdgeS005G012082F03AtanDown_exact q11EdgeS005G012082F03AtanUp_exact q11EdgeS005G012082F03AtanH0_exact q11EdgeS005G012082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G012082F03AtanDown = N3.frac (7169554037) (1099511627776) := by simp only [q11EdgeS005G012082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G012082F03AtanUp = N3.frac (3584777019) (549755813888) := by simp only [q11EdgeS005G012082F03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G012082F03AtanH0 = N3.frac (8947369017483657132254044365496953927344108725036251070335646346679594382703409099006234117498420308868718968695691862191613) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0d7c038551233956
  have hBridge7 : q11EdgeS005G012082F03AtanP6 = N3.frac (18446148837235072948143189938106776965008459984576477675667768101461741414801387533541939536300683828221534879373659281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f582c77caacf3f03
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (7169554037 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G012082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (7169554037 : Int) * (8947369017483657132254044365496953927344108725036251070335646346679594382703409099006234117498420308868718968695691862191613 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (64148645659828677574075826690225789540992959397750576832670504209840987452033749679442678505277931666572510985030674215083926651691681 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G012082F03AtanDown * q11EdgeS005G012082F03AtanH0) = N3.frac (64148645659828677574075826690225789540992959397750576832670504209840987452033749679442678505277931666572510985030674215083926651691681) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (7169554037 : Int) * (18446148837235072948143189938106776965008459984576477675667768101461741414801387533541939536300683828221534879373659281 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (132250660863101573173349499074811222926535012021573243254824223462614853761539379544307085511294475786486319924749726929556067397 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G012082F03AtanDown * q11EdgeS005G012082F03AtanP6) = N3.frac (132250660863101573173349499074811222926535012021573243254824223462614853761539379544307085511294475786486319924749726929556067397) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (132250660863101573173349499074811222926535012021573243254824223462614853761539379544307085511294475786486319924749726929556067397 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (132250660863101573173349499074811222926535012021573243254824223462614853761539379544307085511294475786486319924749726929556067397 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G012082F03AtanDown * q11EdgeS005G012082F03AtanP6) / (13 : Rat)) = N3.frac (132250660863101573173349499074811222926535012021573243254824223462614853761539379544307085511294475786486319924749726929556067397) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((64148645659828677574075826690225789540992959397750576832670504209840987452033749679442678505277931666572510985030674215083926651691681 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (132250660863101573173349499074811222926535012021573243254824223462614853761539379544307085511294475786486319924749726929556067397 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1008162402409198511492497622878776425039223791167793678904458952627479064649689016739625009610986228718346106148378816691382287027531709360615160766612967253523 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G012082F03AtanDown * q11EdgeS005G012082F03AtanH0) - ((q11EdgeS005G012082F03AtanDown * q11EdgeS005G012082F03AtanP6) / (13 : Rat))) = N3.frac (1008162402409198511492497622878776425039223791167793678904458952627479064649689016739625009610986228718346106148378816691382287027531709360615160766612967253523) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((64148645659828677574075826690225789540992959397750576832670504209840987452033749679442678505277931666572510985030674215083926651691681 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (132250660863101573173349499074811222926535012021573243254824223462614853761539379544307085511294475786486319924749726929556067397 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1008162402409198511492497623795273504820517693259105707492900727508366697959191592495556878206907165285814006390426919284653004227881906439130768388436514314733 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G012082F03AtanDown * q11EdgeS005G012082F03AtanH0) + ((q11EdgeS005G012082F03AtanDown * q11EdgeS005G012082F03AtanP6) / (13 : Rat))) = N3.frac (1008162402409198511492497623795273504820517693259105707492900727508366697959191592495556878206907165285814006390426919284653004227881906439130768388436514314733) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((3584777019 : Int) * 1099511627776 - (7169554037 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G012082F03AtanUp - q11EdgeS005G012082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1008162402409198511492497623795273504820517693259105707492900727508366697959191592495556878206907165285814006390426919284653004227881906439130768388436514314733 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1008162402549817674941481493857857552036550869501551310829244352998817423205516462470693220565226353698309002231321323397016765556207360503604309200058355292653 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G012082F03AtanDown * q11EdgeS005G012082F03AtanH0) + ((q11EdgeS005G012082F03AtanDown * q11EdgeS005G012082F03AtanP6) / (13 : Rat))) + (q11EdgeS005G012082F03AtanUp - q11EdgeS005G012082F03AtanDown)) = N3.frac (1008162402549817674941481493857857552036550869501551310829244352998817423205516462470693220565226353698309002231321323397016765556207360503604309200058355292653) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G012082F03AtanSeries.lo = N3.frac (1008162402409198511492497622878776425039223791167793678904458952627479064649689016739625009610986228718346106148378816691382287027531709360615160766612967253523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8a74df9ed0ae6c37
  have hBridge52 : q11EdgeS005G012082F03AtanSeries.hi = N3.frac (1008162402549817674941481493857857552036550869501551310829244352998817423205516462470693220565226353698309002231321323397016765556207360503604309200058355292653) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2e362cf42dce9d13
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1008162402409198511492497622878776425039223791167793678904458952627479064649689016739625009610986228718346106148378816691382287027531709360615160766612967253523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1008162402409198511492497622878776425039223791167793678904458952627479064649689016739625009610986228718346106148378816691382287027531709360615160766612967253523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G012082F03AtanDown * q11EdgeS005G012082F03AtanH0) - ((q11EdgeS005G012082F03AtanDown * q11EdgeS005G012082F03AtanP6) / (13 : Rat))) = q11EdgeS005G012082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1008162402549817674941481493857857552036550869501551310829244352998817423205516462470693220565226353698309002231321323397016765556207360503604309200058355292653 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1008162402549817674941481493857857552036550869501551310829244352998817423205516462470693220565226353698309002231321323397016765556207360503604309200058355292653 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G012082F03AtanDown * q11EdgeS005G012082F03AtanH0) + ((q11EdgeS005G012082F03AtanDown * q11EdgeS005G012082F03AtanP6) / (13 : Rat))) + (q11EdgeS005G012082F03AtanUp - q11EdgeS005G012082F03AtanDown)) = q11EdgeS005G012082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_dfa35bee3655a89d : q11EdgeS005G012082F03AtanShifted.lo = N3.frac (3708353305406907487031181620004109128238421224919632218727851325539213715774681122327601107491578171386344363700547946322502681437498632593226094614230246993370317621625940899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G012082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1f8d60d12376d11e : q11EdgeS005G012082F03AtanShifted.hi = N3.frac (3708353305420317975518254438910861184513663725208440944981044905543552318863250863791270026449325396370305811902350936962626696375405365762140060638904912850653661614276285533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G012082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082F03AtanShifted_exact : atanS q11EdgeS005G012082F03AtanReduced = q11EdgeS005G012082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G012082F03AtanReduced q11EdgeS005G012082F03AtanRatio q11EdgeS005G012082F03AtanIndex q11EdgeS005G012082F03AtanSeries q11EdgeS005G012082F03AtanShifted
    q11EdgeS005G012082F03AtanIndex_exact q11EdgeS005G012082F03AtanRatio_exact q11EdgeS005G012082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G012082F03AtanSeries.lo = N3.frac (1008162402409198511492497622878776425039223791167793678904458952627479064649689016739625009610986228718346106148378816691382287027531709360615160766612967253523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8a74df9ed0ae6c37
  have hBridge9 : q11EdgeS005G012082F03AtanSeries.hi = N3.frac (1008162402549817674941481493857857552036550869501551310829244352998817423205516462470693220565226353698309002231321323397016765556207360503604309200058355292653) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2e362cf42dce9d13
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (1008162402409198511492497622878776425039223791167793678904458952627479064649689016739625009610986228718346106148378816691382287027531709360615160766612967253523 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3708353305406907487031181620004109128238421224919632218727851325539213715774681122327601107491578171386344363700547946322502681437498632593226094614230246993370317621625940899 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G012082F03AtanSeries.lo) = N3.frac (3708353305406907487031181620004109128238421224919632218727851325539213715774681122327601107491578171386344363700547946322502681437498632593226094614230246993370317621625940899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (1008162402549817674941481493857857552036550869501551310829244352998817423205516462470693220565226353698309002231321323397016765556207360503604309200058355292653 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3708353305420317975518254438910861184513663725208440944981044905543552318863250863791270026449325396370305811902350936962626696375405365762140060638904912850653661614276285533 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G012082F03AtanSeries.hi) = N3.frac (3708353305420317975518254438910861184513663725208440944981044905543552318863250863791270026449325396370305811902350936962626696375405365762140060638904912850653661614276285533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G012082F03AtanShifted.lo = N3.frac (3708353305406907487031181620004109128238421224919632218727851325539213715774681122327601107491578171386344363700547946322502681437498632593226094614230246993370317621625940899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dfa35bee3655a89d
  have hBridge21 : q11EdgeS005G012082F03AtanShifted.hi = N3.frac (3708353305420317975518254438910861184513663725208440944981044905543552318863250863791270026449325396370305811902350936962626696375405365762140060638904912850653661614276285533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1f8d60d12376d11e
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (3708353305406907487031181620004109128238421224919632218727851325539213715774681122327601107491578171386344363700547946322502681437498632593226094614230246993370317621625940899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3708353305406907487031181620004109128238421224919632218727851325539213715774681122327601107491578171386344363700547946322502681437498632593226094614230246993370317621625940899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G012082F03AtanSeries.lo) = q11EdgeS005G012082F03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (3708353305420317975518254438910861184513663725208440944981044905543552318863250863791270026449325396370305811902350936962626696375405365762140060638904912850653661614276285533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3708353305420317975518254438910861184513663725208440944981044905543552318863250863791270026449325396370305811902350936962626696375405365762140060638904912850653661614276285533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G012082F03AtanSeries.hi) = q11EdgeS005G012082F03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G012082F03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_9ea62434baef89a5 : q11EdgeS005G012082F03AtanPositive.lo = N3.frac (19453019673040178954454714188954537272415769088723485612906737421129064835321450788817335921250561955116371014095502157447602519084326729644963711339710031292831258117869726627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G012082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bd0e4cdf7cb63b13 : q11EdgeS005G012082F03AtanPositive.hi = N3.frac (19453019673053589443015511947827630183958383653959093941065730321615408365131157960118950013637833462762690912951715324467157379365496434513182773024939400915158193873151792221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G012082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082F03AtanPositive_exact : atanP q11EdgeS005G012082F03AtanMagnitude = q11EdgeS005G012082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G012082F03AtanMagnitude q11EdgeS005G012082F03AtanReduced q11EdgeS005G012082F03AtanShifted q11EdgeS005G012082F03AtanPositive
    q11EdgeS005G012082F03AtanReduced_exact q11EdgeS005G012082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G012082F03AtanMagnitude = N3.frac (3479982863867278367061) (894145147412500000000) := by simp only [q11EdgeS005G012082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (894145147412500000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 894145147412500000000 < (3479982863867278367061 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G012082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G012082F03AtanShifted.lo = N3.frac (3708353305406907487031181620004109128238421224919632218727851325539213715774681122327601107491578171386344363700547946322502681437498632593226094614230246993370317621625940899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dfa35bee3655a89d
  have hBridge24 : q11EdgeS005G012082F03AtanShifted.hi = N3.frac (3708353305420317975518254438910861184513663725208440944981044905543552318863250863791270026449325396370305811902350936962626696375405365762140060638904912850653661614276285533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1f8d60d12376d11e
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (3708353305420317975518254438910861184513663725208440944981044905543552318863250863791270026449325396370305811902350936962626696375405365762140060638904912850653661614276285533 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (19453019673040178954454714188954537272415769088723485612906737421129064835321450788817335921250561955116371014095502157447602519084326729644963711339710031292831258117869726627 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G012082F03AtanShifted.hi) = N3.frac (19453019673040178954454714188954537272415769088723485612906737421129064835321450788817335921250561955116371014095502157447602519084326729644963711339710031292831258117869726627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (3708353305406907487031181620004109128238421224919632218727851325539213715774681122327601107491578171386344363700547946322502681437498632593226094614230246993370317621625940899 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (19453019673053589443015511947827630183958383653959093941065730321615408365131157960118950013637833462762690912951715324467157379365496434513182773024939400915158193873151792221 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G012082F03AtanShifted.lo) = N3.frac (19453019673053589443015511947827630183958383653959093941065730321615408365131157960118950013637833462762690912951715324467157379365496434513182773024939400915158193873151792221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G012082F03AtanPositive.lo = N3.frac (19453019673040178954454714188954537272415769088723485612906737421129064835321450788817335921250561955116371014095502157447602519084326729644963711339710031292831258117869726627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9ea62434baef89a5
  have hBridge46 : q11EdgeS005G012082F03AtanPositive.hi = N3.frac (19453019673053589443015511947827630183958383653959093941065730321615408365131157960118950013637833462762690912951715324467157379365496434513182773024939400915158193873151792221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bd0e4cdf7cb63b13
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (19453019673040178954454714188954537272415769088723485612906737421129064835321450788817335921250561955116371014095502157447602519084326729644963711339710031292831258117869726627 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (19453019673040178954454714188954537272415769088723485612906737421129064835321450788817335921250561955116371014095502157447602519084326729644963711339710031292831258117869726627 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G012082F03AtanShifted.hi) = q11EdgeS005G012082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (19453019673053589443015511947827630183958383653959093941065730321615408365131157960118950013637833462762690912951715324467157379365496434513182773024939400915158193873151792221 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (19453019673053589443015511947827630183958383653959093941065730321615408365131157960118950013637833462762690912951715324467157379365496434513182773024939400915158193873151792221 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G012082F03AtanShifted.lo) = q11EdgeS005G012082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G012082F03AtanValue_exact : atanI q11EdgeS005G012082F03AtanArgument = q11EdgeS005G012082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G012082F03AtanArgument q11EdgeS005G012082F03AtanMagnitude q11EdgeS005G012082F03AtanPositive q11EdgeS005G012082F03AtanValue
    q11EdgeS005G012082F03AtanMagnitude_exact q11EdgeS005G012082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G012082F03AtanArgument = N3.frac (3479982863867278367061) (894145147412500000000) := by simp only [q11EdgeS005G012082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (894145147412500000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 894145147412500000000 ≤ (3479982863867278367061 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G012082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G012082F03AtanPositive.lo = N3.frac (19453019673040178954454714188954537272415769088723485612906737421129064835321450788817335921250561955116371014095502157447602519084326729644963711339710031292831258117869726627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9ea62434baef89a5
  have hBridge10 : q11EdgeS005G012082F03AtanPositive.hi = N3.frac (19453019673053589443015511947827630183958383653959093941065730321615408365131157960118950013637833462762690912951715324467157379365496434513182773024939400915158193873151792221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bd0e4cdf7cb63b13
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1450582485087 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (19453019673040178954454714188954537272415769088723485612906737421129064835321450788817335921250561955116371014095502157447602519084326729644963711339710031292831258117869726627 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10037671294527804699981120075389498212774778742631171667307820257622456907438256172126911085381371475776809270025892329105789840150984831045883548147729628872957197164899991552 rfl
  have hInt13 : (19453019673040178954454714188954537272415769088723485612906737421129064835321450788817335921250561955116371014095502157447602519084326729644963711339710031292831258117869726627 : Int) * 1099511627776 < ((1450582485087 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4707316698740366353493292913970422168385085353769813676919665709966577778466600360344779045500663800109359798626702010755229291959955921962834804378614563127042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS005G012082F03AtanPositive.lo) = N3.frac (1450582485087) 1099511627776 := root129_rdn_cert (1450582485087 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1450582485089 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (19453019673053589443015511947827630183958383653959093941065730321615408365131157960118950013637833462762690912951715324467157379365496434513182773024939400915158193873151792221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10037671408013805046193841663936897644785168497906447669647490809430133665271583016564966109970158687305260042288220839925921948993096161715063124988440922013317128443444330495 rfl
  have hInt17 : (19453019673053589443015511947827630183958383653959093941065730321615408365131157960118950013637833462762690912951715324467157379365496434513182773024939400915158193873151792221 : Int) * 1099511627776 ≤ (1450582485089 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4707316585254366007280571325423022736374695598494537674579995158158901020633273515906724020911876588580909026364373499935097183117844591293655227537903269986682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS005G012082F03AtanPositive.hi) = N3.frac (1450582485089) 1099511627776 := root129_rup_cert (1450582485089 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G012082F03AtanValue.lo = N3.frac (1450582485087) (1099511627776) := by simp only [q11EdgeS005G012082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G012082F03AtanValue.hi = N3.frac (1450582485089) (1099511627776) := by simp only [q11EdgeS005G012082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1450582485087 : Int) * 1099511627776 = (1450582485087 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G012082F03AtanPositive.lo) = q11EdgeS005G012082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1450582485089 : Int) * 1099511627776 = (1450582485089 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G012082F03AtanPositive.hi) = q11EdgeS005G012082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G012082F03 : EV := ⟨⟨((251185797597 : Rat) / 68719476736), ((2009486380783 : Rat) / 549755813888)⟩, ⟨((103195096799 : Rat) / 68719476736), ((3302243097573 : Rat) / 2199023255552)⟩, ⟨((1450582485087 : Rat) / 1099511627776), ((1450582485089 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G012082F03AtU_exact : edge q11EdgeS005G012082F03U q11EdgeS005G012082Y = q11EdgeS005G012082F03 := by
  refine q11Edge082_exact q11EdgeS005G012082F03U q11EdgeS005G012082Y q11EdgeS005G012082F03LogArgument q11EdgeS005G012082F03AtanArgument q11EdgeS005G012082F03LogValue q11EdgeS005G012082F03AtanValue q11EdgeS005G012082F03
    q11EdgeS005G012082F03LogArgument_exact q11EdgeS005G012082F03AtanArgument_exact q11EdgeS005G012082F03LogValue_exact q11EdgeS005G012082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G012082F03U = N3.frac (3479982863867278367061) (800359831592118445000) := by simp only [q11EdgeS005G012082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 800359831592118445000 ≤ (3479982863867278367061 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G012082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (160071966318423689 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 160071966318423689 ≤ (178829029482500000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G012082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G012082F03LogValue.lo = N3.frac (103195096799) (34359738368) := by simp only [q11EdgeS005G012082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G012082F03LogValue.hi = N3.frac (3302243097573) (1099511627776) := by simp only [q11EdgeS005G012082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (103195096799 : Int) * (68719476736 : Int) = (103195096799 : Int) * 2 * 34359738368 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082F03LogValue.lo) = N3.frac (103195096799) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (3302243097573 : Int) * (2199023255552 : Int) = (3302243097573 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082F03LogValue.hi) = N3.frac (3302243097573) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G012082F03AtanValue.lo = N3.frac (1450582485087) (1099511627776) := by simp only [q11EdgeS005G012082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G012082F03AtanValue.hi = N3.frac (1450582485089) (1099511627776) := by simp only [q11EdgeS005G012082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((103195096799 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (34475620063 : Int) * 68719476736 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082F03LogValue.lo) - (1 : Rat)) = N3.frac (34475620063) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (55000308827523461322133995520000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3479982863867278367061 : Int) * (34475620063 : Int) * (55000308827523461322133995520000 : Int) = (119974567040438939840654089944843 : Int) * 800359831592118445000 * 68719476736 := by decide +kernel
  have hBridge47 : (q11EdgeS005G012082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082F03LogValue.lo) - (1 : Rat))) = N3.frac (119974567040438939840654089944843) (55000308827523461322133995520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (160071966318423689 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (5500030882752346132213399552 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (178829029482500000 : Int) * (1450582485087 : Int) * (5500030882752346132213399552 : Int) = (8106445562263163736796171875 : Int) * 160071966318423689 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G012082Y * q11EdgeS005G012082F03AtanValue.lo) = N3.frac (8106445562263163736796171875) (5500030882752346132213399552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (55000308827523461322133995520000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (5500030882752346132213399552 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (55000308827523461322133995520000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((119974567040438939840654089944843 : Int) * 5500030882752346132213399552 + (8106445562263163736796171875 : Int) * 55000308827523461322133995520000) * (55000308827523461322133995520000 : Int) = (201039022663070577208615808694843 : Int) * 55000308827523461322133995520000 * 5500030882752346132213399552 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G012082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G012082Y * q11EdgeS005G012082F03AtanValue.lo)) = N3.frac (201039022663070577208615808694843) (55000308827523461322133995520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((3302243097573 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1103219842021 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082F03LogValue.hi) - (1 : Rat)) = N3.frac (1103219842021) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (1760009882480750762308287856640000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (3479982863867278367061 : Int) * (1103219842021 : Int) * (1760009882480750762308287856640000 : Int) = (3839186145311445989220267270070281 : Int) * 800359831592118445000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G012082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082F03LogValue.hi) - (1 : Rat))) = N3.frac (3839186145311445989220267270070281) (1760009882480750762308287856640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (160071966318423689 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (5500030882752346132213399552 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (178829029482500000 : Int) * (1450582485089 : Int) * (5500030882752346132213399552 : Int) = (8106445562274340551138828125 : Int) * 160071966318423689 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G012082Y * q11EdgeS005G012082F03AtanValue.hi) = N3.frac (8106445562274340551138828125) (5500030882752346132213399552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1760009882480750762308287856640000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (5500030882752346132213399552 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1760009882480750762308287856640000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((3839186145311445989220267270070281 : Int) * 5500030882752346132213399552 + (8106445562274340551138828125 : Int) * 1760009882480750762308287856640000) * (1760009882480750762308287856640000 : Int) = (6433248725239234965584692270070281 : Int) * 1760009882480750762308287856640000 * 5500030882752346132213399552 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G012082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G012082Y * q11EdgeS005G012082F03AtanValue.hi)) = N3.frac (6433248725239234965584692270070281) (1760009882480750762308287856640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (55000308827523461322133995520000 : Nat) := by decide +kernel
  have hInt79 : (4018972761552 : Int) * 55000308827523461322133995520000 ≤ (201039022663070577208615808694843 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (201039022663070577208615808694843 : Int) * 1099511627776 < ((4018972761552 : Int)+1) * 55000308827523461322133995520000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G012082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G012082Y * q11EdgeS005G012082F03AtanValue.lo))) = N3.frac (4018972761552) 1099511627776 := root129_rdn_cert (4018972761552 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1760009882480750762308287856640000 : Nat) := by decide +kernel
  have hInt83 : ((4018972761566 : Int)-1) * 1760009882480750762308287856640000 < (6433248725239234965584692270070281 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (6433248725239234965584692270070281 : Int) * 1099511627776 ≤ (4018972761566 : Int) * 1760009882480750762308287856640000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G012082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G012082Y * q11EdgeS005G012082F03AtanValue.hi))) = N3.frac (4018972761566) 1099511627776 := root129_rup_cert (4018972761566 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G012082F03.g.lo = N3.frac (251185797597) (68719476736) := by simp only [q11EdgeS005G012082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (4018972761552 : Int) * 68719476736 = (251185797597 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G012082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G012082Y * q11EdgeS005G012082F03AtanValue.lo))) = q11EdgeS005G012082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G012082F03.g.hi = N3.frac (2009486380783) (549755813888) := by simp only [q11EdgeS005G012082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (4018972761566 : Int) * 549755813888 = (2009486380783 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G012082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G012082Y * q11EdgeS005G012082F03AtanValue.hi))) = q11EdgeS005G012082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G012082F03.l.lo = N3.frac (103195096799) (68719476736) := by simp only [q11EdgeS005G012082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (103195096799 : Int) * 68719476736 = (103195096799 : Int) * 68719476736 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082F03LogValue.lo) = q11EdgeS005G012082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G012082F03.l.hi = N3.frac (3302243097573) (2199023255552) := by simp only [q11EdgeS005G012082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (3302243097573 : Int) * 2199023255552 = (3302243097573 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082F03LogValue.hi) = q11EdgeS005G012082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G012082F03.a.lo = N3.frac (1450582485087) (1099511627776) := by simp only [q11EdgeS005G012082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1450582485087 : Int) * 1099511627776 = (1450582485087 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G012082F03AtanValue.lo = q11EdgeS005G012082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G012082F03.a.hi = N3.frac (1450582485089) (1099511627776) := by simp only [q11EdgeS005G012082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (1450582485089 : Int) * 1099511627776 = (1450582485089 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G012082F03AtanValue.hi = q11EdgeS005G012082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G012082F03_exact : edge (q11EdgeS005G012082X + frequencyEdge 3) q11EdgeS005G012082Y = q11EdgeS005G012082F03 := by
  rw [q11EdgeS005G012082F03U_exact]
  exact q11EdgeS005G012082F03AtU_exact

end Li2Lean.P0.Q11Data
end
