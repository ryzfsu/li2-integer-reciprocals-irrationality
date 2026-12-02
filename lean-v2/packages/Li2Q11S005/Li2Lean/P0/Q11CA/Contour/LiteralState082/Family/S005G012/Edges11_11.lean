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

def q11EdgeS005G012082F02U : Rat := ((2679623032275159922061 : Rat) / 800359831592118445000)
def q11EdgeS005G012082F02LogArgument : Rat := ((7979875139740844108796830250612615594487721 : Rat) / 640575860026164198494969842909218025000000)
def q11EdgeS005G012082F02AtanArgument : Rat := ((2679623032275159922061 : Rat) / 894145147412500000000)
theorem q11EdgeS005G012082F02U_exact : q11EdgeS005G012082X + frequencyEdge 2 = q11EdgeS005G012082F02U := by
  have hBridge1 : q11EdgeS005G012082X = N3.frac (678723453294863809561) (800359831592118445000) := by simp only [q11EdgeS005G012082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((678723453294863809561 : Int) * 2 + (5 : Int) * 800359831592118445000) * (800359831592118445000 : Int) = (2679623032275159922061 : Int) * 800359831592118445000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G012082X + frequencyEdge 2) = N3.frac (2679623032275159922061) (800359831592118445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G012082F02U = N3.frac (2679623032275159922061) (800359831592118445000) := by simp only [q11EdgeS005G012082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2679623032275159922061 : Int) * 800359831592118445000 = (2679623032275159922061 : Int) * 800359831592118445000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G012082X + frequencyEdge 2) = q11EdgeS005G012082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G012082F02LogArgument_exact : q11EdgeS005G012082F02U ^ 2 + q11EdgeS005G012082Y ^ 2 = q11EdgeS005G012082F02LogArgument := by
  have hBridge1 : q11EdgeS005G012082F02U = N3.frac (2679623032275159922061) (800359831592118445000) := by simp only [q11EdgeS005G012082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (640575860026164198494969842909218025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2679623032275159922061 : Int) * (2679623032275159922061 : Int) * (640575860026164198494969842909218025000000 : Int) = (7180379595099522753351674000612615594487721 : Int) * 800359831592118445000 * 800359831592118445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082F02U * q11EdgeS005G012082F02U) = N3.frac (7180379595099522753351674000612615594487721) (640575860026164198494969842909218025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082F02U ^ 2) = (q11EdgeS005G012082F02U * q11EdgeS005G012082F02U) := pow_two q11EdgeS005G012082F02U
  have hBridge8 : (q11EdgeS005G012082F02U ^ 2) = N3.frac (7180379595099522753351674000612615594487721) (640575860026164198494969842909218025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((7180379595099522753351674000612615594487721 : Int) * 25623034401046567939798793716368721 + (31979821785652854217806250000000000 : Int) * 640575860026164198494969842909218025000000) * (640575860026164198494969842909218025000000 : Int) = (7979875139740844108796830250612615594487721 : Int) * 640575860026164198494969842909218025000000 * 25623034401046567939798793716368721 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G012082F02U ^ 2) + (q11EdgeS005G012082Y ^ 2)) = N3.frac (7979875139740844108796830250612615594487721) (640575860026164198494969842909218025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G012082F02LogArgument = N3.frac (7979875139740844108796830250612615594487721) (640575860026164198494969842909218025000000) := by simp only [q11EdgeS005G012082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (640575860026164198494969842909218025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (640575860026164198494969842909218025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (7979875139740844108796830250612615594487721 : Int) * 640575860026164198494969842909218025000000 = (7979875139740844108796830250612615594487721 : Int) * 640575860026164198494969842909218025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G012082F02U ^ 2) + (q11EdgeS005G012082Y ^ 2)) = q11EdgeS005G012082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G012082F02AtanArgument_exact : q11EdgeS005G012082F02U / q11EdgeS005G012082Y = q11EdgeS005G012082F02AtanArgument := by
  have hBridge1 : q11EdgeS005G012082F02U = N3.frac (2679623032275159922061) (800359831592118445000) := by simp only [q11EdgeS005G012082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082Y = N3.frac (178829029482500000) (160071966318423689) := by simp only [q11EdgeS005G012082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (160071966318423689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (178829029482500000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (2679623032275159922061 : Int) * 160071966318423689 * (894145147412500000000 : Int) = (2679623032275159922061 : Int) * 800359831592118445000 * (178829029482500000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082F02U / q11EdgeS005G012082Y) = N3.frac (2679623032275159922061) (894145147412500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G012082F02AtanArgument = N3.frac (2679623032275159922061) (894145147412500000000) := by simp only [q11EdgeS005G012082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2679623032275159922061 : Int) * 894145147412500000000 = (2679623032275159922061 : Int) * 894145147412500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G012082F02U / q11EdgeS005G012082Y) = q11EdgeS005G012082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G012082F02LogK : Int := 4
def q11EdgeS005G012082F02LogDown : Rat := ((428031149971 : Rat) / 549755813888)
def q11EdgeS005G012082F02LogUp : Rat := ((856062299943 : Rat) / 1099511627776)
def q11EdgeS005G012082F02LogY : Rat := ((-121724663917 : Rat) / 977786963859)
theorem q11EdgeS005G012082F02LogK_exact : logRed q11EdgeS005G012082F02LogArgument = q11EdgeS005G012082F02LogK := by
  have hBridge1 : q11EdgeS005G012082F02LogArgument = N3.frac (7979875139740844108796830250612615594487721) (640575860026164198494969842909218025000000) := by simp only [q11EdgeS005G012082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (640575860026164198494969842909218025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-311270112880718548715334183618652780977319 : Int) * 7979875139740844108796830250612615594487721 + (3877599501516835126569049503202972890765021 : Int) * 640575860026164198494969842909218025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G012082F02LogArgument.num = (7979875139740844108796830250612615594487721 : Int) ∧ q11EdgeS005G012082F02LogArgument.den = (640575860026164198494969842909218025000000 : Nat) := N3.canonical hInt2 (-311270112880718548715334183618652780977319) (3877599501516835126569049503202972890765021) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 7979875139740844108796830250612615594487721 := by decide +kernel
  have hInt6 : (7979875139740844108796830250612615594487721 : Nat) < 2 ^ (142 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 7979875139740844108796830250612615594487721 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 640575860026164198494969842909218025000000 := by decide +kernel
  have hInt9 : (640575860026164198494969842909218025000000 : Nat) < 2 ^ (138 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 640575860026164198494969842909218025000000 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (640575860026164198494969842909218025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (10249213760418627175919517486547488400000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7979875139740844108796830250612615594487721 : Int) * 1 * (10249213760418627175919517486547488400000000 : Int) = (7979875139740844108796830250612615594487721 : Int) * 640575860026164198494969842909218025000000 * (16 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G012082F02LogArgument / pow2z (4 : Int)) = N3.frac (7979875139740844108796830250612615594487721) (10249213760418627175919517486547488400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (10249213760418627175919517486547488400000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (7979875139740844108796830250612615594487721 : Int) * 3 ≤ (4 : Int) * 10249213760418627175919517486547488400000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G012082F02LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (10249213760418627175919517486547488400000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 10249213760418627175919517486547488400000000 ≤ (7979875139740844108796830250612615594487721 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G012082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 138 = 4 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G012082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G012082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 7979875139740844108796830250612615594487721 : Int) - (Nat.log2 640575860026164198494969842909218025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G012082F02LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS005G012082F02LogDown_exact : rdn (q11EdgeS005G012082F02LogArgument / pow2z q11EdgeS005G012082F02LogK) = q11EdgeS005G012082F02LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G012082F02LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G012082F02LogK]
  have hBridge8 : pow2z q11EdgeS005G012082F02LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082F02LogArgument = N3.frac (7979875139740844108796830250612615594487721) (640575860026164198494969842909218025000000) := by simp only [q11EdgeS005G012082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (640575860026164198494969842909218025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (10249213760418627175919517486547488400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7979875139740844108796830250612615594487721 : Int) * 1 * (10249213760418627175919517486547488400000000 : Int) = (7979875139740844108796830250612615594487721 : Int) * 640575860026164198494969842909218025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082F02LogArgument / pow2z q11EdgeS005G012082F02LogK) = N3.frac (7979875139740844108796830250612615594487721) (10249213760418627175919517486547488400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (10249213760418627175919517486547488400000000 : Nat) := by decide +kernel
  have hInt17 : (856062299942 : Int) * 10249213760418627175919517486547488400000000 ≤ (7979875139740844108796830250612615594487721 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (7979875139740844108796830250612615594487721 : Int) * 1099511627776 < ((856062299942 : Int)+1) * 10249213760418627175919517486547488400000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G012082F02LogArgument / pow2z q11EdgeS005G012082F02LogK)) = N3.frac (856062299942) 1099511627776 := root129_rdn_cert (856062299942 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G012082F02LogDown = N3.frac (428031149971) (549755813888) := by simp only [q11EdgeS005G012082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (856062299942 : Int) * 549755813888 = (428031149971 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G012082F02LogArgument / pow2z q11EdgeS005G012082F02LogK)) = q11EdgeS005G012082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G012082F02LogUp_exact : rup (q11EdgeS005G012082F02LogArgument / pow2z q11EdgeS005G012082F02LogK) = q11EdgeS005G012082F02LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G012082F02LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G012082F02LogK]
  have hBridge8 : pow2z q11EdgeS005G012082F02LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082F02LogArgument = N3.frac (7979875139740844108796830250612615594487721) (640575860026164198494969842909218025000000) := by simp only [q11EdgeS005G012082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (640575860026164198494969842909218025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (10249213760418627175919517486547488400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7979875139740844108796830250612615594487721 : Int) * 1 * (10249213760418627175919517486547488400000000 : Int) = (7979875139740844108796830250612615594487721 : Int) * 640575860026164198494969842909218025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082F02LogArgument / pow2z q11EdgeS005G012082F02LogK) = N3.frac (7979875139740844108796830250612615594487721) (10249213760418627175919517486547488400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (10249213760418627175919517486547488400000000 : Nat) := by decide +kernel
  have hInt17 : ((856062299943 : Int)-1) * 10249213760418627175919517486547488400000000 < (7979875139740844108796830250612615594487721 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (7979875139740844108796830250612615594487721 : Int) * 1099511627776 ≤ (856062299943 : Int) * 10249213760418627175919517486547488400000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G012082F02LogArgument / pow2z q11EdgeS005G012082F02LogK)) = N3.frac (856062299943) 1099511627776 := root129_rup_cert (856062299943 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G012082F02LogUp = N3.frac (856062299943) (1099511627776) := by simp only [q11EdgeS005G012082F02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (856062299943 : Int) * 1099511627776 = (856062299943 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G012082F02LogArgument / pow2z q11EdgeS005G012082F02LogK)) = q11EdgeS005G012082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G012082F02LogY_exact : logCoordinate q11EdgeS005G012082F02LogDown = q11EdgeS005G012082F02LogY := by
  have hBridge1 : q11EdgeS005G012082F02LogDown = N3.frac (428031149971) (549755813888) := by simp only [q11EdgeS005G012082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((428031149971 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-121724663917 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G012082F02LogDown - (1 : Rat)) = N3.frac (-121724663917) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((428031149971 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (977786963859 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G012082F02LogDown + (1 : Rat)) = N3.frac (977786963859) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (977786963859 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (977786963859 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-121724663917 : Int) * 549755813888 * (977786963859 : Int) = (-121724663917 : Int) * 549755813888 * (977786963859 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G012082F02LogDown - (1 : Rat)) / (q11EdgeS005G012082F02LogDown + (1 : Rat))) = N3.frac (-121724663917) (977786963859) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G012082F02LogDown = ((q11EdgeS005G012082F02LogDown - (1 : Rat)) / (q11EdgeS005G012082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G012082F02LogDown = N3.frac (-121724663917) (977786963859) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G012082F02LogY = N3.frac (-121724663917) (977786963859) := by simp only [q11EdgeS005G012082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (977786963859 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (977786963859 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-121724663917 : Int) * 977786963859 = (-121724663917 : Int) * 977786963859 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G012082F02LogDown = q11EdgeS005G012082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G012082F02LogH0 : Rat := ((103048255464979325042912392214306695261444091302860697634908264550838672451707775592183049660749917865101505152976171892004 : Rat) / 102513698670621562887345103612150220940187991335741077898351349735444443006646189484127178232834956792590086849700427169795)
def q11EdgeS005G012082F02LogH1 : Rat := ((36077520792642929727266958672572273979444891995163691661121958517072708895436065616393301407973881 : Rat) / 107224348813140859816717706594991692865165630708059957003642040803189300724987107980348836603213195)
def q11EdgeS005G012082F02LogH2 : Rat := ((22681622252918363746865153081802727068773375698411335482638682117896301344 : Rat) / 112151460024307330241987567285135626342388766873234219546805593576651824595)
def q11EdgeS005G012082F02LogH3 : Rat := ((3392482275334928451244098872169518683130582695565 : Rat) / 23460995799570324583699745165070626699689181672799)
def q11EdgeS005G012082F02LogH4 : Rat := ((394447883624813870738396 : Rat) / 3505580271206205031296897)
def q11EdgeS005G012082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G012082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G012082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G012082F02LogP1 : Rat := ((14816893805706601782889 : Rat) / 956067346692601372171881)
def q11EdgeS005G012082F02LogP2 : Rat := ((219540342049586665184479244284871913493186321 : Rat) / 914064771411830827936353707730024416871007078161)
def q11EdgeS005G012082F02LogP3 : Rat := ((3252905934217229259290818530860473248358394167220927835372066661369 : Rat) / 873907480708888287599903121702355529940691689921305606858225404493390841)
def q11EdgeS005G012082F02LogP4 : Rat := ((48197961787249510868938970128522296634623887020632230321283760395712078700636893221515041 : Rat) / 835514406336162544026371739701233970377914005517350314314093824440436109545354088158562363141921)
def q11EdgeS005G012082F02LogP5 : Rat := ((714144081453180771313748390707867530714476388374039763807488549327326237842031675688895014957353451784329933449 : Rat) / 798808041589258931589702106068703020313153179239540866740400127808657997454385892084107882333778884098104572854808523401)
def q11EdgeS005G012082F02LogP6 : Rat := ((10581397016865665049218245012598428780275706180680166783210030388046248914619696645435086096400778153805814658328296212732274116954161 : Rat) / 763714284838955954538415774958400624448023274789638640144947023727426267513348072788255553375890624088214806594148886442553615937684049982687281)
theorem q11EdgeS005G012082F02LogH6_exact : hsum (q11EdgeS005G012082F02LogY ^ 2) 6 0 = q11EdgeS005G012082F02LogH6 := by
  have hBridge1 : q11EdgeS005G012082F02LogY = N3.frac (-121724663917) (977786963859) := by simp only [q11EdgeS005G012082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (977786963859 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (977786963859 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (956067346692601372171881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-121724663917 : Int) * (-121724663917 : Int) * (956067346692601372171881 : Int) = (14816893805706601782889 : Int) * 977786963859 * 977786963859 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082F02LogY * q11EdgeS005G012082F02LogY) = N3.frac (14816893805706601782889) (956067346692601372171881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082F02LogY ^ 2) = (q11EdgeS005G012082F02LogY * q11EdgeS005G012082F02LogY) := pow_two q11EdgeS005G012082F02LogY
  have hBridge8 : (q11EdgeS005G012082F02LogY ^ 2) = N3.frac (14816893805706601782889) (956067346692601372171881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082F02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G012082F02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G012082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G012082F02LogH5_exact : hsum (q11EdgeS005G012082F02LogY ^ 2) 5 1 = q11EdgeS005G012082F02LogH5 := by
  have hBridge1 : q11EdgeS005G012082F02LogY = N3.frac (-121724663917) (977786963859) := by simp only [q11EdgeS005G012082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (977786963859 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (977786963859 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (956067346692601372171881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-121724663917 : Int) * (-121724663917 : Int) * (956067346692601372171881 : Int) = (14816893805706601782889 : Int) * 977786963859 * 977786963859 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082F02LogY * q11EdgeS005G012082F02LogY) = N3.frac (14816893805706601782889) (956067346692601372171881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082F02LogY ^ 2) = (q11EdgeS005G012082F02LogY * q11EdgeS005G012082F02LogY) := pow_two q11EdgeS005G012082F02LogY
  have hBridge8 : (q11EdgeS005G012082F02LogY ^ 2) = N3.frac (14816893805706601782889) (956067346692601372171881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082F02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G012082F02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G012082F02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G012082F02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (956067346692601372171881 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (14816893805706601782889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 956067346692601372171881 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G012082F02LogY ^ 2) * q11EdgeS005G012082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G012082F02LogY ^ 2) * q11EdgeS005G012082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G012082F02LogY ^ 2) * q11EdgeS005G012082F02LogH6)) = q11EdgeS005G012082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G012082F02LogY ^ 2) 5 0 q11EdgeS005G012082F02LogH6 q11EdgeS005G012082F02LogH5 q11EdgeS005G012082F02LogH6_exact hBridge32
theorem q11EdgeS005G012082F02LogH4_exact : hsum (q11EdgeS005G012082F02LogY ^ 2) 4 2 = q11EdgeS005G012082F02LogH4 := by
  have hBridge1 : q11EdgeS005G012082F02LogY = N3.frac (-121724663917) (977786963859) := by simp only [q11EdgeS005G012082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (977786963859 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (977786963859 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (956067346692601372171881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-121724663917 : Int) * (-121724663917 : Int) * (956067346692601372171881 : Int) = (14816893805706601782889 : Int) * 977786963859 * 977786963859 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082F02LogY * q11EdgeS005G012082F02LogY) = N3.frac (14816893805706601782889) (956067346692601372171881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082F02LogY ^ 2) = (q11EdgeS005G012082F02LogY * q11EdgeS005G012082F02LogY) := pow_two q11EdgeS005G012082F02LogY
  have hBridge8 : (q11EdgeS005G012082F02LogY ^ 2) = N3.frac (14816893805706601782889) (956067346692601372171881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082F02LogH4 = N3.frac (394447883624813870738396) (3505580271206205031296897) := by simp only [q11EdgeS005G012082F02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G012082F02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G012082F02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (956067346692601372171881 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (10516740813618615093890691 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (14816893805706601782889 : Int) * (1 : Int) * (10516740813618615093890691 : Int) = (14816893805706601782889 : Int) * 956067346692601372171881 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G012082F02LogY ^ 2) * q11EdgeS005G012082F02LogH5) = N3.frac (14816893805706601782889) (10516740813618615093890691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (10516740813618615093890691 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3505580271206205031296897 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 10516740813618615093890691 + (14816893805706601782889 : Int) * 9) * (3505580271206205031296897 : Int) = (394447883624813870738396 : Int) * 9 * 10516740813618615093890691 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G012082F02LogY ^ 2) * q11EdgeS005G012082F02LogH5)) = N3.frac (394447883624813870738396) (3505580271206205031296897) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3505580271206205031296897 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3505580271206205031296897 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (394447883624813870738396 : Int) * 3505580271206205031296897 = (394447883624813870738396 : Int) * 3505580271206205031296897 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G012082F02LogY ^ 2) * q11EdgeS005G012082F02LogH5)) = q11EdgeS005G012082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G012082F02LogY ^ 2) 4 1 q11EdgeS005G012082F02LogH5 q11EdgeS005G012082F02LogH4 q11EdgeS005G012082F02LogH5_exact hBridge32
theorem q11EdgeS005G012082F02LogH3_exact : hsum (q11EdgeS005G012082F02LogY ^ 2) 3 3 = q11EdgeS005G012082F02LogH3 := by
  have hBridge1 : q11EdgeS005G012082F02LogY = N3.frac (-121724663917) (977786963859) := by simp only [q11EdgeS005G012082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (977786963859 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (977786963859 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (956067346692601372171881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-121724663917 : Int) * (-121724663917 : Int) * (956067346692601372171881 : Int) = (14816893805706601782889 : Int) * 977786963859 * 977786963859 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082F02LogY * q11EdgeS005G012082F02LogY) = N3.frac (14816893805706601782889) (956067346692601372171881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082F02LogY ^ 2) = (q11EdgeS005G012082F02LogY * q11EdgeS005G012082F02LogY) := pow_two q11EdgeS005G012082F02LogY
  have hBridge8 : (q11EdgeS005G012082F02LogY ^ 2) = N3.frac (14816893805706601782889) (956067346692601372171881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082F02LogH3 = N3.frac (3392482275334928451244098872169518683130582695565) (23460995799570324583699745165070626699689181672799) := by simp only [q11EdgeS005G012082F02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G012082F02LogH4 = N3.frac (394447883624813870738396) (3505580271206205031296897) := by simp only [q11EdgeS005G012082F02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (956067346692601372171881 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3505580271206205031296897 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3351570828510046369099963595010089528527025953257 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (14816893805706601782889 : Int) * (394447883624813870738396 : Int) * (3351570828510046369099963595010089528527025953257 : Int) = (5844492403554583163447896737061307800508106044 : Int) * 956067346692601372171881 * 3505580271206205031296897 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G012082F02LogY ^ 2) * q11EdgeS005G012082F02LogH4) = N3.frac (5844492403554583163447896737061307800508106044) (3351570828510046369099963595010089528527025953257) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3351570828510046369099963595010089528527025953257 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (23460995799570324583699745165070626699689181672799 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3351570828510046369099963595010089528527025953257 + (5844492403554583163447896737061307800508106044 : Int) * 7) * (23460995799570324583699745165070626699689181672799 : Int) = (3392482275334928451244098872169518683130582695565 : Int) * 7 * 3351570828510046369099963595010089528527025953257 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G012082F02LogY ^ 2) * q11EdgeS005G012082F02LogH4)) = N3.frac (3392482275334928451244098872169518683130582695565) (23460995799570324583699745165070626699689181672799) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23460995799570324583699745165070626699689181672799 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (23460995799570324583699745165070626699689181672799 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3392482275334928451244098872169518683130582695565 : Int) * 23460995799570324583699745165070626699689181672799 = (3392482275334928451244098872169518683130582695565 : Int) * 23460995799570324583699745165070626699689181672799 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G012082F02LogY ^ 2) * q11EdgeS005G012082F02LogH4)) = q11EdgeS005G012082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G012082F02LogY ^ 2) 3 2 q11EdgeS005G012082F02LogH4 q11EdgeS005G012082F02LogH3 q11EdgeS005G012082F02LogH4_exact hBridge32
theorem q11EdgeS005G012082F02LogH2_exact : hsum (q11EdgeS005G012082F02LogY ^ 2) 2 4 = q11EdgeS005G012082F02LogH2 := by
  have hBridge1 : q11EdgeS005G012082F02LogY = N3.frac (-121724663917) (977786963859) := by simp only [q11EdgeS005G012082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (977786963859 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (977786963859 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (956067346692601372171881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-121724663917 : Int) * (-121724663917 : Int) * (956067346692601372171881 : Int) = (14816893805706601782889 : Int) * 977786963859 * 977786963859 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082F02LogY * q11EdgeS005G012082F02LogY) = N3.frac (14816893805706601782889) (956067346692601372171881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082F02LogY ^ 2) = (q11EdgeS005G012082F02LogY * q11EdgeS005G012082F02LogY) := pow_two q11EdgeS005G012082F02LogY
  have hBridge8 : (q11EdgeS005G012082F02LogY ^ 2) = N3.frac (14816893805706601782889) (956067346692601372171881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082F02LogH2 = N3.frac (22681622252918363746865153081802727068773375698411335482638682117896301344) (112151460024307330241987567285135626342388766873234219546805593576651824595) := by simp only [q11EdgeS005G012082F02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G012082F02LogH3 = N3.frac (3392482275334928451244098872169518683130582695565) (23460995799570324583699745165070626699689181672799) := by simp only [q11EdgeS005G012082F02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (956067346692601372171881 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (23460995799570324583699745165070626699689181672799 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (22430292004861466048397513457027125268477753374646843909361118715330364919 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (14816893805706601782889 : Int) * (3392482275334928451244098872169518683130582695565 : Int) * (22430292004861466048397513457027125268477753374646843909361118715330364919 : Int) = (50266049611379539693527924955120360059124464752898314655512680513187285 : Int) * 956067346692601372171881 * 23460995799570324583699745165070626699689181672799 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G012082F02LogY ^ 2) * q11EdgeS005G012082F02LogH3) = N3.frac (50266049611379539693527924955120360059124464752898314655512680513187285) (22430292004861466048397513457027125268477753374646843909361118715330364919) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (22430292004861466048397513457027125268477753374646843909361118715330364919 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (112151460024307330241987567285135626342388766873234219546805593576651824595 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 22430292004861466048397513457027125268477753374646843909361118715330364919 + (50266049611379539693527924955120360059124464752898314655512680513187285 : Int) * 5) * (112151460024307330241987567285135626342388766873234219546805593576651824595 : Int) = (22681622252918363746865153081802727068773375698411335482638682117896301344 : Int) * 5 * 22430292004861466048397513457027125268477753374646843909361118715330364919 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G012082F02LogY ^ 2) * q11EdgeS005G012082F02LogH3)) = N3.frac (22681622252918363746865153081802727068773375698411335482638682117896301344) (112151460024307330241987567285135626342388766873234219546805593576651824595) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (112151460024307330241987567285135626342388766873234219546805593576651824595 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (112151460024307330241987567285135626342388766873234219546805593576651824595 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (22681622252918363746865153081802727068773375698411335482638682117896301344 : Int) * 112151460024307330241987567285135626342388766873234219546805593576651824595 = (22681622252918363746865153081802727068773375698411335482638682117896301344 : Int) * 112151460024307330241987567285135626342388766873234219546805593576651824595 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G012082F02LogY ^ 2) * q11EdgeS005G012082F02LogH3)) = q11EdgeS005G012082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G012082F02LogY ^ 2) 2 3 q11EdgeS005G012082F02LogH3 q11EdgeS005G012082F02LogH2 q11EdgeS005G012082F02LogH3_exact hBridge32
theorem q11EdgeS005G012082F02LogH1_exact : hsum (q11EdgeS005G012082F02LogY ^ 2) 1 5 = q11EdgeS005G012082F02LogH1 := by
  have hBridge1 : q11EdgeS005G012082F02LogY = N3.frac (-121724663917) (977786963859) := by simp only [q11EdgeS005G012082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (977786963859 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (977786963859 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (956067346692601372171881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-121724663917 : Int) * (-121724663917 : Int) * (956067346692601372171881 : Int) = (14816893805706601782889 : Int) * 977786963859 * 977786963859 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082F02LogY * q11EdgeS005G012082F02LogY) = N3.frac (14816893805706601782889) (956067346692601372171881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082F02LogY ^ 2) = (q11EdgeS005G012082F02LogY * q11EdgeS005G012082F02LogY) := pow_two q11EdgeS005G012082F02LogY
  have hBridge8 : (q11EdgeS005G012082F02LogY ^ 2) = N3.frac (14816893805706601782889) (956067346692601372171881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082F02LogH1 = N3.frac (36077520792642929727266958672572273979444891995163691661121958517072708895436065616393301407973881) (107224348813140859816717706594991692865165630708059957003642040803189300724987107980348836603213195) := by simp only [q11EdgeS005G012082F02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G012082F02LogH2 = N3.frac (22681622252918363746865153081802727068773375698411335482638682117896301344) (112151460024307330241987567285135626342388766873234219546805593576651824595) := by simp only [q11EdgeS005G012082F02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (956067346692601372171881 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (112151460024307330241987567285135626342388766873234219546805593576651824595 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (107224348813140859816717706594991692865165630708059957003642040803189300724987107980348836603213195 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (14816893805706601782889 : Int) * (22681622252918363746865153081802727068773375698411335482638682117896301344 : Int) * (107224348813140859816717706594991692865165630708059957003642040803189300724987107980348836603213195 : Int) = (336071188262643121694389807575043024389681759143705993241278249342941987107029622943689206902816 : Int) * 956067346692601372171881 * 112151460024307330241987567285135626342388766873234219546805593576651824595 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G012082F02LogY ^ 2) * q11EdgeS005G012082F02LogH2) = N3.frac (336071188262643121694389807575043024389681759143705993241278249342941987107029622943689206902816) (107224348813140859816717706594991692865165630708059957003642040803189300724987107980348836603213195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (107224348813140859816717706594991692865165630708059957003642040803189300724987107980348836603213195 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (107224348813140859816717706594991692865165630708059957003642040803189300724987107980348836603213195 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 107224348813140859816717706594991692865165630708059957003642040803189300724987107980348836603213195 + (336071188262643121694389807575043024389681759143705993241278249342941987107029622943689206902816 : Int) * 3) * (107224348813140859816717706594991692865165630708059957003642040803189300724987107980348836603213195 : Int) = (36077520792642929727266958672572273979444891995163691661121958517072708895436065616393301407973881 : Int) * 3 * 107224348813140859816717706594991692865165630708059957003642040803189300724987107980348836603213195 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G012082F02LogY ^ 2) * q11EdgeS005G012082F02LogH2)) = N3.frac (36077520792642929727266958672572273979444891995163691661121958517072708895436065616393301407973881) (107224348813140859816717706594991692865165630708059957003642040803189300724987107980348836603213195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (107224348813140859816717706594991692865165630708059957003642040803189300724987107980348836603213195 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (107224348813140859816717706594991692865165630708059957003642040803189300724987107980348836603213195 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (36077520792642929727266958672572273979444891995163691661121958517072708895436065616393301407973881 : Int) * 107224348813140859816717706594991692865165630708059957003642040803189300724987107980348836603213195 = (36077520792642929727266958672572273979444891995163691661121958517072708895436065616393301407973881 : Int) * 107224348813140859816717706594991692865165630708059957003642040803189300724987107980348836603213195 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G012082F02LogY ^ 2) * q11EdgeS005G012082F02LogH2)) = q11EdgeS005G012082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G012082F02LogY ^ 2) 1 4 q11EdgeS005G012082F02LogH2 q11EdgeS005G012082F02LogH1 q11EdgeS005G012082F02LogH2_exact hBridge32
theorem q11EdgeS005G012082F02LogH0_exact : hsum (q11EdgeS005G012082F02LogY ^ 2) 0 6 = q11EdgeS005G012082F02LogH0 := by
  have hBridge1 : q11EdgeS005G012082F02LogY = N3.frac (-121724663917) (977786963859) := by simp only [q11EdgeS005G012082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (977786963859 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (977786963859 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (956067346692601372171881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-121724663917 : Int) * (-121724663917 : Int) * (956067346692601372171881 : Int) = (14816893805706601782889 : Int) * 977786963859 * 977786963859 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082F02LogY * q11EdgeS005G012082F02LogY) = N3.frac (14816893805706601782889) (956067346692601372171881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082F02LogY ^ 2) = (q11EdgeS005G012082F02LogY * q11EdgeS005G012082F02LogY) := pow_two q11EdgeS005G012082F02LogY
  have hBridge8 : (q11EdgeS005G012082F02LogY ^ 2) = N3.frac (14816893805706601782889) (956067346692601372171881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082F02LogH0 = N3.frac (103048255464979325042912392214306695261444091302860697634908264550838672451707775592183049660749917865101505152976171892004) (102513698670621562887345103612150220940187991335741077898351349735444443006646189484127178232834956792590086849700427169795) := by simp only [q11EdgeS005G012082F02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G012082F02LogH1 = N3.frac (36077520792642929727266958672572273979444891995163691661121958517072708895436065616393301407973881) (107224348813140859816717706594991692865165630708059957003642040803189300724987107980348836603213195) := by simp only [q11EdgeS005G012082F02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (956067346692601372171881 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (107224348813140859816717706594991692865165630708059957003642040803189300724987107980348836603213195 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (102513698670621562887345103612150220940187991335741077898351349735444443006646189484127178232834956792590086849700427169795 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (14816893805706601782889 : Int) * (36077520792642929727266958672572273979444891995163691661121958517072708895436065616393301407973881 : Int) * (102513698670621562887345103612150220940187991335741077898351349735444443006646189484127178232834956792590086849700427169795 : Int) = (534556794357762155567288602156474321256099967119619736556914815394229445061586108055871427914961072511418303275744722209 : Int) * 956067346692601372171881 * 107224348813140859816717706594991692865165630708059957003642040803189300724987107980348836603213195 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G012082F02LogY ^ 2) * q11EdgeS005G012082F02LogH1) = N3.frac (534556794357762155567288602156474321256099967119619736556914815394229445061586108055871427914961072511418303275744722209) (102513698670621562887345103612150220940187991335741077898351349735444443006646189484127178232834956792590086849700427169795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (102513698670621562887345103612150220940187991335741077898351349735444443006646189484127178232834956792590086849700427169795 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (102513698670621562887345103612150220940187991335741077898351349735444443006646189484127178232834956792590086849700427169795 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 102513698670621562887345103612150220940187991335741077898351349735444443006646189484127178232834956792590086849700427169795 + (534556794357762155567288602156474321256099967119619736556914815394229445061586108055871427914961072511418303275744722209 : Int) * 1) * (102513698670621562887345103612150220940187991335741077898351349735444443006646189484127178232834956792590086849700427169795 : Int) = (103048255464979325042912392214306695261444091302860697634908264550838672451707775592183049660749917865101505152976171892004 : Int) * 1 * 102513698670621562887345103612150220940187991335741077898351349735444443006646189484127178232834956792590086849700427169795 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G012082F02LogY ^ 2) * q11EdgeS005G012082F02LogH1)) = N3.frac (103048255464979325042912392214306695261444091302860697634908264550838672451707775592183049660749917865101505152976171892004) (102513698670621562887345103612150220940187991335741077898351349735444443006646189484127178232834956792590086849700427169795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (102513698670621562887345103612150220940187991335741077898351349735444443006646189484127178232834956792590086849700427169795 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (102513698670621562887345103612150220940187991335741077898351349735444443006646189484127178232834956792590086849700427169795 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (103048255464979325042912392214306695261444091302860697634908264550838672451707775592183049660749917865101505152976171892004 : Int) * 102513698670621562887345103612150220940187991335741077898351349735444443006646189484127178232834956792590086849700427169795 = (103048255464979325042912392214306695261444091302860697634908264550838672451707775592183049660749917865101505152976171892004 : Int) * 102513698670621562887345103612150220940187991335741077898351349735444443006646189484127178232834956792590086849700427169795 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G012082F02LogY ^ 2) * q11EdgeS005G012082F02LogH1)) = q11EdgeS005G012082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G012082F02LogY ^ 2) 0 5 q11EdgeS005G012082F02LogH1 q11EdgeS005G012082F02LogH0 q11EdgeS005G012082F02LogH1_exact hBridge32
theorem q11EdgeS005G012082F02LogP0_exact : (q11EdgeS005G012082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G012082F02LogP0 := by
  have hBridge1 : q11EdgeS005G012082F02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G012082F02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G012082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G012082F02LogP1_exact : (q11EdgeS005G012082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G012082F02LogP1 := by
  have hBridge1 : q11EdgeS005G012082F02LogP1 = N3.frac (14816893805706601782889) (956067346692601372171881) := by simp only [q11EdgeS005G012082F02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082F02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G012082F02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082F02LogY = N3.frac (-121724663917) (977786963859) := by simp only [q11EdgeS005G012082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (977786963859 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (977786963859 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (956067346692601372171881 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-121724663917 : Int) * (-121724663917 : Int) * (956067346692601372171881 : Int) = (14816893805706601782889 : Int) * 977786963859 * 977786963859 := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082F02LogY * q11EdgeS005G012082F02LogY) = N3.frac (14816893805706601782889) (956067346692601372171881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082F02LogY ^ 2) = (q11EdgeS005G012082F02LogY * q11EdgeS005G012082F02LogY) := pow_two q11EdgeS005G012082F02LogY
  have hBridge10 : (q11EdgeS005G012082F02LogY ^ 2) = N3.frac (14816893805706601782889) (956067346692601372171881) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (956067346692601372171881 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (956067346692601372171881 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (14816893805706601782889 : Int) * (956067346692601372171881 : Int) = (14816893805706601782889 : Int) * 1 * 956067346692601372171881 := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082F02LogP0 * (q11EdgeS005G012082F02LogY ^ 2)) = N3.frac (14816893805706601782889) (956067346692601372171881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (956067346692601372171881 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (956067346692601372171881 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (14816893805706601782889 : Int) * 956067346692601372171881 = (14816893805706601782889 : Int) * 956067346692601372171881 := by decide +kernel
  have hBridge19 : (q11EdgeS005G012082F02LogP0 * (q11EdgeS005G012082F02LogY ^ 2)) = q11EdgeS005G012082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082F02LogY ^ 2) 0 q11EdgeS005G012082F02LogP0 q11EdgeS005G012082F02LogP1 q11EdgeS005G012082F02LogP0_exact hBridge19
theorem q11EdgeS005G012082F02LogP2_exact : (q11EdgeS005G012082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G012082F02LogP2 := by
  have hBridge1 : q11EdgeS005G012082F02LogP2 = N3.frac (219540342049586665184479244284871913493186321) (914064771411830827936353707730024416871007078161) := by simp only [q11EdgeS005G012082F02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082F02LogP1 = N3.frac (14816893805706601782889) (956067346692601372171881) := by simp only [q11EdgeS005G012082F02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082F02LogY = N3.frac (-121724663917) (977786963859) := by simp only [q11EdgeS005G012082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (977786963859 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (977786963859 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (956067346692601372171881 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-121724663917 : Int) * (-121724663917 : Int) * (956067346692601372171881 : Int) = (14816893805706601782889 : Int) * 977786963859 * 977786963859 := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082F02LogY * q11EdgeS005G012082F02LogY) = N3.frac (14816893805706601782889) (956067346692601372171881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082F02LogY ^ 2) = (q11EdgeS005G012082F02LogY * q11EdgeS005G012082F02LogY) := pow_two q11EdgeS005G012082F02LogY
  have hBridge10 : (q11EdgeS005G012082F02LogY ^ 2) = N3.frac (14816893805706601782889) (956067346692601372171881) := hBridge9.trans hBridge8
  have hInt11 : (956067346692601372171881 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (956067346692601372171881 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (914064771411830827936353707730024416871007078161 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (14816893805706601782889 : Int) * (14816893805706601782889 : Int) * (914064771411830827936353707730024416871007078161 : Int) = (219540342049586665184479244284871913493186321 : Int) * 956067346692601372171881 * 956067346692601372171881 := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082F02LogP1 * (q11EdgeS005G012082F02LogY ^ 2)) = N3.frac (219540342049586665184479244284871913493186321) (914064771411830827936353707730024416871007078161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (914064771411830827936353707730024416871007078161 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (914064771411830827936353707730024416871007078161 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (219540342049586665184479244284871913493186321 : Int) * 914064771411830827936353707730024416871007078161 = (219540342049586665184479244284871913493186321 : Int) * 914064771411830827936353707730024416871007078161 := by decide +kernel
  have hBridge19 : (q11EdgeS005G012082F02LogP1 * (q11EdgeS005G012082F02LogY ^ 2)) = q11EdgeS005G012082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082F02LogY ^ 2) 1 q11EdgeS005G012082F02LogP1 q11EdgeS005G012082F02LogP2 q11EdgeS005G012082F02LogP1_exact hBridge19
theorem q11EdgeS005G012082F02LogP3_exact : (q11EdgeS005G012082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G012082F02LogP3 := by
  have hBridge1 : q11EdgeS005G012082F02LogP3 = N3.frac (3252905934217229259290818530860473248358394167220927835372066661369) (873907480708888287599903121702355529940691689921305606858225404493390841) := by simp only [q11EdgeS005G012082F02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082F02LogP2 = N3.frac (219540342049586665184479244284871913493186321) (914064771411830827936353707730024416871007078161) := by simp only [q11EdgeS005G012082F02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082F02LogY = N3.frac (-121724663917) (977786963859) := by simp only [q11EdgeS005G012082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (977786963859 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (977786963859 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (956067346692601372171881 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-121724663917 : Int) * (-121724663917 : Int) * (956067346692601372171881 : Int) = (14816893805706601782889 : Int) * 977786963859 * 977786963859 := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082F02LogY * q11EdgeS005G012082F02LogY) = N3.frac (14816893805706601782889) (956067346692601372171881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082F02LogY ^ 2) = (q11EdgeS005G012082F02LogY * q11EdgeS005G012082F02LogY) := pow_two q11EdgeS005G012082F02LogY
  have hBridge10 : (q11EdgeS005G012082F02LogY ^ 2) = N3.frac (14816893805706601782889) (956067346692601372171881) := hBridge9.trans hBridge8
  have hInt11 : (914064771411830827936353707730024416871007078161 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (956067346692601372171881 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (873907480708888287599903121702355529940691689921305606858225404493390841 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (219540342049586665184479244284871913493186321 : Int) * (14816893805706601782889 : Int) * (873907480708888287599903121702355529940691689921305606858225404493390841 : Int) = (3252905934217229259290818530860473248358394167220927835372066661369 : Int) * 914064771411830827936353707730024416871007078161 * 956067346692601372171881 := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082F02LogP2 * (q11EdgeS005G012082F02LogY ^ 2)) = N3.frac (3252905934217229259290818530860473248358394167220927835372066661369) (873907480708888287599903121702355529940691689921305606858225404493390841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (873907480708888287599903121702355529940691689921305606858225404493390841 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (873907480708888287599903121702355529940691689921305606858225404493390841 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3252905934217229259290818530860473248358394167220927835372066661369 : Int) * 873907480708888287599903121702355529940691689921305606858225404493390841 = (3252905934217229259290818530860473248358394167220927835372066661369 : Int) * 873907480708888287599903121702355529940691689921305606858225404493390841 := by decide +kernel
  have hBridge19 : (q11EdgeS005G012082F02LogP2 * (q11EdgeS005G012082F02LogY ^ 2)) = q11EdgeS005G012082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082F02LogY ^ 2) 2 q11EdgeS005G012082F02LogP2 q11EdgeS005G012082F02LogP3 q11EdgeS005G012082F02LogP2_exact hBridge19
theorem q11EdgeS005G012082F02LogP4_exact : (q11EdgeS005G012082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G012082F02LogP4 := by
  have hBridge1 : q11EdgeS005G012082F02LogP4 = N3.frac (48197961787249510868938970128522296634623887020632230321283760395712078700636893221515041) (835514406336162544026371739701233970377914005517350314314093824440436109545354088158562363141921) := by simp only [q11EdgeS005G012082F02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082F02LogP3 = N3.frac (3252905934217229259290818530860473248358394167220927835372066661369) (873907480708888287599903121702355529940691689921305606858225404493390841) := by simp only [q11EdgeS005G012082F02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082F02LogY = N3.frac (-121724663917) (977786963859) := by simp only [q11EdgeS005G012082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (977786963859 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (977786963859 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (956067346692601372171881 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-121724663917 : Int) * (-121724663917 : Int) * (956067346692601372171881 : Int) = (14816893805706601782889 : Int) * 977786963859 * 977786963859 := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082F02LogY * q11EdgeS005G012082F02LogY) = N3.frac (14816893805706601782889) (956067346692601372171881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082F02LogY ^ 2) = (q11EdgeS005G012082F02LogY * q11EdgeS005G012082F02LogY) := pow_two q11EdgeS005G012082F02LogY
  have hBridge10 : (q11EdgeS005G012082F02LogY ^ 2) = N3.frac (14816893805706601782889) (956067346692601372171881) := hBridge9.trans hBridge8
  have hInt11 : (873907480708888287599903121702355529940691689921305606858225404493390841 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (956067346692601372171881 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (835514406336162544026371739701233970377914005517350314314093824440436109545354088158562363141921 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3252905934217229259290818530860473248358394167220927835372066661369 : Int) * (14816893805706601782889 : Int) * (835514406336162544026371739701233970377914005517350314314093824440436109545354088158562363141921 : Int) = (48197961787249510868938970128522296634623887020632230321283760395712078700636893221515041 : Int) * 873907480708888287599903121702355529940691689921305606858225404493390841 * 956067346692601372171881 := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082F02LogP3 * (q11EdgeS005G012082F02LogY ^ 2)) = N3.frac (48197961787249510868938970128522296634623887020632230321283760395712078700636893221515041) (835514406336162544026371739701233970377914005517350314314093824440436109545354088158562363141921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (835514406336162544026371739701233970377914005517350314314093824440436109545354088158562363141921 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (835514406336162544026371739701233970377914005517350314314093824440436109545354088158562363141921 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (48197961787249510868938970128522296634623887020632230321283760395712078700636893221515041 : Int) * 835514406336162544026371739701233970377914005517350314314093824440436109545354088158562363141921 = (48197961787249510868938970128522296634623887020632230321283760395712078700636893221515041 : Int) * 835514406336162544026371739701233970377914005517350314314093824440436109545354088158562363141921 := by decide +kernel
  have hBridge19 : (q11EdgeS005G012082F02LogP3 * (q11EdgeS005G012082F02LogY ^ 2)) = q11EdgeS005G012082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082F02LogY ^ 2) 3 q11EdgeS005G012082F02LogP3 q11EdgeS005G012082F02LogP4 q11EdgeS005G012082F02LogP3_exact hBridge19
theorem q11EdgeS005G012082F02LogP5_exact : (q11EdgeS005G012082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G012082F02LogP5 := by
  have hBridge1 : q11EdgeS005G012082F02LogP5 = N3.frac (714144081453180771313748390707867530714476388374039763807488549327326237842031675688895014957353451784329933449) (798808041589258931589702106068703020313153179239540866740400127808657997454385892084107882333778884098104572854808523401) := by simp only [q11EdgeS005G012082F02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082F02LogP4 = N3.frac (48197961787249510868938970128522296634623887020632230321283760395712078700636893221515041) (835514406336162544026371739701233970377914005517350314314093824440436109545354088158562363141921) := by simp only [q11EdgeS005G012082F02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082F02LogY = N3.frac (-121724663917) (977786963859) := by simp only [q11EdgeS005G012082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (977786963859 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (977786963859 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (956067346692601372171881 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-121724663917 : Int) * (-121724663917 : Int) * (956067346692601372171881 : Int) = (14816893805706601782889 : Int) * 977786963859 * 977786963859 := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082F02LogY * q11EdgeS005G012082F02LogY) = N3.frac (14816893805706601782889) (956067346692601372171881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082F02LogY ^ 2) = (q11EdgeS005G012082F02LogY * q11EdgeS005G012082F02LogY) := pow_two q11EdgeS005G012082F02LogY
  have hBridge10 : (q11EdgeS005G012082F02LogY ^ 2) = N3.frac (14816893805706601782889) (956067346692601372171881) := hBridge9.trans hBridge8
  have hInt11 : (835514406336162544026371739701233970377914005517350314314093824440436109545354088158562363141921 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (956067346692601372171881 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (798808041589258931589702106068703020313153179239540866740400127808657997454385892084107882333778884098104572854808523401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (48197961787249510868938970128522296634623887020632230321283760395712078700636893221515041 : Int) * (14816893805706601782889 : Int) * (798808041589258931589702106068703020313153179239540866740400127808657997454385892084107882333778884098104572854808523401 : Int) = (714144081453180771313748390707867530714476388374039763807488549327326237842031675688895014957353451784329933449 : Int) * 835514406336162544026371739701233970377914005517350314314093824440436109545354088158562363141921 * 956067346692601372171881 := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082F02LogP4 * (q11EdgeS005G012082F02LogY ^ 2)) = N3.frac (714144081453180771313748390707867530714476388374039763807488549327326237842031675688895014957353451784329933449) (798808041589258931589702106068703020313153179239540866740400127808657997454385892084107882333778884098104572854808523401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (798808041589258931589702106068703020313153179239540866740400127808657997454385892084107882333778884098104572854808523401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (798808041589258931589702106068703020313153179239540866740400127808657997454385892084107882333778884098104572854808523401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (714144081453180771313748390707867530714476388374039763807488549327326237842031675688895014957353451784329933449 : Int) * 798808041589258931589702106068703020313153179239540866740400127808657997454385892084107882333778884098104572854808523401 = (714144081453180771313748390707867530714476388374039763807488549327326237842031675688895014957353451784329933449 : Int) * 798808041589258931589702106068703020313153179239540866740400127808657997454385892084107882333778884098104572854808523401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G012082F02LogP4 * (q11EdgeS005G012082F02LogY ^ 2)) = q11EdgeS005G012082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082F02LogY ^ 2) 4 q11EdgeS005G012082F02LogP4 q11EdgeS005G012082F02LogP5 q11EdgeS005G012082F02LogP4_exact hBridge19
theorem q11EdgeS005G012082F02LogP6_exact : (q11EdgeS005G012082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G012082F02LogP6 := by
  have hBridge1 : q11EdgeS005G012082F02LogP6 = N3.frac (10581397016865665049218245012598428780275706180680166783210030388046248914619696645435086096400778153805814658328296212732274116954161) (763714284838955954538415774958400624448023274789638640144947023727426267513348072788255553375890624088214806594148886442553615937684049982687281) := by simp only [q11EdgeS005G012082F02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082F02LogP5 = N3.frac (714144081453180771313748390707867530714476388374039763807488549327326237842031675688895014957353451784329933449) (798808041589258931589702106068703020313153179239540866740400127808657997454385892084107882333778884098104572854808523401) := by simp only [q11EdgeS005G012082F02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082F02LogY = N3.frac (-121724663917) (977786963859) := by simp only [q11EdgeS005G012082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (977786963859 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (977786963859 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (956067346692601372171881 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-121724663917 : Int) * (-121724663917 : Int) * (956067346692601372171881 : Int) = (14816893805706601782889 : Int) * 977786963859 * 977786963859 := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082F02LogY * q11EdgeS005G012082F02LogY) = N3.frac (14816893805706601782889) (956067346692601372171881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082F02LogY ^ 2) = (q11EdgeS005G012082F02LogY * q11EdgeS005G012082F02LogY) := pow_two q11EdgeS005G012082F02LogY
  have hBridge10 : (q11EdgeS005G012082F02LogY ^ 2) = N3.frac (14816893805706601782889) (956067346692601372171881) := hBridge9.trans hBridge8
  have hInt11 : (798808041589258931589702106068703020313153179239540866740400127808657997454385892084107882333778884098104572854808523401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (956067346692601372171881 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (763714284838955954538415774958400624448023274789638640144947023727426267513348072788255553375890624088214806594148886442553615937684049982687281 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (714144081453180771313748390707867530714476388374039763807488549327326237842031675688895014957353451784329933449 : Int) * (14816893805706601782889 : Int) * (763714284838955954538415774958400624448023274789638640144947023727426267513348072788255553375890624088214806594148886442553615937684049982687281 : Int) = (10581397016865665049218245012598428780275706180680166783210030388046248914619696645435086096400778153805814658328296212732274116954161 : Int) * 798808041589258931589702106068703020313153179239540866740400127808657997454385892084107882333778884098104572854808523401 * 956067346692601372171881 := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082F02LogP5 * (q11EdgeS005G012082F02LogY ^ 2)) = N3.frac (10581397016865665049218245012598428780275706180680166783210030388046248914619696645435086096400778153805814658328296212732274116954161) (763714284838955954538415774958400624448023274789638640144947023727426267513348072788255553375890624088214806594148886442553615937684049982687281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (763714284838955954538415774958400624448023274789638640144947023727426267513348072788255553375890624088214806594148886442553615937684049982687281 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (763714284838955954538415774958400624448023274789638640144947023727426267513348072788255553375890624088214806594148886442553615937684049982687281 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (10581397016865665049218245012598428780275706180680166783210030388046248914619696645435086096400778153805814658328296212732274116954161 : Int) * 763714284838955954538415774958400624448023274789638640144947023727426267513348072788255553375890624088214806594148886442553615937684049982687281 = (10581397016865665049218245012598428780275706180680166783210030388046248914619696645435086096400778153805814658328296212732274116954161 : Int) * 763714284838955954538415774958400624448023274789638640144947023727426267513348072788255553375890624088214806594148886442553615937684049982687281 := by decide +kernel
  have hBridge19 : (q11EdgeS005G012082F02LogP5 * (q11EdgeS005G012082F02LogY ^ 2)) = q11EdgeS005G012082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082F02LogY ^ 2) 5 q11EdgeS005G012082F02LogP5 q11EdgeS005G012082F02LogP6 q11EdgeS005G012082F02LogP5_exact hBridge19
def q11EdgeS005G012082F02LogPositive : QI := ⟨((2773309713259 : Rat) / 1099511627776), ((2773309713269 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G012082F02LogPositive_exact : logPos q11EdgeS005G012082F02LogArgument q11EdgeS005G012082F02LogK = q11EdgeS005G012082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G012082F02LogArgument q11EdgeS005G012082F02LogK q11EdgeS005G012082F02LogDown q11EdgeS005G012082F02LogUp q11EdgeS005G012082F02LogY q11EdgeS005G012082F02LogH0 q11EdgeS005G012082F02LogP6 q11EdgeS005G012082F02LogPositive
    q11EdgeS005G012082F02LogDown_exact q11EdgeS005G012082F02LogUp_exact q11EdgeS005G012082F02LogY_exact q11EdgeS005G012082F02LogH0_exact q11EdgeS005G012082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G012082F02LogDown = N3.frac (428031149971) (549755813888) := by simp only [q11EdgeS005G012082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G012082F02LogUp = N3.frac (856062299943) (1099511627776) := by simp only [q11EdgeS005G012082F02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G012082F02LogY = N3.frac (-121724663917) (977786963859) := by simp only [q11EdgeS005G012082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G012082F02LogH0 = N3.frac (103048255464979325042912392214306695261444091302860697634908264550838672451707775592183049660749917865101505152976171892004) (102513698670621562887345103612150220940187991335741077898351349735444443006646189484127178232834956792590086849700427169795) := by simp only [q11EdgeS005G012082F02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G012082F02LogP6 = N3.frac (10581397016865665049218245012598428780275706180680166783210030388046248914619696645435086096400778153805814658328296212732274116954161) (763714284838955954538415774958400624448023274789638640144947023727426267513348072788255553375890624088214806594148886442553615937684049982687281) := by simp only [q11EdgeS005G012082F02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (428031149971 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G012082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (977786963859 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-121724663917 : Int) * 1 < (0 : Int) * 977786963859 := by decide +kernel
  have hBridge16 : q11EdgeS005G012082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G012082F02LogY) = N3.frac (121724663917) (977786963859) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-121724663917) (977786963859))
  have hInt18 : (977786963859 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (102513698670621562887345103612150220940187991335741077898351349735444443006646189484127178232834956792590086849700427169795 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (100236558177103462455994602514074138435722460484866066469976974879454884805441942973916327076908645384468109809509702746049205321438905 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-121724663917 : Int) * (103048255464979325042912392214306695261444091302860697634908264550838672451707775592183049660749917865101505152976171892004 : Int) * (100236558177103462455994602514074138435722460484866066469976974879454884805441942973916327076908645384468109809509702746049205321438905 : Int) = (-12543514263707766904202012545160969919862218461926181080277365269576562364670575396654137372298904618314834857836868195863408919619668 : Int) * 977786963859 * 102513698670621562887345103612150220940187991335741077898351349735444443006646189484127178232834956792590086849700427169795 := by decide +kernel
  have hBridge22 : (q11EdgeS005G012082F02LogY * q11EdgeS005G012082F02LogH0) = N3.frac (-12543514263707766904202012545160969919862218461926181080277365269576562364670575396654137372298904618314834857836868195863408919619668) (100236558177103462455994602514074138435722460484866066469976974879454884805441942973916327076908645384468109809509702746049205321438905) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (100236558177103462455994602514074138435722460484866066469976974879454884805441942973916327076908645384468109809509702746049205321438905 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (100236558177103462455994602514074138435722460484866066469976974879454884805441942973916327076908645384468109809509702746049205321438905 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-12543514263707766904202012545160969919862218461926181080277365269576562364670575396654137372298904618314834857836868195863408919619668 : Int) * (100236558177103462455994602514074138435722460484866066469976974879454884805441942973916327076908645384468109809509702746049205321438905 : Int) = (-25087028527415533808404025090321939839724436923852362160554730539153124729341150793308274744597809236629669715673736391726817839239336 : Int) * 1 * 100236558177103462455994602514074138435722460484866066469976974879454884805441942973916327076908645384468109809509702746049205321438905 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G012082F02LogY * q11EdgeS005G012082F02LogH0)) = N3.frac (-25087028527415533808404025090321939839724436923852362160554730539153124729341150793308274744597809236629669715673736391726817839239336) (100236558177103462455994602514074138435722460484866066469976974879454884805441942973916327076908645384468109809509702746049205321438905) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (977786963859 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (763714284838955954538415774958400624448023274789638640144947023727426267513348072788255553375890624088214806594148886442553615937684049982687281 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (746749871828430257555546792376365148605602365610727222859077222010838563300161337847497334128408011097280245923101732108870267546530040576582598002845977379 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (121724663917 : Int) * (10581397016865665049218245012598428780275706180680166783210030388046248914619696645435086096400778153805814658328296212732274116954161 : Int) * (746749871828430257555546792376365148605602365610727222859077222010838563300161337847497334128408011097280245923101732108870267546530040576582598002845977379 : Int) = (1288016995650319458852784137743105174161320573443132980153747947408286743384608602034078167324344184109288523765404041546060003185363199419708637 : Int) * 977786963859 * 763714284838955954538415774958400624448023274789638640144947023727426267513348072788255553375890624088214806594148886442553615937684049982687281 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G012082F02LogY) * q11EdgeS005G012082F02LogP6) = N3.frac (1288016995650319458852784137743105174161320573443132980153747947408286743384608602034078167324344184109288523765404041546060003185363199419708637) (746749871828430257555546792376365148605602365610727222859077222010838563300161337847497334128408011097280245923101732108870267546530040576582598002845977379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (977786963859 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (977786963859 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (956067346692601372171881 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-121724663917 : Int) * (-121724663917 : Int) * (956067346692601372171881 : Int) = (14816893805706601782889 : Int) * 977786963859 * 977786963859 := by decide +kernel
  have hBridge37 : (q11EdgeS005G012082F02LogY * q11EdgeS005G012082F02LogY) = N3.frac (14816893805706601782889) (956067346692601372171881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G012082F02LogY ^ 2) = (q11EdgeS005G012082F02LogY * q11EdgeS005G012082F02LogY) := pow_two q11EdgeS005G012082F02LogY
  have hBridge39 : (q11EdgeS005G012082F02LogY ^ 2) = N3.frac (14816893805706601782889) (956067346692601372171881) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (956067346692601372171881 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (956067346692601372171881 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 956067346692601372171881 - (14816893805706601782889 : Int) * 1) * (956067346692601372171881 : Int) = (941250452886894770388992 : Int) * 1 * 956067346692601372171881 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G012082F02LogY ^ 2)) = N3.frac (941250452886894770388992) (956067346692601372171881) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (746749871828430257555546792376365148605602365610727222859077222010838563300161337847497334128408011097280245923101732108870267546530040576582598002845977379 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (956067346692601372171881 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (735176928156017215609363352458234420907359449895989217077473780933793645241787236996089415977375665565721927787196586093553192133441438502336879444862435328 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (941250452886894770388992 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1288016995650319458852784137743105174161320573443132980153747947408286743384608602034078167324344184109288523765404041546060003185363199419708637 : Int) * 956067346692601372171881 * (735176928156017215609363352458234420907359449895989217077473780933793645241787236996089415977375665565721927787196586093553192133441438502336879444862435328 : Int) = (1288016995650319458852784137743105174161320573443132980153747947408286743384608602034078167324344184109288523765404041546060003185363199419708637 : Int) * 746749871828430257555546792376365148605602365610727222859077222010838563300161337847497334128408011097280245923101732108870267546530040576582598002845977379 * (941250452886894770388992 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G012082F02LogY) * q11EdgeS005G012082F02LogP6) / ((1 : Rat) - (q11EdgeS005G012082F02LogY ^ 2))) = N3.frac (1288016995650319458852784137743105174161320573443132980153747947408286743384608602034078167324344184109288523765404041546060003185363199419708637) (735176928156017215609363352458234420907359449895989217077473780933793645241787236996089415977375665565721927787196586093553192133441438502336879444862435328) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (735176928156017215609363352458234420907359449895989217077473780933793645241787236996089415977375665565721927787196586093553192133441438502336879444862435328 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (367588464078008607804681676229117210453679724947994608538736890466896822620893618498044707988687832782860963893598293046776596066720719251168439722431217664 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (1288016995650319458852784137743105174161320573443132980153747947408286743384608602034078167324344184109288523765404041546060003185363199419708637 : Int) * (367588464078008607804681676229117210453679724947994608538736890466896822620893618498044707988687832782860963893598293046776596066720719251168439722431217664 : Int) = (1288016995650319458852784137743105174161320573443132980153747947408286743384608602034078167324344184109288523765404041546060003185363199419708637 : Int) * 1 * 735176928156017215609363352458234420907359449895989217077473780933793645241787236996089415977375665565721927787196586093553192133441438502336879444862435328 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G012082F02LogY) * q11EdgeS005G012082F02LogP6) / ((1 : Rat) - (q11EdgeS005G012082F02LogY ^ 2)))) = N3.frac (1288016995650319458852784137743105174161320573443132980153747947408286743384608602034078167324344184109288523765404041546060003185363199419708637) (367588464078008607804681676229117210453679724947994608538736890466896822620893618498044707988687832782860963893598293046776596066720719251168439722431217664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS005G012082F02LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS005G012082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G012082F02LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G012082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((856062299943 : Int) * 549755813888 - (428031149971 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge71 : (q11EdgeS005G012082F02LogUp - q11EdgeS005G012082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (856062299942 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (428031149971 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 549755813888 * (856062299942 : Int) = (1 : Int) * 1099511627776 * (428031149971 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G012082F02LogUp - q11EdgeS005G012082F02LogDown) / q11EdgeS005G012082F02LogDown) = N3.frac (1) (856062299942) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (100236558177103462455994602514074138435722460484866066469976974879454884805441942973916327076908645384468109809509702746049205321438905 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (367588464078008607804681676229117210453679724947994608538736890466896822620893618498044707988687832782860963893598293046776596066720719251168439722431217664 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (141521558670033314004802445348210126024666694104977924287413702829755276709044043121747212575644815621401471099035342823008989485687476911699849293136018800640 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-25087028527415533808404025090321939839724436923852362160554730539153124729341150793308274744597809236629669715673736391726817839239336 : Int) * 367588464078008607804681676229117210453679724947994608538736890466896822620893618498044707988687832782860963893598293046776596066720719251168439722431217664 - (1288016995650319458852784137743105174161320573443132980153747947408286743384608602034078167324344184109288523765404041546060003185363199419708637 : Int) * 100236558177103462455994602514074138435722460484866066469976974879454884805441942973916327076908645384468109809509702746049205321438905) * (141521558670033314004802445348210126024666694104977924287413702829755276709044043121747212575644815621401471099035342823008989485687476911699849293136018800640 : Int) = (-35419765445020366535144165942537824782648253089145526674750815863770919796048332606050309298445928044847232637927706138862463554884581735778172134167749509213 : Int) * 100236558177103462455994602514074138435722460484866066469976974879454884805441942973916327076908645384468109809509702746049205321438905 * 367588464078008607804681676229117210453679724947994608538736890466896822620893618498044707988687832782860963893598293046776596066720719251168439722431217664 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G012082F02LogY * q11EdgeS005G012082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G012082F02LogY) * q11EdgeS005G012082F02LogP6) / ((1 : Rat) - (q11EdgeS005G012082F02LogY ^ 2))))) = N3.frac (-35419765445020366535144165942537824782648253089145526674750815863770919796048332606050309298445928044847232637927706138862463554884581735778172134167749509213) (141521558670033314004802445348210126024666694104977924287413702829755276709044043121747212575644815621401471099035342823008989485687476911699849293136018800640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G012082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (141521558670033314004802445348210126024666694104977924287413702829755276709044043121747212575644815621401471099035342823008989485687476911699849293136018800640 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (13496547572139102364044422659703266718355817232606689862004633219695594473747639000105592019619447290554186925796064646054171513146159831209168366731264000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-35419765445020366535144165942537824782648253089145526674750815863770919796048332606050309298445928044847232637927706138862463554884581735778172134167749509213 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 141521558670033314004802445348210126024666694104977924287413702829755276709044043121747212575644815621401471099035342823008989485687476911699849293136018800640) * (13496547572139102364044422659703266718355817232606689862004633219695594473747639000105592019619447290554186925796064646054171513146159831209168366731264000000000000000000000 : Int) = (34042483527880624173494416420249380260559851650434969603841006217548532585782807436126335126169087282451354592164414949460843038628089307117878136712685817972055426327474227 : Int) * 141521558670033314004802445348210126024666694104977924287413702829755276709044043121747212575644815621401471099035342823008989485687476911699849293136018800640 * 250000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G012082F02LogY * q11EdgeS005G012082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G012082F02LogY) * q11EdgeS005G012082F02LogP6) / ((1 : Rat) - (q11EdgeS005G012082F02LogY ^ 2))))) + ((q11EdgeS005G012082F02LogK : Rat) * L2.lo)) = N3.frac (34042483527880624173494416420249380260559851650434969603841006217548532585782807436126335126169087282451354592164414949460843038628089307117878136712685817972055426327474227) (13496547572139102364044422659703266718355817232606689862004633219695594473747639000105592019619447290554186925796064646054171513146159831209168366731264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (100236558177103462455994602514074138435722460484866066469976974879454884805441942973916327076908645384468109809509702746049205321438905 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (367588464078008607804681676229117210453679724947994608538736890466896822620893618498044707988687832782860963893598293046776596066720719251168439722431217664 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (141521558670033314004802445348210126024666694104977924287413702829755276709044043121747212575644815621401471099035342823008989485687476911699849293136018800640 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-25087028527415533808404025090321939839724436923852362160554730539153124729341150793308274744597809236629669715673736391726817839239336 : Int) * 367588464078008607804681676229117210453679724947994608538736890466896822620893618498044707988687832782860963893598293046776596066720719251168439722431217664 + (1288016995650319458852784137743105174161320573443132980153747947408286743384608602034078167324344184109288523765404041546060003185363199419708637 : Int) * 100236558177103462455994602514074138435722460484866066469976974879454884805441942973916327076908645384468109809509702746049205321438905) * (141521558670033314004802445348210126024666694104977924287413702829755276709044043121747212575644815621401471099035342823008989485687476911699849293136018800640 : Int) = (-35419765444028593448493419959221180996586062105041309833199603469052533876543951813644160674879687856007487616163553975563102442894115533325442470614573858723 : Int) * 100236558177103462455994602514074138435722460484866066469976974879454884805441942973916327076908645384468109809509702746049205321438905 * 367588464078008607804681676229117210453679724947994608538736890466896822620893618498044707988687832782860963893598293046776596066720719251168439722431217664 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G012082F02LogY * q11EdgeS005G012082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G012082F02LogY) * q11EdgeS005G012082F02LogP6) / ((1 : Rat) - (q11EdgeS005G012082F02LogY ^ 2))))) = N3.frac (-35419765444028593448493419959221180996586062105041309833199603469052533876543951813644160674879687856007487616163553975563102442894115533325442470614573858723) (141521558670033314004802445348210126024666694104977924287413702829755276709044043121747212575644815621401471099035342823008989485687476911699849293136018800640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (141521558670033314004802445348210126024666694104977924287413702829755276709044043121747212575644815621401471099035342823008989485687476911699849293136018800640 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (856062299942 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (141521558670033314004802445348210126024666694104977924287413702829755276709044043121747212575644815621401471099035342823008989485687476911699849293136018800640 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-35419765444028593448493419959221180996586062105041309833199603469052533876543951813644160674879687856007487616163553975563102442894115533325442470614573858723 : Int) * 856062299942 + (1 : Int) * 141521558670033314004802445348210126024666694104977924287413702829755276709044043121747212575644815621401471099035342823008989485687476911699849293136018800640) * (141521558670033314004802445348210126024666694104977924287413702829755276709044043121747212575644815621401471099035342823008989485687476911699849293136018800640 : Int) = (-35419765443863276556627463832274546504317082468189800879888185078615907979719527260986181615206215495366555043220468454416178553067953844981492672993946320803 : Int) * 141521558670033314004802445348210126024666694104977924287413702829755276709044043121747212575644815621401471099035342823008989485687476911699849293136018800640 * 856062299942 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G012082F02LogY * q11EdgeS005G012082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G012082F02LogY) * q11EdgeS005G012082F02LogP6) / ((1 : Rat) - (q11EdgeS005G012082F02LogY ^ 2))))) + ((q11EdgeS005G012082F02LogUp - q11EdgeS005G012082F02LogDown) / q11EdgeS005G012082F02LogDown)) = N3.frac (-35419765443863276556627463832274546504317082468189800879888185078615907979719527260986181615206215495366555043220468454416178553067953844981492672993946320803) (141521558670033314004802445348210126024666694104977924287413702829755276709044043121747212575644815621401471099035342823008989485687476911699849293136018800640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G012082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (141521558670033314004802445348210126024666694104977924287413702829755276709044043121747212575644815621401471099035342823008989485687476911699849293136018800640 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (13496547572139102364044422659703266718355817232606689862004633219695594473747639000105592019619447290554186925796064646054171513146159831209168366731264000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-35419765443863276556627463832274546504317082468189800879888185078615907979719527260986181615206215495366555043220468454416178553067953844981492672993946320803 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 141521558670033314004802445348210126024666694104977924287413702829755276709044043121747212575644815621401471099035342823008989485687476911699849293136018800640) * (13496547572139102364044422659703266718355817232606689862004633219695594473747639000105592019619447290554186925796064646054171513146159831209168366731264000000000000000000000 : Int) = (34042483527990972872976646448873286542445988697472911183560673419694578605668677430898592815652337778549650418600440277804414786046757030019099928849503091689630442079555533 : Int) * 141521558670033314004802445348210126024666694104977924287413702829755276709044043121747212575644815621401471099035342823008989485687476911699849293136018800640 * 125000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G012082F02LogY * q11EdgeS005G012082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G012082F02LogY) * q11EdgeS005G012082F02LogP6) / ((1 : Rat) - (q11EdgeS005G012082F02LogY ^ 2))))) + ((q11EdgeS005G012082F02LogUp - q11EdgeS005G012082F02LogDown) / q11EdgeS005G012082F02LogDown)) + ((q11EdgeS005G012082F02LogK : Rat) * L2.hi)) = N3.frac (34042483527990972872976646448873286542445988697472911183560673419694578605668677430898592815652337778549650418600440277804414786046757030019099928849503091689630442079555533) (13496547572139102364044422659703266718355817232606689862004633219695594473747639000105592019619447290554186925796064646054171513146159831209168366731264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (13496547572139102364044422659703266718355817232606689862004633219695594473747639000105592019619447290554186925796064646054171513146159831209168366731264000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (2773309713259 : Int) * 13496547572139102364044422659703266718355817232606689862004633219695594473747639000105592019619447290554186925796064646054171513146159831209168366731264000000000000000000000 ≤ (34042483527880624173494416420249380260559851650434969603841006217548532585782807436126335126169087282451354592164414949460843038628089307117878136712685817972055426327474227 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (34042483527880624173494416420249380260559851650434969603841006217548532585782807436126335126169087282451354592164414949460843038628089307117878136712685817972055426327474227 : Int) * 1099511627776 < ((2773309713259 : Int)+1) * 13496547572139102364044422659703266718355817232606689862004633219695594473747639000105592019619447290554186925796064646054171513146159831209168366731264000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G012082F02LogY * q11EdgeS005G012082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G012082F02LogY) * q11EdgeS005G012082F02LogP6) / ((1 : Rat) - (q11EdgeS005G012082F02LogY ^ 2))))) + ((q11EdgeS005G012082F02LogK : Rat) * L2.lo))) = N3.frac (2773309713259) 1099511627776 := root129_rdn_cert (2773309713259 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (13496547572139102364044422659703266718355817232606689862004633219695594473747639000105592019619447290554186925796064646054171513146159831209168366731264000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((2773309713269 : Int)-1) * 13496547572139102364044422659703266718355817232606689862004633219695594473747639000105592019619447290554186925796064646054171513146159831209168366731264000000000000000000000 < (34042483527990972872976646448873286542445988697472911183560673419694578605668677430898592815652337778549650418600440277804414786046757030019099928849503091689630442079555533 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (34042483527990972872976646448873286542445988697472911183560673419694578605668677430898592815652337778549650418600440277804414786046757030019099928849503091689630442079555533 : Int) * 1099511627776 ≤ (2773309713269 : Int) * 13496547572139102364044422659703266718355817232606689862004633219695594473747639000105592019619447290554186925796064646054171513146159831209168366731264000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G012082F02LogY * q11EdgeS005G012082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G012082F02LogY) * q11EdgeS005G012082F02LogP6) / ((1 : Rat) - (q11EdgeS005G012082F02LogY ^ 2))))) + ((q11EdgeS005G012082F02LogUp - q11EdgeS005G012082F02LogDown) / q11EdgeS005G012082F02LogDown)) + ((q11EdgeS005G012082F02LogK : Rat) * L2.hi))) = N3.frac (2773309713269) 1099511627776 := root129_rup_cert (2773309713269 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G012082F02LogPositive.lo = N3.frac (2773309713259) (1099511627776) := by simp only [q11EdgeS005G012082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G012082F02LogPositive.hi = N3.frac (2773309713269) (1099511627776) := by simp only [q11EdgeS005G012082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (2773309713259 : Int) * 1099511627776 = (2773309713259 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G012082F02LogY * q11EdgeS005G012082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G012082F02LogY) * q11EdgeS005G012082F02LogP6) / ((1 : Rat) - (q11EdgeS005G012082F02LogY ^ 2))))) + ((q11EdgeS005G012082F02LogK : Rat) * L2.lo))) = q11EdgeS005G012082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (2773309713269 : Int) * 1099511627776 = (2773309713269 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G012082F02LogY * q11EdgeS005G012082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G012082F02LogY) * q11EdgeS005G012082F02LogP6) / ((1 : Rat) - (q11EdgeS005G012082F02LogY ^ 2))))) + ((q11EdgeS005G012082F02LogUp - q11EdgeS005G012082F02LogDown) / q11EdgeS005G012082F02LogDown)) + ((q11EdgeS005G012082F02LogK : Rat) * L2.hi))) = q11EdgeS005G012082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G012082F02LogValue : QI := ⟨((2773309713259 : Rat) / 1099511627776), ((2773309713269 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G012082F02LogValue_exact : logI q11EdgeS005G012082F02LogArgument = q11EdgeS005G012082F02LogValue := by
  refine q11LogI082_exact q11EdgeS005G012082F02LogArgument q11EdgeS005G012082F02LogK q11EdgeS005G012082F02LogPositive q11EdgeS005G012082F02LogValue q11EdgeS005G012082F02LogK_exact q11EdgeS005G012082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G012082F02LogArgument = N3.frac (7979875139740844108796830250612615594487721) (640575860026164198494969842909218025000000) := by simp only [q11EdgeS005G012082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (640575860026164198494969842909218025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 640575860026164198494969842909218025000000 < (7979875139740844108796830250612615594487721 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G012082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G012082F02LogPositive.lo = N3.frac (2773309713259) (1099511627776) := by simp only [q11EdgeS005G012082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G012082F02LogPositive.hi = N3.frac (2773309713269) (1099511627776) := by simp only [q11EdgeS005G012082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G012082F02LogValue.lo = N3.frac (2773309713259) (1099511627776) := by simp only [q11EdgeS005G012082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G012082F02LogValue.hi = N3.frac (2773309713269) (1099511627776) := by simp only [q11EdgeS005G012082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (2773309713259 : Int) * 1099511627776 = (2773309713259 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G012082F02LogPositive.lo = q11EdgeS005G012082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2773309713269 : Int) * 1099511627776 = (2773309713269 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G012082F02LogPositive.hi = q11EdgeS005G012082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G012082F02AtanMagnitude : Rat := ((2679623032275159922061 : Rat) / 894145147412500000000)
def q11EdgeS005G012082F02AtanReduced : Rat := ((894145147412500000000 : Rat) / 2679623032275159922061)
def q11EdgeS005G012082F02AtanRatio : Rat := ((896957557374840077939 : Rat) / 11612637276513139688244)
def q11EdgeS005G012082F02AtanDown : Rat := ((84926037081 : Rat) / 1099511627776)
def q11EdgeS005G012082F02AtanUp : Rat := ((42463018541 : Rat) / 549755813888)
def q11EdgeS005G012082F02AtanIndex : Nat := 1
theorem q11EdgeS005G012082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G012082F02AtanArgument = q11EdgeS005G012082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS005G012082F02AtanArgument = N3.frac (2679623032275159922061) (894145147412500000000) := by simp only [q11EdgeS005G012082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (894145147412500000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 894145147412500000000 ≤ (2679623032275159922061 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G012082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G012082F02AtanMagnitude = N3.frac (2679623032275159922061) (894145147412500000000) := by simp only [q11EdgeS005G012082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2679623032275159922061 : Int) * 894145147412500000000 = (2679623032275159922061 : Int) * 894145147412500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G012082F02AtanArgument = q11EdgeS005G012082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G012082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS005G012082F02AtanMagnitude = q11EdgeS005G012082F02AtanReduced := by
  have hBridge1 : q11EdgeS005G012082F02AtanMagnitude = N3.frac (2679623032275159922061) (894145147412500000000) := by simp only [q11EdgeS005G012082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (894145147412500000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 894145147412500000000 < (2679623032275159922061 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G012082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (2679623032275159922061 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2679623032275159922061 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 894145147412500000000 * (2679623032275159922061 : Int) = (894145147412500000000 : Int) * 1 * (2679623032275159922061 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G012082F02AtanMagnitude) = N3.frac (894145147412500000000) (2679623032275159922061) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G012082F02AtanReduced = N3.frac (894145147412500000000) (2679623032275159922061) := by simp only [q11EdgeS005G012082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (2679623032275159922061 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (2679623032275159922061 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (894145147412500000000 : Int) * 2679623032275159922061 = (894145147412500000000 : Int) * 2679623032275159922061 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G012082F02AtanMagnitude) = q11EdgeS005G012082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G012082F02AtanIndex_exact : atIdx q11EdgeS005G012082F02AtanReduced = q11EdgeS005G012082F02AtanIndex := by
  have hBridge1 : q11EdgeS005G012082F02AtanReduced = N3.frac (894145147412500000000) (2679623032275159922061) := by simp only [q11EdgeS005G012082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (2679623032275159922061 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 2679623032275159922061 ≤ (894145147412500000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G012082F02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (2679623032275159922061 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (894145147412500000000 : Int) * 8 < (3 : Int) * 2679623032275159922061 := by decide +kernel
  have hBridge25 : q11EdgeS005G012082F02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G012082F02AtanIndex]
theorem q11EdgeS005G012082F02AtanRatio_exact : (q11EdgeS005G012082F02AtanReduced - (q11EdgeS005G012082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS005G012082F02AtanReduced * ((q11EdgeS005G012082F02AtanIndex : Rat) / 4)) = q11EdgeS005G012082F02AtanRatio := by
  have hBridge1 : q11EdgeS005G012082F02AtanReduced = N3.frac (894145147412500000000) (2679623032275159922061) := by simp only [q11EdgeS005G012082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G012082F02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G012082F02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G012082F02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G012082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2679623032275159922061 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (10718492129100639688244 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((894145147412500000000 : Int) * 4 - (1 : Int) * 2679623032275159922061) * (10718492129100639688244 : Int) = (896957557374840077939 : Int) * 2679623032275159922061 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G012082F02AtanReduced - ((q11EdgeS005G012082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (896957557374840077939) (10718492129100639688244) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2679623032275159922061 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2679623032275159922061 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (894145147412500000000 : Int) * (1 : Int) * (2679623032275159922061 : Int) = (223536286853125000000 : Int) * 2679623032275159922061 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G012082F02AtanReduced * ((q11EdgeS005G012082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (223536286853125000000) (2679623032275159922061) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2679623032275159922061 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2679623032275159922061 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 2679623032275159922061 + (223536286853125000000 : Int) * 1) * (2679623032275159922061 : Int) = (2903159319128284922061 : Int) * 1 * 2679623032275159922061 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G012082F02AtanReduced * ((q11EdgeS005G012082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2903159319128284922061) (2679623032275159922061) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (10718492129100639688244 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (2679623032275159922061 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11612637276513139688244 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2903159319128284922061 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (896957557374840077939 : Int) * 2679623032275159922061 * (11612637276513139688244 : Int) = (896957557374840077939 : Int) * 10718492129100639688244 * (2903159319128284922061 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G012082F02AtanReduced - ((q11EdgeS005G012082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G012082F02AtanReduced * ((q11EdgeS005G012082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (896957557374840077939) (11612637276513139688244) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G012082F02AtanRatio = N3.frac (896957557374840077939) (11612637276513139688244) := by simp only [q11EdgeS005G012082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (11612637276513139688244 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (11612637276513139688244 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (896957557374840077939 : Int) * 11612637276513139688244 = (896957557374840077939 : Int) * 11612637276513139688244 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G012082F02AtanReduced - ((q11EdgeS005G012082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G012082F02AtanReduced * ((q11EdgeS005G012082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G012082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G012082F02AtanDown_exact : rdn q11EdgeS005G012082F02AtanRatio = q11EdgeS005G012082F02AtanDown := by
  have hBridge1 : q11EdgeS005G012082F02AtanRatio = N3.frac (896957557374840077939) (11612637276513139688244) := by simp only [q11EdgeS005G012082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (11612637276513139688244 : Nat) := by decide +kernel
  have hInt3 : (84926037081 : Int) * 11612637276513139688244 ≤ (896957557374840077939 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (896957557374840077939 : Int) * 1099511627776 < ((84926037081 : Int)+1) * 11612637276513139688244 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G012082F02AtanRatio) = N3.frac (84926037081) 1099511627776 := root129_rdn_cert (84926037081 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G012082F02AtanDown = N3.frac (84926037081) (1099511627776) := by simp only [q11EdgeS005G012082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (84926037081 : Int) * 1099511627776 = (84926037081 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G012082F02AtanRatio) = q11EdgeS005G012082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G012082F02AtanUp_exact : rup q11EdgeS005G012082F02AtanRatio = q11EdgeS005G012082F02AtanUp := by
  have hBridge1 : q11EdgeS005G012082F02AtanRatio = N3.frac (896957557374840077939) (11612637276513139688244) := by simp only [q11EdgeS005G012082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (11612637276513139688244 : Nat) := by decide +kernel
  have hInt3 : ((84926037082 : Int)-1) * 11612637276513139688244 < (896957557374840077939 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (896957557374840077939 : Int) * 1099511627776 ≤ (84926037082 : Int) * 11612637276513139688244 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G012082F02AtanRatio) = N3.frac (84926037082) 1099511627776 := root129_rup_cert (84926037082 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G012082F02AtanUp = N3.frac (42463018541) (549755813888) := by simp only [q11EdgeS005G012082F02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (84926037082 : Int) * 549755813888 = (42463018541 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G012082F02AtanRatio) = q11EdgeS005G012082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G012082F02AtanH0 : Rat := ((992196190309881052265227675684423110421104973177918639546717340993601011702221740810912635886470772465588444638613636010957 : Rat) / (385 * 2 ^ 400))
def q11EdgeS005G012082F02AtanH1 : Rat := ((819423801249540971211302329679373098683384796581165136931998700956195189250969101391708429523785769 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS005G012082F02AtanH2 : Rat := ((135470147089682500144096308154439522303851650539527306198524725822307040877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS005G012082F02AtanH3 : Rat := ((16002283732116979547673592301525801739268490766375 : Rat) / (77 * 2 ^ 160))
def q11EdgeS005G012082F02AtanH4 : Rat := ((13233272129792370438762887 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G012082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G012082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G012082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G012082F02AtanP1 : Rat := ((7212431774283387000561 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G012082F02AtanP2 : Rat := ((52019172098692605890449732642514960214314721 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G012082F02AtanP3 : Rat := ((375184729716526371735854171913523312608976030419049952520257558481 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G012082F02AtanP4 : Rat := ((2705994265833399291627266056817633720910585380832552881156295855411972827383119637307841 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G012082F02AtanP5 : Rat := ((19516799023925455239891378181132103820835629238798975550335747149697124060148944061882165128559621253996698801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G012082F02AtanP6 : Rat := ((140763581412462946715549455538736791267057242218287421564474992397754693709087704371481065425746365933734534948868412980611135027361 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G012082F02AtanH6_exact : hsum (-q11EdgeS005G012082F02AtanDown ^ 2) 6 0 = q11EdgeS005G012082F02AtanH6 := by
  have hBridge1 : q11EdgeS005G012082F02AtanDown = N3.frac (84926037081) (1099511627776) := by simp only [q11EdgeS005G012082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (84926037081 : Int) * (84926037081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7212431774283387000561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G012082F02AtanDown * q11EdgeS005G012082F02AtanDown) = N3.frac (7212431774283387000561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082F02AtanDown ^ 2) = (q11EdgeS005G012082F02AtanDown * q11EdgeS005G012082F02AtanDown) := pow_two q11EdgeS005G012082F02AtanDown
  have hBridge8 : (q11EdgeS005G012082F02AtanDown ^ 2) = N3.frac (7212431774283387000561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082F02AtanDown ^ 2)) = N3.frac (-7212431774283387000561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7212431774283387000561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082F02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G012082F02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G012082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G012082F02AtanH5_exact : hsum (-q11EdgeS005G012082F02AtanDown ^ 2) 5 1 = q11EdgeS005G012082F02AtanH5 := by
  have hBridge1 : q11EdgeS005G012082F02AtanDown = N3.frac (84926037081) (1099511627776) := by simp only [q11EdgeS005G012082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (84926037081 : Int) * (84926037081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7212431774283387000561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G012082F02AtanDown * q11EdgeS005G012082F02AtanDown) = N3.frac (7212431774283387000561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082F02AtanDown ^ 2) = (q11EdgeS005G012082F02AtanDown * q11EdgeS005G012082F02AtanDown) := pow_two q11EdgeS005G012082F02AtanDown
  have hBridge8 : (q11EdgeS005G012082F02AtanDown ^ 2) = N3.frac (7212431774283387000561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082F02AtanDown ^ 2)) = N3.frac (-7212431774283387000561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7212431774283387000561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082F02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G012082F02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G012082F02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G012082F02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-7212431774283387000561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G012082F02AtanDown ^ 2)) * q11EdgeS005G012082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G012082F02AtanDown ^ 2)) * q11EdgeS005G012082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G012082F02AtanDown ^ 2)) * q11EdgeS005G012082F02AtanH6)) = q11EdgeS005G012082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G012082F02AtanDown ^ 2) 5 0 q11EdgeS005G012082F02AtanH6 q11EdgeS005G012082F02AtanH5 q11EdgeS005G012082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1badfda1304a9a17 : q11EdgeS005G012082F02AtanH4 = N3.frac (13233272129792370438762887) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G012082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082F02AtanH4_exact : hsum (-q11EdgeS005G012082F02AtanDown ^ 2) 4 2 = q11EdgeS005G012082F02AtanH4 := by
  have hBridge1 : q11EdgeS005G012082F02AtanDown = N3.frac (84926037081) (1099511627776) := by simp only [q11EdgeS005G012082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (84926037081 : Int) * (84926037081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7212431774283387000561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G012082F02AtanDown * q11EdgeS005G012082F02AtanDown) = N3.frac (7212431774283387000561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082F02AtanDown ^ 2) = (q11EdgeS005G012082F02AtanDown * q11EdgeS005G012082F02AtanDown) := pow_two q11EdgeS005G012082F02AtanDown
  have hBridge8 : (q11EdgeS005G012082F02AtanDown ^ 2) = N3.frac (7212431774283387000561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082F02AtanDown ^ 2)) = N3.frac (-7212431774283387000561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7212431774283387000561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082F02AtanH4 = N3.frac (13233272129792370438762887) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1badfda1304a9a17
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G012082F02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G012082F02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7212431774283387000561 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-7212431774283387000561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G012082F02AtanDown ^ 2)) * q11EdgeS005G012082F02AtanH5) = N3.frac (-7212431774283387000561) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-7212431774283387000561 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13233272129792370438762887 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G012082F02AtanDown ^ 2)) * q11EdgeS005G012082F02AtanH5)) = N3.frac (13233272129792370438762887) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13233272129792370438762887 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13233272129792370438762887 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G012082F02AtanDown ^ 2)) * q11EdgeS005G012082F02AtanH5)) = q11EdgeS005G012082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G012082F02AtanDown ^ 2) 4 1 q11EdgeS005G012082F02AtanH5 q11EdgeS005G012082F02AtanH4 q11EdgeS005G012082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_67e97bd3232714af : q11EdgeS005G012082F02AtanH3 = N3.frac (16002283732116979547673592301525801739268490766375) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G012082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082F02AtanH3_exact : hsum (-q11EdgeS005G012082F02AtanDown ^ 2) 3 3 = q11EdgeS005G012082F02AtanH3 := by
  have hBridge1 : q11EdgeS005G012082F02AtanDown = N3.frac (84926037081) (1099511627776) := by simp only [q11EdgeS005G012082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (84926037081 : Int) * (84926037081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7212431774283387000561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G012082F02AtanDown * q11EdgeS005G012082F02AtanDown) = N3.frac (7212431774283387000561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082F02AtanDown ^ 2) = (q11EdgeS005G012082F02AtanDown * q11EdgeS005G012082F02AtanDown) := pow_two q11EdgeS005G012082F02AtanDown
  have hBridge8 : (q11EdgeS005G012082F02AtanDown ^ 2) = N3.frac (7212431774283387000561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082F02AtanDown ^ 2)) = N3.frac (-7212431774283387000561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7212431774283387000561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082F02AtanH3 = N3.frac (16002283732116979547673592301525801739268490766375) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_67e97bd3232714af
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G012082F02AtanH4 = N3.frac (13233272129792370438762887) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1badfda1304a9a17
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7212431774283387000561 : Int) * (13233272129792370438762887 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-10604896931850364652420122621901639563823886623 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G012082F02AtanDown ^ 2)) * q11EdgeS005G012082F02AtanH4) = N3.frac (-10604896931850364652420122621901639563823886623) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-10604896931850364652420122621901639563823886623 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16002283732116979547673592301525801739268490766375 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G012082F02AtanDown ^ 2)) * q11EdgeS005G012082F02AtanH4)) = N3.frac (16002283732116979547673592301525801739268490766375) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16002283732116979547673592301525801739268490766375 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16002283732116979547673592301525801739268490766375 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G012082F02AtanDown ^ 2)) * q11EdgeS005G012082F02AtanH4)) = q11EdgeS005G012082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G012082F02AtanDown ^ 2) 3 2 q11EdgeS005G012082F02AtanH4 q11EdgeS005G012082F02AtanH3 q11EdgeS005G012082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1f9766a77a0b01fb : q11EdgeS005G012082F02AtanH2 = N3.frac (135470147089682500144096308154439522303851650539527306198524725822307040877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G012082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082F02AtanH2_exact : hsum (-q11EdgeS005G012082F02AtanDown ^ 2) 2 4 = q11EdgeS005G012082F02AtanH2 := by
  have hBridge1 : q11EdgeS005G012082F02AtanDown = N3.frac (84926037081) (1099511627776) := by simp only [q11EdgeS005G012082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (84926037081 : Int) * (84926037081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7212431774283387000561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G012082F02AtanDown * q11EdgeS005G012082F02AtanDown) = N3.frac (7212431774283387000561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082F02AtanDown ^ 2) = (q11EdgeS005G012082F02AtanDown * q11EdgeS005G012082F02AtanDown) := pow_two q11EdgeS005G012082F02AtanDown
  have hBridge8 : (q11EdgeS005G012082F02AtanDown ^ 2) = N3.frac (7212431774283387000561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082F02AtanDown ^ 2)) = N3.frac (-7212431774283387000561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7212431774283387000561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082F02AtanH2 = N3.frac (135470147089682500144096308154439522303851650539527306198524725822307040877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1f9766a77a0b01fb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G012082F02AtanH3 = N3.frac (16002283732116979547673592301525801739268490766375) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_67e97bd3232714af
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-7212431774283387000561 : Int) * (16002283732116979547673592301525801739268490766375 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-115415379650618646763519880553040682972921903979070715367790335444936375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G012082F02AtanDown ^ 2)) * q11EdgeS005G012082F02AtanH3) = N3.frac (-115415379650618646763519880553040682972921903979070715367790335444936375) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-115415379650618646763519880553040682972921903979070715367790335444936375 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135470147089682500144096308154439522303851650539527306198524725822307040877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G012082F02AtanDown ^ 2)) * q11EdgeS005G012082F02AtanH3)) = N3.frac (135470147089682500144096308154439522303851650539527306198524725822307040877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135470147089682500144096308154439522303851650539527306198524725822307040877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135470147089682500144096308154439522303851650539527306198524725822307040877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G012082F02AtanDown ^ 2)) * q11EdgeS005G012082F02AtanH3)) = q11EdgeS005G012082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G012082F02AtanDown ^ 2) 2 3 q11EdgeS005G012082F02AtanH3 q11EdgeS005G012082F02AtanH2 q11EdgeS005G012082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_30c6277abae0710e : q11EdgeS005G012082F02AtanH1 = N3.frac (819423801249540971211302329679373098683384796581165136931998700956195189250969101391708429523785769) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G012082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082F02AtanH1_exact : hsum (-q11EdgeS005G012082F02AtanDown ^ 2) 1 5 = q11EdgeS005G012082F02AtanH1 := by
  have hBridge1 : q11EdgeS005G012082F02AtanDown = N3.frac (84926037081) (1099511627776) := by simp only [q11EdgeS005G012082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (84926037081 : Int) * (84926037081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7212431774283387000561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G012082F02AtanDown * q11EdgeS005G012082F02AtanDown) = N3.frac (7212431774283387000561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082F02AtanDown ^ 2) = (q11EdgeS005G012082F02AtanDown * q11EdgeS005G012082F02AtanDown) := pow_two q11EdgeS005G012082F02AtanDown
  have hBridge8 : (q11EdgeS005G012082F02AtanDown ^ 2) = N3.frac (7212431774283387000561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082F02AtanDown ^ 2)) = N3.frac (-7212431774283387000561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7212431774283387000561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082F02AtanH1 = N3.frac (819423801249540971211302329679373098683384796581165136931998700956195189250969101391708429523785769) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_30c6277abae0710e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G012082F02AtanH2 = N3.frac (135470147089682500144096308154439522303851650539527306198524725822307040877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1f9766a77a0b01fb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-7212431774283387000561 : Int) * (135470147089682500144096308154439522303851650539527306198524725822307040877 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-977069193336470170260342398634821812885481508715393165870772685119801724859170122377324648931997 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G012082F02AtanDown ^ 2)) * q11EdgeS005G012082F02AtanH2) = N3.frac (-977069193336470170260342398634821812885481508715393165870772685119801724859170122377324648931997) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-977069193336470170260342398634821812885481508715393165870772685119801724859170122377324648931997 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (819423801249540971211302329679373098683384796581165136931998700956195189250969101391708429523785769 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G012082F02AtanDown ^ 2)) * q11EdgeS005G012082F02AtanH2)) = N3.frac (819423801249540971211302329679373098683384796581165136931998700956195189250969101391708429523785769) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (819423801249540971211302329679373098683384796581165136931998700956195189250969101391708429523785769 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (819423801249540971211302329679373098683384796581165136931998700956195189250969101391708429523785769 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G012082F02AtanDown ^ 2)) * q11EdgeS005G012082F02AtanH2)) = q11EdgeS005G012082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G012082F02AtanDown ^ 2) 1 4 q11EdgeS005G012082F02AtanH2 q11EdgeS005G012082F02AtanH1 q11EdgeS005G012082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_143c55795dbfb204 : q11EdgeS005G012082F02AtanH0 = N3.frac (992196190309881052265227675684423110421104973177918639546717340993601011702221740810912635886470772465588444638613636010957) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G012082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082F02AtanH0_exact : hsum (-q11EdgeS005G012082F02AtanDown ^ 2) 0 6 = q11EdgeS005G012082F02AtanH0 := by
  have hBridge1 : q11EdgeS005G012082F02AtanDown = N3.frac (84926037081) (1099511627776) := by simp only [q11EdgeS005G012082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (84926037081 : Int) * (84926037081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7212431774283387000561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G012082F02AtanDown * q11EdgeS005G012082F02AtanDown) = N3.frac (7212431774283387000561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082F02AtanDown ^ 2) = (q11EdgeS005G012082F02AtanDown * q11EdgeS005G012082F02AtanDown) := pow_two q11EdgeS005G012082F02AtanDown
  have hBridge8 : (q11EdgeS005G012082F02AtanDown ^ 2) = N3.frac (7212431774283387000561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082F02AtanDown ^ 2)) = N3.frac (-7212431774283387000561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7212431774283387000561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082F02AtanH0 = N3.frac (992196190309881052265227675684423110421104973177918639546717340993601011702221740810912635886470772465588444638613636010957) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_143c55795dbfb204
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G012082F02AtanH1 = N3.frac (819423801249540971211302329679373098683384796581165136931998700956195189250969101391708429523785769) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_30c6277abae0710e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-7212431774283387000561 : Int) * (819423801249540971211302329679373098683384796581165136931998700956195189250969101391708429523785769 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-1970012753578754752301205536736461195831757061332412893086511274548322774262119121500825126382292637234276570894148938803 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G012082F02AtanDown ^ 2)) * q11EdgeS005G012082F02AtanH1) = N3.frac (-1970012753578754752301205536736461195831757061332412893086511274548322774262119121500825126382292637234276570894148938803) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-1970012753578754752301205536736461195831757061332412893086511274548322774262119121500825126382292637234276570894148938803 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (992196190309881052265227675684423110421104973177918639546717340993601011702221740810912635886470772465588444638613636010957 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G012082F02AtanDown ^ 2)) * q11EdgeS005G012082F02AtanH1)) = N3.frac (992196190309881052265227675684423110421104973177918639546717340993601011702221740810912635886470772465588444638613636010957) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (992196190309881052265227675684423110421104973177918639546717340993601011702221740810912635886470772465588444638613636010957 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (992196190309881052265227675684423110421104973177918639546717340993601011702221740810912635886470772465588444638613636010957 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G012082F02AtanDown ^ 2)) * q11EdgeS005G012082F02AtanH1)) = q11EdgeS005G012082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G012082F02AtanDown ^ 2) 0 5 q11EdgeS005G012082F02AtanH1 q11EdgeS005G012082F02AtanH0 q11EdgeS005G012082F02AtanH1_exact hBridge33
theorem q11EdgeS005G012082F02AtanP0_exact : (q11EdgeS005G012082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G012082F02AtanP0 := by
  have hBridge1 : q11EdgeS005G012082F02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G012082F02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G012082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0ecd0e57c3224889 : q11EdgeS005G012082F02AtanP1 = N3.frac (7212431774283387000561) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G012082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082F02AtanP1_exact : (q11EdgeS005G012082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G012082F02AtanP1 := by
  have hBridge1 : q11EdgeS005G012082F02AtanP1 = N3.frac (7212431774283387000561) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0ecd0e57c3224889
  have hBridge2 : q11EdgeS005G012082F02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G012082F02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082F02AtanDown = N3.frac (84926037081) (1099511627776) := by simp only [q11EdgeS005G012082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (84926037081 : Int) * (84926037081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7212431774283387000561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G012082F02AtanDown * q11EdgeS005G012082F02AtanDown) = N3.frac (7212431774283387000561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082F02AtanDown ^ 2) = (q11EdgeS005G012082F02AtanDown * q11EdgeS005G012082F02AtanDown) := pow_two q11EdgeS005G012082F02AtanDown
  have hBridge10 : (q11EdgeS005G012082F02AtanDown ^ 2) = N3.frac (7212431774283387000561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (7212431774283387000561 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7212431774283387000561 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G012082F02AtanP0 * (q11EdgeS005G012082F02AtanDown ^ 2)) = N3.frac (7212431774283387000561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7212431774283387000561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (7212431774283387000561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G012082F02AtanP0 * (q11EdgeS005G012082F02AtanDown ^ 2)) = q11EdgeS005G012082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082F02AtanDown ^ 2) 0 q11EdgeS005G012082F02AtanP0 q11EdgeS005G012082F02AtanP1 q11EdgeS005G012082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_248d3df9c1cb6e44 : q11EdgeS005G012082F02AtanP2 = N3.frac (52019172098692605890449732642514960214314721) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G012082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082F02AtanP2_exact : (q11EdgeS005G012082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G012082F02AtanP2 := by
  have hBridge1 : q11EdgeS005G012082F02AtanP2 = N3.frac (52019172098692605890449732642514960214314721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_248d3df9c1cb6e44
  have hBridge2 : q11EdgeS005G012082F02AtanP1 = N3.frac (7212431774283387000561) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0ecd0e57c3224889
  have hBridge3 : q11EdgeS005G012082F02AtanDown = N3.frac (84926037081) (1099511627776) := by simp only [q11EdgeS005G012082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (84926037081 : Int) * (84926037081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7212431774283387000561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G012082F02AtanDown * q11EdgeS005G012082F02AtanDown) = N3.frac (7212431774283387000561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082F02AtanDown ^ 2) = (q11EdgeS005G012082F02AtanDown * q11EdgeS005G012082F02AtanDown) := pow_two q11EdgeS005G012082F02AtanDown
  have hBridge10 : (q11EdgeS005G012082F02AtanDown ^ 2) = N3.frac (7212431774283387000561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7212431774283387000561 : Int) * (7212431774283387000561 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (52019172098692605890449732642514960214314721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G012082F02AtanP1 * (q11EdgeS005G012082F02AtanDown ^ 2)) = N3.frac (52019172098692605890449732642514960214314721) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (52019172098692605890449732642514960214314721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (52019172098692605890449732642514960214314721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G012082F02AtanP1 * (q11EdgeS005G012082F02AtanDown ^ 2)) = q11EdgeS005G012082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082F02AtanDown ^ 2) 1 q11EdgeS005G012082F02AtanP1 q11EdgeS005G012082F02AtanP2 q11EdgeS005G012082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7d401cfe401d3605 : q11EdgeS005G012082F02AtanP3 = N3.frac (375184729716526371735854171913523312608976030419049952520257558481) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G012082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082F02AtanP3_exact : (q11EdgeS005G012082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G012082F02AtanP3 := by
  have hBridge1 : q11EdgeS005G012082F02AtanP3 = N3.frac (375184729716526371735854171913523312608976030419049952520257558481) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7d401cfe401d3605
  have hBridge2 : q11EdgeS005G012082F02AtanP2 = N3.frac (52019172098692605890449732642514960214314721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_248d3df9c1cb6e44
  have hBridge3 : q11EdgeS005G012082F02AtanDown = N3.frac (84926037081) (1099511627776) := by simp only [q11EdgeS005G012082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (84926037081 : Int) * (84926037081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7212431774283387000561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G012082F02AtanDown * q11EdgeS005G012082F02AtanDown) = N3.frac (7212431774283387000561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082F02AtanDown ^ 2) = (q11EdgeS005G012082F02AtanDown * q11EdgeS005G012082F02AtanDown) := pow_two q11EdgeS005G012082F02AtanDown
  have hBridge10 : (q11EdgeS005G012082F02AtanDown ^ 2) = N3.frac (7212431774283387000561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (52019172098692605890449732642514960214314721 : Int) * (7212431774283387000561 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (375184729716526371735854171913523312608976030419049952520257558481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G012082F02AtanP2 * (q11EdgeS005G012082F02AtanDown ^ 2)) = N3.frac (375184729716526371735854171913523312608976030419049952520257558481) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (375184729716526371735854171913523312608976030419049952520257558481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (375184729716526371735854171913523312608976030419049952520257558481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G012082F02AtanP2 * (q11EdgeS005G012082F02AtanDown ^ 2)) = q11EdgeS005G012082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082F02AtanDown ^ 2) 2 q11EdgeS005G012082F02AtanP2 q11EdgeS005G012082F02AtanP3 q11EdgeS005G012082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ad13cc459457159b : q11EdgeS005G012082F02AtanP4 = N3.frac (2705994265833399291627266056817633720910585380832552881156295855411972827383119637307841) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G012082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082F02AtanP4_exact : (q11EdgeS005G012082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G012082F02AtanP4 := by
  have hBridge1 : q11EdgeS005G012082F02AtanP4 = N3.frac (2705994265833399291627266056817633720910585380832552881156295855411972827383119637307841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ad13cc459457159b
  have hBridge2 : q11EdgeS005G012082F02AtanP3 = N3.frac (375184729716526371735854171913523312608976030419049952520257558481) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7d401cfe401d3605
  have hBridge3 : q11EdgeS005G012082F02AtanDown = N3.frac (84926037081) (1099511627776) := by simp only [q11EdgeS005G012082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (84926037081 : Int) * (84926037081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7212431774283387000561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G012082F02AtanDown * q11EdgeS005G012082F02AtanDown) = N3.frac (7212431774283387000561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082F02AtanDown ^ 2) = (q11EdgeS005G012082F02AtanDown * q11EdgeS005G012082F02AtanDown) := pow_two q11EdgeS005G012082F02AtanDown
  have hBridge10 : (q11EdgeS005G012082F02AtanDown ^ 2) = N3.frac (7212431774283387000561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (375184729716526371735854171913523312608976030419049952520257558481 : Int) * (7212431774283387000561 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (2705994265833399291627266056817633720910585380832552881156295855411972827383119637307841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G012082F02AtanP3 * (q11EdgeS005G012082F02AtanDown ^ 2)) = N3.frac (2705994265833399291627266056817633720910585380832552881156295855411972827383119637307841) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2705994265833399291627266056817633720910585380832552881156295855411972827383119637307841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (2705994265833399291627266056817633720910585380832552881156295855411972827383119637307841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G012082F02AtanP3 * (q11EdgeS005G012082F02AtanDown ^ 2)) = q11EdgeS005G012082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082F02AtanDown ^ 2) 3 q11EdgeS005G012082F02AtanP3 q11EdgeS005G012082F02AtanP4 q11EdgeS005G012082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_baa1bc33a4b73b1f : q11EdgeS005G012082F02AtanP5 = N3.frac (19516799023925455239891378181132103820835629238798975550335747149697124060148944061882165128559621253996698801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G012082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082F02AtanP5_exact : (q11EdgeS005G012082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G012082F02AtanP5 := by
  have hBridge1 : q11EdgeS005G012082F02AtanP5 = N3.frac (19516799023925455239891378181132103820835629238798975550335747149697124060148944061882165128559621253996698801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_baa1bc33a4b73b1f
  have hBridge2 : q11EdgeS005G012082F02AtanP4 = N3.frac (2705994265833399291627266056817633720910585380832552881156295855411972827383119637307841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ad13cc459457159b
  have hBridge3 : q11EdgeS005G012082F02AtanDown = N3.frac (84926037081) (1099511627776) := by simp only [q11EdgeS005G012082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (84926037081 : Int) * (84926037081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7212431774283387000561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G012082F02AtanDown * q11EdgeS005G012082F02AtanDown) = N3.frac (7212431774283387000561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082F02AtanDown ^ 2) = (q11EdgeS005G012082F02AtanDown * q11EdgeS005G012082F02AtanDown) := pow_two q11EdgeS005G012082F02AtanDown
  have hBridge10 : (q11EdgeS005G012082F02AtanDown ^ 2) = N3.frac (7212431774283387000561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2705994265833399291627266056817633720910585380832552881156295855411972827383119637307841 : Int) * (7212431774283387000561 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (19516799023925455239891378181132103820835629238798975550335747149697124060148944061882165128559621253996698801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G012082F02AtanP4 * (q11EdgeS005G012082F02AtanDown ^ 2)) = N3.frac (19516799023925455239891378181132103820835629238798975550335747149697124060148944061882165128559621253996698801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19516799023925455239891378181132103820835629238798975550335747149697124060148944061882165128559621253996698801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (19516799023925455239891378181132103820835629238798975550335747149697124060148944061882165128559621253996698801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G012082F02AtanP4 * (q11EdgeS005G012082F02AtanDown ^ 2)) = q11EdgeS005G012082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082F02AtanDown ^ 2) 4 q11EdgeS005G012082F02AtanP4 q11EdgeS005G012082F02AtanP5 q11EdgeS005G012082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_4d4e6dbd9d7bdeec : q11EdgeS005G012082F02AtanP6 = N3.frac (140763581412462946715549455538736791267057242218287421564474992397754693709087704371481065425746365933734534948868412980611135027361) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G012082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082F02AtanP6_exact : (q11EdgeS005G012082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G012082F02AtanP6 := by
  have hBridge1 : q11EdgeS005G012082F02AtanP6 = N3.frac (140763581412462946715549455538736791267057242218287421564474992397754693709087704371481065425746365933734534948868412980611135027361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_4d4e6dbd9d7bdeec
  have hBridge2 : q11EdgeS005G012082F02AtanP5 = N3.frac (19516799023925455239891378181132103820835629238798975550335747149697124060148944061882165128559621253996698801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_baa1bc33a4b73b1f
  have hBridge3 : q11EdgeS005G012082F02AtanDown = N3.frac (84926037081) (1099511627776) := by simp only [q11EdgeS005G012082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (84926037081 : Int) * (84926037081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7212431774283387000561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G012082F02AtanDown * q11EdgeS005G012082F02AtanDown) = N3.frac (7212431774283387000561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082F02AtanDown ^ 2) = (q11EdgeS005G012082F02AtanDown * q11EdgeS005G012082F02AtanDown) := pow_two q11EdgeS005G012082F02AtanDown
  have hBridge10 : (q11EdgeS005G012082F02AtanDown ^ 2) = N3.frac (7212431774283387000561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19516799023925455239891378181132103820835629238798975550335747149697124060148944061882165128559621253996698801 : Int) * (7212431774283387000561 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (140763581412462946715549455538736791267057242218287421564474992397754693709087704371481065425746365933734534948868412980611135027361 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G012082F02AtanP5 * (q11EdgeS005G012082F02AtanDown ^ 2)) = N3.frac (140763581412462946715549455538736791267057242218287421564474992397754693709087704371481065425746365933734534948868412980611135027361) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (140763581412462946715549455538736791267057242218287421564474992397754693709087704371481065425746365933734534948868412980611135027361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (140763581412462946715549455538736791267057242218287421564474992397754693709087704371481065425746365933734534948868412980611135027361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G012082F02AtanP5 * (q11EdgeS005G012082F02AtanDown ^ 2)) = q11EdgeS005G012082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082F02AtanDown ^ 2) 5 q11EdgeS005G012082F02AtanP5 q11EdgeS005G012082F02AtanP6 q11EdgeS005G012082F02AtanP5_exact hBridge19
def q11EdgeS005G012082F02AtanSeries : QI := ⟨((1324284877117164094131725885394022946632713227993410762238347187078750981766133410539328159577459572547741344343011665084108510144049538194430281579829821759111 : Rat) / (5005 * 2 ^ 520)), ((1324284877132797650585771137188825434293597711887289120638836680193521339720380631151449777936613967439980273627319148661785136266386686685005398319629195485561 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS005G012082F02AtanShifted : QI := ⟨((527650030425906844530159826590662187228441270236822614829682456613830411524953121644891050290818115346775057772057679522792392531278184213532382406806589585322048841096458711 : Rat) / (477313995361328125 * 2 ^ 520)), ((527650030427397776659867502913957417071997569197821219742719090753080938098922629837463192128134596310778843886351546979737620551073746021646521228383466752902837740670455337 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS005G012082F02AtanPositive : QI := ⟨((2045835856068212993337129011293309078142383854572392842244812278877209856810488664896826357616297331632185247891187685732510070055563153468031675658129304818595486674012434903 : Rat) / (477313995361328125 * 2 ^ 520)), ((2045835856069703925475028347612864403015648160749702514036271059736683153020140109738059074279116510669784417411527128342725392002387934353846380664212260182292230213878844969 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS005G012082F02AtanValue : QI := ⟨((171624273445 : Rat) / 137438953472), ((686497093781 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_67e5ccd206319868 : q11EdgeS005G012082F02AtanSeries.lo = N3.frac (1324284877117164094131725885394022946632713227993410762238347187078750981766133410539328159577459572547741344343011665084108510144049538194430281579829821759111) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G012082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b8cc0c3e78e60d8f : q11EdgeS005G012082F02AtanSeries.hi = N3.frac (1324284877132797650585771137188825434293597711887289120638836680193521339720380631151449777936613967439980273627319148661785136266386686685005398319629195485561) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G012082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082F02AtanSeries_exact : atser q11EdgeS005G012082F02AtanRatio = q11EdgeS005G012082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G012082F02AtanRatio q11EdgeS005G012082F02AtanDown q11EdgeS005G012082F02AtanUp q11EdgeS005G012082F02AtanH0 q11EdgeS005G012082F02AtanP6 q11EdgeS005G012082F02AtanSeries
    q11EdgeS005G012082F02AtanDown_exact q11EdgeS005G012082F02AtanUp_exact q11EdgeS005G012082F02AtanH0_exact q11EdgeS005G012082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G012082F02AtanDown = N3.frac (84926037081) (1099511627776) := by simp only [q11EdgeS005G012082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G012082F02AtanUp = N3.frac (42463018541) (549755813888) := by simp only [q11EdgeS005G012082F02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G012082F02AtanH0 = N3.frac (992196190309881052265227675684423110421104973177918639546717340993601011702221740810912635886470772465588444638613636010957) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_143c55795dbfb204
  have hBridge7 : q11EdgeS005G012082F02AtanP6 = N3.frac (140763581412462946715549455538736791267057242218287421564474992397754693709087704371481065425746365933734534948868412980611135027361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_4d4e6dbd9d7bdeec
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (84926037081 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G012082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (84926037081 : Int) * (992196190309881052265227675684423110421104973177918639546717340993601011702221740810912635886470772465588444638613636010957 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (84263290449883891125376024632082759129716118477101428792545589933048280903541998490191937524745868128635278045864017296298771104296517 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G012082F02AtanDown * q11EdgeS005G012082F02AtanH0) = N3.frac (84263290449883891125376024632082759129716118477101428792545589933048280903541998490191937524745868128635278045864017296298771104296517) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (84926037081 : Int) * (140763581412462946715549455538736791267057242218287421564474992397754693709087704371481065425746365933734534948868412980611135027361 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (11954493134689190568303280220372121567045060326379876260100482236668908219079779808133566761236322925389334303877889279781002987375158235573241 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G012082F02AtanDown * q11EdgeS005G012082F02AtanP6) = N3.frac (11954493134689190568303280220372121567045060326379876260100482236668908219079779808133566761236322925389334303877889279781002987375158235573241) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11954493134689190568303280220372121567045060326379876260100482236668908219079779808133566761236322925389334303877889279781002987375158235573241 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (11954493134689190568303280220372121567045060326379876260100482236668908219079779808133566761236322925389334303877889279781002987375158235573241 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G012082F02AtanDown * q11EdgeS005G012082F02AtanP6) / (13 : Rat)) = N3.frac (11954493134689190568303280220372121567045060326379876260100482236668908219079779808133566761236322925389334303877889279781002987375158235573241) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((84263290449883891125376024632082759129716118477101428792545589933048280903541998490191937524745868128635278045864017296298771104296517 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (11954493134689190568303280220372121567045060326379876260100482236668908219079779808133566761236322925389334303877889279781002987375158235573241 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1324284877117164094131725885394022946632713227993410762238347187078750981766133410539328159577459572547741344343011665084108510144049538194430281579829821759111 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G012082F02AtanDown * q11EdgeS005G012082F02AtanH0) - ((q11EdgeS005G012082F02AtanDown * q11EdgeS005G012082F02AtanP6) / (13 : Rat))) = N3.frac (1324284877117164094131725885394022946632713227993410762238347187078750981766133410539328159577459572547741344343011665084108510144049538194430281579829821759111) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((84263290449883891125376024632082759129716118477101428792545589933048280903541998490191937524745868128635278045864017296298771104296517 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (11954493134689190568303280220372121567045060326379876260100482236668908219079779808133566761236322925389334303877889279781002987375158235573241 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1324284877117173299091439596070760540158482914527017386934798499583471259137455645598656851007911835394147496311664214871522496118794969566730560451671213154681 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G012082F02AtanDown * q11EdgeS005G012082F02AtanH0) + ((q11EdgeS005G012082F02AtanDown * q11EdgeS005G012082F02AtanP6) / (13 : Rat))) = N3.frac (1324284877117173299091439596070760540158482914527017386934798499583471259137455645598656851007911835394147496311664214871522496118794969566730560451671213154681) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((42463018541 : Int) * 1099511627776 - (84926037081 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G012082F02AtanUp - q11EdgeS005G012082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1324284877117173299091439596070760540158482914527017386934798499583471259137455645598656851007911835394147496311664214871522496118794969566730560451671213154681 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1324284877132797650585771137188825434293597711887289120638836680193521339720380631151449777936613967439980273627319148661785136266386686685005398319629195485561 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G012082F02AtanDown * q11EdgeS005G012082F02AtanH0) + ((q11EdgeS005G012082F02AtanDown * q11EdgeS005G012082F02AtanP6) / (13 : Rat))) + (q11EdgeS005G012082F02AtanUp - q11EdgeS005G012082F02AtanDown)) = N3.frac (1324284877132797650585771137188825434293597711887289120638836680193521339720380631151449777936613967439980273627319148661785136266386686685005398319629195485561) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G012082F02AtanSeries.lo = N3.frac (1324284877117164094131725885394022946632713227993410762238347187078750981766133410539328159577459572547741344343011665084108510144049538194430281579829821759111) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_67e5ccd206319868
  have hBridge52 : q11EdgeS005G012082F02AtanSeries.hi = N3.frac (1324284877132797650585771137188825434293597711887289120638836680193521339720380631151449777936613967439980273627319148661785136266386686685005398319629195485561) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b8cc0c3e78e60d8f
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1324284877117164094131725885394022946632713227993410762238347187078750981766133410539328159577459572547741344343011665084108510144049538194430281579829821759111 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1324284877117164094131725885394022946632713227993410762238347187078750981766133410539328159577459572547741344343011665084108510144049538194430281579829821759111 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G012082F02AtanDown * q11EdgeS005G012082F02AtanH0) - ((q11EdgeS005G012082F02AtanDown * q11EdgeS005G012082F02AtanP6) / (13 : Rat))) = q11EdgeS005G012082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1324284877132797650585771137188825434293597711887289120638836680193521339720380631151449777936613967439980273627319148661785136266386686685005398319629195485561 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1324284877132797650585771137188825434293597711887289120638836680193521339720380631151449777936613967439980273627319148661785136266386686685005398319629195485561 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G012082F02AtanDown * q11EdgeS005G012082F02AtanH0) + ((q11EdgeS005G012082F02AtanDown * q11EdgeS005G012082F02AtanP6) / (13 : Rat))) + (q11EdgeS005G012082F02AtanUp - q11EdgeS005G012082F02AtanDown)) = q11EdgeS005G012082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_261f2250719340a6 : q11EdgeS005G012082F02AtanShifted.lo = N3.frac (527650030425906844530159826590662187228441270236822614829682456613830411524953121644891050290818115346775057772057679522792392531278184213532382406806589585322048841096458711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G012082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3ed572c5b3980b1c : q11EdgeS005G012082F02AtanShifted.hi = N3.frac (527650030427397776659867502913957417071997569197821219742719090753080938098922629837463192128134596310778843886351546979737620551073746021646521228383466752902837740670455337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G012082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082F02AtanShifted_exact : atanS q11EdgeS005G012082F02AtanReduced = q11EdgeS005G012082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G012082F02AtanReduced q11EdgeS005G012082F02AtanRatio q11EdgeS005G012082F02AtanIndex q11EdgeS005G012082F02AtanSeries q11EdgeS005G012082F02AtanShifted
    q11EdgeS005G012082F02AtanIndex_exact q11EdgeS005G012082F02AtanRatio_exact q11EdgeS005G012082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G012082F02AtanSeries.lo = N3.frac (1324284877117164094131725885394022946632713227993410762238347187078750981766133410539328159577459572547741344343011665084108510144049538194430281579829821759111) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_67e5ccd206319868
  have hBridge9 : q11EdgeS005G012082F02AtanSeries.hi = N3.frac (1324284877132797650585771137188825434293597711887289120638836680193521339720380631151449777936613967439980273627319148661785136266386686685005398319629195485561) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b8cc0c3e78e60d8f
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1324284877117164094131725885394022946632713227993410762238347187078750981766133410539328159577459572547741344343011665084108510144049538194430281579829821759111 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (527650030425906844530159826590662187228441270236822614829682456613830411524953121644891050290818115346775057772057679522792392531278184213532382406806589585322048841096458711 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G012082F02AtanSeries.lo) = N3.frac (527650030425906844530159826590662187228441270236822614829682456613830411524953121644891050290818115346775057772057679522792392531278184213532382406806589585322048841096458711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1324284877132797650585771137188825434293597711887289120638836680193521339720380631151449777936613967439980273627319148661785136266386686685005398319629195485561 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (527650030427397776659867502913957417071997569197821219742719090753080938098922629837463192128134596310778843886351546979737620551073746021646521228383466752902837740670455337 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G012082F02AtanSeries.hi) = N3.frac (527650030427397776659867502913957417071997569197821219742719090753080938098922629837463192128134596310778843886351546979737620551073746021646521228383466752902837740670455337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G012082F02AtanShifted.lo = N3.frac (527650030425906844530159826590662187228441270236822614829682456613830411524953121644891050290818115346775057772057679522792392531278184213532382406806589585322048841096458711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_261f2250719340a6
  have hBridge21 : q11EdgeS005G012082F02AtanShifted.hi = N3.frac (527650030427397776659867502913957417071997569197821219742719090753080938098922629837463192128134596310778843886351546979737620551073746021646521228383466752902837740670455337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3ed572c5b3980b1c
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (527650030425906844530159826590662187228441270236822614829682456613830411524953121644891050290818115346775057772057679522792392531278184213532382406806589585322048841096458711 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (527650030425906844530159826590662187228441270236822614829682456613830411524953121644891050290818115346775057772057679522792392531278184213532382406806589585322048841096458711 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G012082F02AtanSeries.lo) = q11EdgeS005G012082F02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (527650030427397776659867502913957417071997569197821219742719090753080938098922629837463192128134596310778843886351546979737620551073746021646521228383466752902837740670455337 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (527650030427397776659867502913957417071997569197821219742719090753080938098922629837463192128134596310778843886351546979737620551073746021646521228383466752902837740670455337 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G012082F02AtanSeries.hi) = q11EdgeS005G012082F02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G012082F02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_32f7c7c678ccf471 : q11EdgeS005G012082F02AtanPositive.lo = N3.frac (2045835856068212993337129011293309078142383854572392842244812278877209856810488664896826357616297331632185247891187685732510070055563153468031675658129304818595486674012434903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G012082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7753100863cc0057 : q11EdgeS005G012082F02AtanPositive.hi = N3.frac (2045835856069703925475028347612864403015648160749702514036271059736683153020140109738059074279116510669784417411527128342725392002387934353846380664212260182292230213878844969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G012082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082F02AtanPositive_exact : atanP q11EdgeS005G012082F02AtanMagnitude = q11EdgeS005G012082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G012082F02AtanMagnitude q11EdgeS005G012082F02AtanReduced q11EdgeS005G012082F02AtanShifted q11EdgeS005G012082F02AtanPositive
    q11EdgeS005G012082F02AtanReduced_exact q11EdgeS005G012082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G012082F02AtanMagnitude = N3.frac (2679623032275159922061) (894145147412500000000) := by simp only [q11EdgeS005G012082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (894145147412500000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 894145147412500000000 < (2679623032275159922061 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G012082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G012082F02AtanShifted.lo = N3.frac (527650030425906844530159826590662187228441270236822614829682456613830411524953121644891050290818115346775057772057679522792392531278184213532382406806589585322048841096458711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_261f2250719340a6
  have hBridge24 : q11EdgeS005G012082F02AtanShifted.hi = N3.frac (527650030427397776659867502913957417071997569197821219742719090753080938098922629837463192128134596310778843886351546979737620551073746021646521228383466752902837740670455337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3ed572c5b3980b1c
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (527650030427397776659867502913957417071997569197821219742719090753080938098922629837463192128134596310778843886351546979737620551073746021646521228383466752902837740670455337 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2045835856068212993337129011293309078142383854572392842244812278877209856810488664896826357616297331632185247891187685732510070055563153468031675658129304818595486674012434903 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G012082F02AtanShifted.hi) = N3.frac (2045835856068212993337129011293309078142383854572392842244812278877209856810488664896826357616297331632185247891187685732510070055563153468031675658129304818595486674012434903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (527650030425906844530159826590662187228441270236822614829682456613830411524953121644891050290818115346775057772057679522792392531278184213532382406806589585322048841096458711 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2045835856069703925475028347612864403015648160749702514036271059736683153020140109738059074279116510669784417411527128342725392002387934353846380664212260182292230213878844969 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G012082F02AtanShifted.lo) = N3.frac (2045835856069703925475028347612864403015648160749702514036271059736683153020140109738059074279116510669784417411527128342725392002387934353846380664212260182292230213878844969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G012082F02AtanPositive.lo = N3.frac (2045835856068212993337129011293309078142383854572392842244812278877209856810488664896826357616297331632185247891187685732510070055563153468031675658129304818595486674012434903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_32f7c7c678ccf471
  have hBridge46 : q11EdgeS005G012082F02AtanPositive.hi = N3.frac (2045835856069703925475028347612864403015648160749702514036271059736683153020140109738059074279116510669784417411527128342725392002387934353846380664212260182292230213878844969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7753100863cc0057
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (2045835856068212993337129011293309078142383854572392842244812278877209856810488664896826357616297331632185247891187685732510070055563153468031675658129304818595486674012434903 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2045835856068212993337129011293309078142383854572392842244812278877209856810488664896826357616297331632185247891187685732510070055563153468031675658129304818595486674012434903 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G012082F02AtanShifted.hi) = q11EdgeS005G012082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (2045835856069703925475028347612864403015648160749702514036271059736683153020140109738059074279116510669784417411527128342725392002387934353846380664212260182292230213878844969 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2045835856069703925475028347612864403015648160749702514036271059736683153020140109738059074279116510669784417411527128342725392002387934353846380664212260182292230213878844969 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G012082F02AtanShifted.lo) = q11EdgeS005G012082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G012082F02AtanValue_exact : atanI q11EdgeS005G012082F02AtanArgument = q11EdgeS005G012082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G012082F02AtanArgument q11EdgeS005G012082F02AtanMagnitude q11EdgeS005G012082F02AtanPositive q11EdgeS005G012082F02AtanValue
    q11EdgeS005G012082F02AtanMagnitude_exact q11EdgeS005G012082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G012082F02AtanArgument = N3.frac (2679623032275159922061) (894145147412500000000) := by simp only [q11EdgeS005G012082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (894145147412500000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 894145147412500000000 ≤ (2679623032275159922061 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G012082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G012082F02AtanPositive.lo = N3.frac (2045835856068212993337129011293309078142383854572392842244812278877209856810488664896826357616297331632185247891187685732510070055563153468031675658129304818595486674012434903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_32f7c7c678ccf471
  have hBridge10 : q11EdgeS005G012082F02AtanPositive.hi = N3.frac (2045835856069703925475028347612864403015648160749702514036271059736683153020140109738059074279116510669784417411527128342725392002387934353846380664212260182292230213878844969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7753100863cc0057
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1372994187560 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (2045835856068212993337129011293309078142383854572392842244812278877209856810488664896826357616297331632185247891187685732510070055563153468031675658129304818595486674012434903 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1490952843112275148493661690602328069236870776693167540810052342119129461892434009066164349510279103539329271930201759517659082392109501179781651296242667030328577462766665728 rfl
  have hInt13 : (2045835856068212993337129011293309078142383854572392842244812278877209856810488664896826357616297331632185247891187685732510070055563153468031675658129304818595486674012434903 : Int) * 1099511627776 < ((1372994187560 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 147379156139743857447939752659885306447558567351386386326334987612985503208105605652912331698835927114689513475642056022454154509106138043409276762240020969671422537233334271 rfl
  have hBridge14 : (rdn q11EdgeS005G012082F02AtanPositive.lo) = N3.frac (1372994187560) 1099511627776 := root129_rdn_cert (1372994187560 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1372994187562 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (2045835856069703925475028347612864403015648160749702514036271059736683153020140109738059074279116510669784417411527128342725392002387934353846380664212260182292230213878844969 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1491918065705507120496412399231452881245450740503767770081621237865085575765956574710001749083804059219496170938740863586757991907551351112116956864716565379257458715938258943 rfl
  have hInt17 : (2045835856069703925475028347612864403015648160749702514036271059736683153020140109738059074279116510669784417411527128342725392002387934353846380664212260182292230213878844969 : Int) * 1099511627776 ≤ (1372994187562 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 146413933546511885445189044030760494438978603540786157054766091867029389334583040009074932125310971434522614467102951953355244993664288111073971193766122620742541284061741056 rfl
  have hBridge18 : (rup q11EdgeS005G012082F02AtanPositive.hi) = N3.frac (1372994187562) 1099511627776 := root129_rup_cert (1372994187562 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G012082F02AtanValue.lo = N3.frac (171624273445) (137438953472) := by simp only [q11EdgeS005G012082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G012082F02AtanValue.hi = N3.frac (686497093781) (549755813888) := by simp only [q11EdgeS005G012082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1372994187560 : Int) * 137438953472 = (171624273445 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G012082F02AtanPositive.lo) = q11EdgeS005G012082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1372994187562 : Int) * 549755813888 = (686497093781 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G012082F02AtanPositive.hi) = q11EdgeS005G012082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G012082F02 : EV := ⟨⟨((2495242291029 : Rat) / 1099511627776), ((2495242291049 : Rat) / 1099511627776)⟩, ⟨((2773309713259 : Rat) / 2199023255552), ((2773309713269 : Rat) / 2199023255552)⟩, ⟨((171624273445 : Rat) / 137438953472), ((686497093781 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G012082F02AtU_exact : edge q11EdgeS005G012082F02U q11EdgeS005G012082Y = q11EdgeS005G012082F02 := by
  refine q11Edge082_exact q11EdgeS005G012082F02U q11EdgeS005G012082Y q11EdgeS005G012082F02LogArgument q11EdgeS005G012082F02AtanArgument q11EdgeS005G012082F02LogValue q11EdgeS005G012082F02AtanValue q11EdgeS005G012082F02
    q11EdgeS005G012082F02LogArgument_exact q11EdgeS005G012082F02AtanArgument_exact q11EdgeS005G012082F02LogValue_exact q11EdgeS005G012082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G012082F02U = N3.frac (2679623032275159922061) (800359831592118445000) := by simp only [q11EdgeS005G012082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 800359831592118445000 ≤ (2679623032275159922061 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G012082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (160071966318423689 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 160071966318423689 ≤ (178829029482500000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G012082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G012082F02LogValue.lo = N3.frac (2773309713259) (1099511627776) := by simp only [q11EdgeS005G012082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G012082F02LogValue.hi = N3.frac (2773309713269) (1099511627776) := by simp only [q11EdgeS005G012082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (2773309713259 : Int) * (2199023255552 : Int) = (2773309713259 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082F02LogValue.lo) = N3.frac (2773309713259) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (2773309713269 : Int) * (2199023255552 : Int) = (2773309713269 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082F02LogValue.hi) = N3.frac (2773309713269) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G012082F02AtanValue.lo = N3.frac (171624273445) (137438953472) := by simp only [q11EdgeS005G012082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G012082F02AtanValue.hi = N3.frac (686497093781) (549755813888) := by simp only [q11EdgeS005G012082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((2773309713259 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (574286457707 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082F02LogValue.lo) - (1 : Rat)) = N3.frac (574286457707) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1760009882480750762308287856640000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (2679623032275159922061 : Int) * (574286457707 : Int) * (1760009882480750762308287856640000 : Int) = (1538871219195391724567345892774127 : Int) * 800359831592118445000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G012082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082F02LogValue.lo) - (1 : Rat))) = N3.frac (1538871219195391724567345892774127) (1760009882480750762308287856640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (160071966318423689 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (687503860344043266526674944 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (178829029482500000 : Int) * (171624273445 : Int) * (687503860344043266526674944 : Int) = (959106320494017088819140625 : Int) * 160071966318423689 * 137438953472 := by decide +kernel
  have hBridge52 : (q11EdgeS005G012082Y * q11EdgeS005G012082F02AtanValue.lo) = N3.frac (959106320494017088819140625) (687503860344043266526674944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1760009882480750762308287856640000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (687503860344043266526674944 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (1760009882480750762308287856640000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((1538871219195391724567345892774127 : Int) * 687503860344043266526674944 + (959106320494017088819140625 : Int) * 1760009882480750762308287856640000) * (1760009882480750762308287856640000 : Int) = (3994183399660075471944345892774127 : Int) * 1760009882480750762308287856640000 * 687503860344043266526674944 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G012082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G012082Y * q11EdgeS005G012082F02AtanValue.lo)) = N3.frac (3994183399660075471944345892774127) (1760009882480750762308287856640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((2773309713269 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (574286457717 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082F02LogValue.hi) - (1 : Rat)) = N3.frac (574286457717) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (1760009882480750762308287856640000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (2679623032275159922061 : Int) * (574286457717 : Int) * (1760009882480750762308287856640000 : Int) = (1538871219222187954890097491994737 : Int) * 800359831592118445000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G012082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082F02LogValue.hi) - (1 : Rat))) = N3.frac (1538871219222187954890097491994737) (1760009882480750762308287856640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (160071966318423689 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (2750015441376173066106699776 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (178829029482500000 : Int) * (686497093781 : Int) * (2750015441376173066106699776 : Int) = (3836425281981656762447890625 : Int) * 160071966318423689 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G012082Y * q11EdgeS005G012082F02AtanValue.hi) = N3.frac (3836425281981656762447890625) (2750015441376173066106699776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1760009882480750762308287856640000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (2750015441376173066106699776 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1760009882480750762308287856640000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((1538871219222187954890097491994737 : Int) * 2750015441376173066106699776 + (3836425281981656762447890625 : Int) * 1760009882480750762308287856640000) * (1760009882480750762308287856640000 : Int) = (3994183399690448282856747491994737 : Int) * 1760009882480750762308287856640000 * 2750015441376173066106699776 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G012082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G012082Y * q11EdgeS005G012082F02AtanValue.hi)) = N3.frac (3994183399690448282856747491994737) (1760009882480750762308287856640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1760009882480750762308287856640000 : Nat) := by decide +kernel
  have hInt79 : (2495242291029 : Int) * 1760009882480750762308287856640000 ≤ (3994183399660075471944345892774127 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (3994183399660075471944345892774127 : Int) * 1099511627776 < ((2495242291029 : Int)+1) * 1760009882480750762308287856640000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G012082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G012082Y * q11EdgeS005G012082F02AtanValue.lo))) = N3.frac (2495242291029) 1099511627776 := root129_rdn_cert (2495242291029 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1760009882480750762308287856640000 : Nat) := by decide +kernel
  have hInt83 : ((2495242291049 : Int)-1) * 1760009882480750762308287856640000 < (3994183399690448282856747491994737 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (3994183399690448282856747491994737 : Int) * 1099511627776 ≤ (2495242291049 : Int) * 1760009882480750762308287856640000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G012082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G012082Y * q11EdgeS005G012082F02AtanValue.hi))) = N3.frac (2495242291049) 1099511627776 := root129_rup_cert (2495242291049 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G012082F02.g.lo = N3.frac (2495242291029) (1099511627776) := by simp only [q11EdgeS005G012082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (2495242291029 : Int) * 1099511627776 = (2495242291029 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G012082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G012082Y * q11EdgeS005G012082F02AtanValue.lo))) = q11EdgeS005G012082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G012082F02.g.hi = N3.frac (2495242291049) (1099511627776) := by simp only [q11EdgeS005G012082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (2495242291049 : Int) * 1099511627776 = (2495242291049 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G012082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G012082Y * q11EdgeS005G012082F02AtanValue.hi))) = q11EdgeS005G012082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G012082F02.l.lo = N3.frac (2773309713259) (2199023255552) := by simp only [q11EdgeS005G012082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (2773309713259 : Int) * 2199023255552 = (2773309713259 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082F02LogValue.lo) = q11EdgeS005G012082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G012082F02.l.hi = N3.frac (2773309713269) (2199023255552) := by simp only [q11EdgeS005G012082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (2773309713269 : Int) * 2199023255552 = (2773309713269 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082F02LogValue.hi) = q11EdgeS005G012082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G012082F02.a.lo = N3.frac (171624273445) (137438953472) := by simp only [q11EdgeS005G012082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (171624273445 : Int) * 137438953472 = (171624273445 : Int) * 137438953472 := by decide +kernel
  have hBridge110 : q11EdgeS005G012082F02AtanValue.lo = q11EdgeS005G012082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G012082F02.a.hi = N3.frac (686497093781) (549755813888) := by simp only [q11EdgeS005G012082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (686497093781 : Int) * 549755813888 = (686497093781 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G012082F02AtanValue.hi = q11EdgeS005G012082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G012082F02_exact : edge (q11EdgeS005G012082X + frequencyEdge 2) q11EdgeS005G012082Y = q11EdgeS005G012082F02 := by
  rw [q11EdgeS005G012082F02U_exact]
  exact q11EdgeS005G012082F02AtU_exact

end Li2Lean.P0.Q11Data
end
