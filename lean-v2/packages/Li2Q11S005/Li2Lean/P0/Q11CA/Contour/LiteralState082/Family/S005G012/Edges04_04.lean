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

def q11EdgeS005G012082P04U : Rat := ((78453579600774975811 : Rat) / 800359831592118445000)
def q11EdgeS005G012082P04LogArgument : Rat := ((805650508793496490858109576698707635107721 : Rat) / 640575860026164198494969842909218025000000)
def q11EdgeS005G012082P04AtanArgument : Rat := ((78453579600774975811 : Rat) / 894145147412500000000)
theorem q11EdgeS005G012082P04U_exact : q11EdgeS005G012082X - pinnedEdge 4 = q11EdgeS005G012082P04U := by
  have hBridge1 : q11EdgeS005G012082X = N3.frac (678723453294863809561) (800359831592118445000) := by simp only [q11EdgeS005G012082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((678723453294863809561 : Int) * 32 - (24 : Int) * 800359831592118445000) * (800359831592118445000 : Int) = (78453579600774975811 : Int) * 800359831592118445000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G012082X - pinnedEdge 4) = N3.frac (78453579600774975811) (800359831592118445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G012082P04U = N3.frac (78453579600774975811) (800359831592118445000) := by simp only [q11EdgeS005G012082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (78453579600774975811 : Int) * 800359831592118445000 = (78453579600774975811 : Int) * 800359831592118445000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G012082X - pinnedEdge 4) = q11EdgeS005G012082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G012082P04LogArgument_exact : q11EdgeS005G012082P04U ^ 2 + q11EdgeS005G012082Y ^ 2 = q11EdgeS005G012082P04LogArgument := by
  have hBridge1 : q11EdgeS005G012082P04U = N3.frac (78453579600774975811) (800359831592118445000) := by simp only [q11EdgeS005G012082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (640575860026164198494969842909218025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (78453579600774975811 : Int) * (78453579600774975811 : Int) * (640575860026164198494969842909218025000000 : Int) = (6154964152175135412953326698707635107721 : Int) * 800359831592118445000 * 800359831592118445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082P04U * q11EdgeS005G012082P04U) = N3.frac (6154964152175135412953326698707635107721) (640575860026164198494969842909218025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P04U ^ 2) = (q11EdgeS005G012082P04U * q11EdgeS005G012082P04U) := pow_two q11EdgeS005G012082P04U
  have hBridge8 : (q11EdgeS005G012082P04U ^ 2) = N3.frac (6154964152175135412953326698707635107721) (640575860026164198494969842909218025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((6154964152175135412953326698707635107721 : Int) * 25623034401046567939798793716368721 + (31979821785652854217806250000000000 : Int) * 640575860026164198494969842909218025000000) * (640575860026164198494969842909218025000000 : Int) = (805650508793496490858109576698707635107721 : Int) * 640575860026164198494969842909218025000000 * 25623034401046567939798793716368721 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G012082P04U ^ 2) + (q11EdgeS005G012082Y ^ 2)) = N3.frac (805650508793496490858109576698707635107721) (640575860026164198494969842909218025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G012082P04LogArgument = N3.frac (805650508793496490858109576698707635107721) (640575860026164198494969842909218025000000) := by simp only [q11EdgeS005G012082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (640575860026164198494969842909218025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (640575860026164198494969842909218025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (805650508793496490858109576698707635107721 : Int) * 640575860026164198494969842909218025000000 = (805650508793496490858109576698707635107721 : Int) * 640575860026164198494969842909218025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G012082P04U ^ 2) + (q11EdgeS005G012082Y ^ 2)) = q11EdgeS005G012082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G012082P04AtanArgument_exact : q11EdgeS005G012082P04U / q11EdgeS005G012082Y = q11EdgeS005G012082P04AtanArgument := by
  have hBridge1 : q11EdgeS005G012082P04U = N3.frac (78453579600774975811) (800359831592118445000) := by simp only [q11EdgeS005G012082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082Y = N3.frac (178829029482500000) (160071966318423689) := by simp only [q11EdgeS005G012082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (160071966318423689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (178829029482500000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (78453579600774975811 : Int) * 160071966318423689 * (894145147412500000000 : Int) = (78453579600774975811 : Int) * 800359831592118445000 * (178829029482500000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082P04U / q11EdgeS005G012082Y) = N3.frac (78453579600774975811) (894145147412500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G012082P04AtanArgument = N3.frac (78453579600774975811) (894145147412500000000) := by simp only [q11EdgeS005G012082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (78453579600774975811 : Int) * 894145147412500000000 = (78453579600774975811 : Int) * 894145147412500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G012082P04U / q11EdgeS005G012082Y) = q11EdgeS005G012082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G012082P04LogK : Int := 0
def q11EdgeS005G012082P04LogDown : Rat := ((1382852769859 : Rat) / 1099511627776)
def q11EdgeS005G012082P04LogUp : Rat := ((345713192465 : Rat) / 274877906944)
def q11EdgeS005G012082P04LogY : Rat := ((283341142083 : Rat) / 2482364397635)
theorem q11EdgeS005G012082P04LogK_exact : logRed q11EdgeS005G012082P04LogArgument = q11EdgeS005G012082P04LogK := by
  have hBridge1 : q11EdgeS005G012082P04LogArgument = N3.frac (805650508793496490858109576698707635107721) (640575860026164198494969842909218025000000) := by simp only [q11EdgeS005G012082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (640575860026164198494969842909218025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (231193227814081111421483395258606867202681 : Int) * 805650508793496490858109576698707635107721 + (-290771090890651732352033414734153374564855 : Int) * 640575860026164198494969842909218025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G012082P04LogArgument.num = (805650508793496490858109576698707635107721 : Int) ∧ q11EdgeS005G012082P04LogArgument.den = (640575860026164198494969842909218025000000 : Nat) := N3.canonical hInt2 (231193227814081111421483395258606867202681) (-290771090890651732352033414734153374564855) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 805650508793496490858109576698707635107721 := by decide +kernel
  have hInt6 : (805650508793496490858109576698707635107721 : Nat) < 2 ^ (139 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 805650508793496490858109576698707635107721 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 640575860026164198494969842909218025000000 := by decide +kernel
  have hInt9 : (640575860026164198494969842909218025000000 : Nat) < 2 ^ (138 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 640575860026164198494969842909218025000000 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (640575860026164198494969842909218025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1281151720052328396989939685818436050000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (805650508793496490858109576698707635107721 : Int) * 1 * (1281151720052328396989939685818436050000000 : Int) = (805650508793496490858109576698707635107721 : Int) * 640575860026164198494969842909218025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G012082P04LogArgument / pow2z (1 : Int)) = N3.frac (805650508793496490858109576698707635107721) (1281151720052328396989939685818436050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1281151720052328396989939685818436050000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (805650508793496490858109576698707635107721 : Int) * 3 ≤ (4 : Int) * 1281151720052328396989939685818436050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G012082P04LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (1281151720052328396989939685818436050000000 : Int) := by decide +kernel
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : (805650508793496490858109576698707635107721 : Int) * 3 < (2 : Int) * 1281151720052328396989939685818436050000000 := by decide +kernel
  have hBridge46 : (q11EdgeS005G012082P04LogArgument / pow2z (1 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 138 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G012082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G012082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 805650508793496490858109576698707635107721 : Int) - (Nat.log2 640575860026164198494969842909218025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS005G012082P04LogArgument 1 he hBridge42 hBridge46
theorem q11EdgeS005G012082P04LogDown_exact : rdn (q11EdgeS005G012082P04LogArgument / pow2z q11EdgeS005G012082P04LogK) = q11EdgeS005G012082P04LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G012082P04LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G012082P04LogK]
  have hBridge8 : pow2z q11EdgeS005G012082P04LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082P04LogArgument = N3.frac (805650508793496490858109576698707635107721) (640575860026164198494969842909218025000000) := by simp only [q11EdgeS005G012082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (640575860026164198494969842909218025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (640575860026164198494969842909218025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (805650508793496490858109576698707635107721 : Int) * 1 * (640575860026164198494969842909218025000000 : Int) = (805650508793496490858109576698707635107721 : Int) * 640575860026164198494969842909218025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082P04LogArgument / pow2z q11EdgeS005G012082P04LogK) = N3.frac (805650508793496490858109576698707635107721) (640575860026164198494969842909218025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (640575860026164198494969842909218025000000 : Nat) := by decide +kernel
  have hInt17 : (1382852769859 : Int) * 640575860026164198494969842909218025000000 ≤ (805650508793496490858109576698707635107721 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (805650508793496490858109576698707635107721 : Int) * 1099511627776 < ((1382852769859 : Int)+1) * 640575860026164198494969842909218025000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G012082P04LogArgument / pow2z q11EdgeS005G012082P04LogK)) = N3.frac (1382852769859) 1099511627776 := root129_rdn_cert (1382852769859 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G012082P04LogDown = N3.frac (1382852769859) (1099511627776) := by simp only [q11EdgeS005G012082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1382852769859 : Int) * 1099511627776 = (1382852769859 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G012082P04LogArgument / pow2z q11EdgeS005G012082P04LogK)) = q11EdgeS005G012082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G012082P04LogUp_exact : rup (q11EdgeS005G012082P04LogArgument / pow2z q11EdgeS005G012082P04LogK) = q11EdgeS005G012082P04LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G012082P04LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G012082P04LogK]
  have hBridge8 : pow2z q11EdgeS005G012082P04LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082P04LogArgument = N3.frac (805650508793496490858109576698707635107721) (640575860026164198494969842909218025000000) := by simp only [q11EdgeS005G012082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (640575860026164198494969842909218025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (640575860026164198494969842909218025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (805650508793496490858109576698707635107721 : Int) * 1 * (640575860026164198494969842909218025000000 : Int) = (805650508793496490858109576698707635107721 : Int) * 640575860026164198494969842909218025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082P04LogArgument / pow2z q11EdgeS005G012082P04LogK) = N3.frac (805650508793496490858109576698707635107721) (640575860026164198494969842909218025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (640575860026164198494969842909218025000000 : Nat) := by decide +kernel
  have hInt17 : ((1382852769860 : Int)-1) * 640575860026164198494969842909218025000000 < (805650508793496490858109576698707635107721 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (805650508793496490858109576698707635107721 : Int) * 1099511627776 ≤ (1382852769860 : Int) * 640575860026164198494969842909218025000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G012082P04LogArgument / pow2z q11EdgeS005G012082P04LogK)) = N3.frac (1382852769860) 1099511627776 := root129_rup_cert (1382852769860 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G012082P04LogUp = N3.frac (345713192465) (274877906944) := by simp only [q11EdgeS005G012082P04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1382852769860 : Int) * 274877906944 = (345713192465 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G012082P04LogArgument / pow2z q11EdgeS005G012082P04LogK)) = q11EdgeS005G012082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G012082P04LogY_exact : logCoordinate q11EdgeS005G012082P04LogDown = q11EdgeS005G012082P04LogY := by
  have hBridge1 : q11EdgeS005G012082P04LogDown = N3.frac (1382852769859) (1099511627776) := by simp only [q11EdgeS005G012082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1382852769859 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (283341142083 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G012082P04LogDown - (1 : Rat)) = N3.frac (283341142083) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1382852769859 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2482364397635 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G012082P04LogDown + (1 : Rat)) = N3.frac (2482364397635) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2482364397635 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2482364397635 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (283341142083 : Int) * 1099511627776 * (2482364397635 : Int) = (283341142083 : Int) * 1099511627776 * (2482364397635 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G012082P04LogDown - (1 : Rat)) / (q11EdgeS005G012082P04LogDown + (1 : Rat))) = N3.frac (283341142083) (2482364397635) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G012082P04LogDown = ((q11EdgeS005G012082P04LogDown - (1 : Rat)) / (q11EdgeS005G012082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G012082P04LogDown = N3.frac (283341142083) (2482364397635) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G012082P04LogY = N3.frac (283341142083) (2482364397635) := by simp only [q11EdgeS005G012082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2482364397635 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2482364397635 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (283341142083 : Int) * 2482364397635 = (283341142083 : Int) * 2482364397635 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G012082P04LogDown = q11EdgeS005G012082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G012082P04LogH0 : Rat := ((687136217069865025130248000092375816605489038934031935983222501168176454548203998485663623893893345155929056054684791257827068 : Rat) / 684141702957505600756670327870878343347198557604782671901486153868405230318376465802110380914523023265250389603405693095703125)
def q11EdgeS005G012082P04LogH1 : Rat := ((111899549639976952931789040038977806456416472853074888522962055068095778921815795774448022151258536461 : Rat) / 333070563064978728812228939735618943177312287634418829377120913607772856147027167270062277763715234375)
def q11EdgeS005G012082P04LogH2 : Rat := ((3637288580357756904782628007199670597965604352368217721440288030020972695008 : Rat) / 18017060159848945781901439355959184148884433559538960158543564220320791453125)
def q11EdgeS005G012082P04LogH3 : Rat := ((421968346753888015499231998087434336710495271769447 : Rat) / 2923835001956811408478607473551378232513660974348125)
def q11EdgeS005G012082P04LogH4 : Rat := ((68506002854275629471735476 : Rat) / 610051167261931862965729275)
def q11EdgeS005G012082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G012082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G012082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G012082P04LogP1 : Rat := ((80282202796898793578889 : Rat) / 6162133002645776393593225)
def q11EdgeS005G012082P04LogP2 : Rat := ((6445232085922384474361026474644740097066474321 : Rat) / 37971883142296252058163733422745171850826765900625)
def q11EdgeS005G012082P04LogP3 : Rat := ((517437429395099900299810184652541572574009040897930019221108806209369 : Rat) / 233987794283752542622096615012456936998499137136869612448617717147023265625)
def q11EdgeS005G012082P04LogP4 : Rat := ((41541016641403411243565888534371702806158575321068725453416528036209635037343517109352411041 : Rat) / 1441863909372202289230428310543804948819533712703111815485371920379969074229554836666936267375390625)
def q11EdgeS005G012082P04LogP5 : Rat := ((3335004322394496270519957692231577908157952215314636578447313586855807561723248738546404480331128928128681388113449 : Rat) / 8884957181266306503333380881439978485028552696166008725993326673615652341797096958468965985902896406042212851992281728515625)
def q11EdgeS005G012082P04LogP6 : Rat := ((267741493339008994374684153486172687296911867651020024759054880306891153262073949283129134248460763370128707561701152479354295250663378161 : Rat) / 54750287873775699060586230647768918562315822306792215739985026744715470326982070609158816466721647211063725656704030030339947562759996885039306640625)
theorem q11EdgeS005G012082P04LogH6_exact : hsum (q11EdgeS005G012082P04LogY ^ 2) 6 0 = q11EdgeS005G012082P04LogH6 := by
  have hBridge1 : q11EdgeS005G012082P04LogY = N3.frac (283341142083) (2482364397635) := by simp only [q11EdgeS005G012082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2482364397635 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2482364397635 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6162133002645776393593225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (283341142083 : Int) * (283341142083 : Int) * (6162133002645776393593225 : Int) = (80282202796898793578889 : Int) * 2482364397635 * 2482364397635 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082P04LogY * q11EdgeS005G012082P04LogY) = N3.frac (80282202796898793578889) (6162133002645776393593225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P04LogY ^ 2) = (q11EdgeS005G012082P04LogY * q11EdgeS005G012082P04LogY) := pow_two q11EdgeS005G012082P04LogY
  have hBridge8 : (q11EdgeS005G012082P04LogY ^ 2) = N3.frac (80282202796898793578889) (6162133002645776393593225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082P04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G012082P04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G012082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G012082P04LogH5_exact : hsum (q11EdgeS005G012082P04LogY ^ 2) 5 1 = q11EdgeS005G012082P04LogH5 := by
  have hBridge1 : q11EdgeS005G012082P04LogY = N3.frac (283341142083) (2482364397635) := by simp only [q11EdgeS005G012082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2482364397635 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2482364397635 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6162133002645776393593225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (283341142083 : Int) * (283341142083 : Int) * (6162133002645776393593225 : Int) = (80282202796898793578889 : Int) * 2482364397635 * 2482364397635 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082P04LogY * q11EdgeS005G012082P04LogY) = N3.frac (80282202796898793578889) (6162133002645776393593225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P04LogY ^ 2) = (q11EdgeS005G012082P04LogY * q11EdgeS005G012082P04LogY) := pow_two q11EdgeS005G012082P04LogY
  have hBridge8 : (q11EdgeS005G012082P04LogY ^ 2) = N3.frac (80282202796898793578889) (6162133002645776393593225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082P04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G012082P04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G012082P04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G012082P04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6162133002645776393593225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (80282202796898793578889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6162133002645776393593225 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G012082P04LogY ^ 2) * q11EdgeS005G012082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G012082P04LogY ^ 2) * q11EdgeS005G012082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G012082P04LogY ^ 2) * q11EdgeS005G012082P04LogH6)) = q11EdgeS005G012082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G012082P04LogY ^ 2) 5 0 q11EdgeS005G012082P04LogH6 q11EdgeS005G012082P04LogH5 q11EdgeS005G012082P04LogH6_exact hBridge32
theorem q11EdgeS005G012082P04LogH4_exact : hsum (q11EdgeS005G012082P04LogY ^ 2) 4 2 = q11EdgeS005G012082P04LogH4 := by
  have hBridge1 : q11EdgeS005G012082P04LogY = N3.frac (283341142083) (2482364397635) := by simp only [q11EdgeS005G012082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2482364397635 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2482364397635 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6162133002645776393593225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (283341142083 : Int) * (283341142083 : Int) * (6162133002645776393593225 : Int) = (80282202796898793578889 : Int) * 2482364397635 * 2482364397635 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082P04LogY * q11EdgeS005G012082P04LogY) = N3.frac (80282202796898793578889) (6162133002645776393593225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P04LogY ^ 2) = (q11EdgeS005G012082P04LogY * q11EdgeS005G012082P04LogY) := pow_two q11EdgeS005G012082P04LogY
  have hBridge8 : (q11EdgeS005G012082P04LogY ^ 2) = N3.frac (80282202796898793578889) (6162133002645776393593225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082P04LogH4 = N3.frac (68506002854275629471735476) (610051167261931862965729275) := by simp only [q11EdgeS005G012082P04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G012082P04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G012082P04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6162133002645776393593225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (67783463029103540329525475 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (80282202796898793578889 : Int) * (1 : Int) * (67783463029103540329525475 : Int) = (80282202796898793578889 : Int) * 6162133002645776393593225 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G012082P04LogY ^ 2) * q11EdgeS005G012082P04LogH5) = N3.frac (80282202796898793578889) (67783463029103540329525475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (67783463029103540329525475 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (610051167261931862965729275 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 67783463029103540329525475 + (80282202796898793578889 : Int) * 9) * (610051167261931862965729275 : Int) = (68506002854275629471735476 : Int) * 9 * 67783463029103540329525475 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G012082P04LogY ^ 2) * q11EdgeS005G012082P04LogH5)) = N3.frac (68506002854275629471735476) (610051167261931862965729275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (610051167261931862965729275 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (610051167261931862965729275 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (68506002854275629471735476 : Int) * 610051167261931862965729275 = (68506002854275629471735476 : Int) * 610051167261931862965729275 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G012082P04LogY ^ 2) * q11EdgeS005G012082P04LogH5)) = q11EdgeS005G012082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G012082P04LogY ^ 2) 4 1 q11EdgeS005G012082P04LogH5 q11EdgeS005G012082P04LogH4 q11EdgeS005G012082P04LogH5_exact hBridge32
theorem q11EdgeS005G012082P04LogH3_exact : hsum (q11EdgeS005G012082P04LogY ^ 2) 3 3 = q11EdgeS005G012082P04LogH3 := by
  have hBridge1 : q11EdgeS005G012082P04LogY = N3.frac (283341142083) (2482364397635) := by simp only [q11EdgeS005G012082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2482364397635 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2482364397635 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6162133002645776393593225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (283341142083 : Int) * (283341142083 : Int) * (6162133002645776393593225 : Int) = (80282202796898793578889 : Int) * 2482364397635 * 2482364397635 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082P04LogY * q11EdgeS005G012082P04LogY) = N3.frac (80282202796898793578889) (6162133002645776393593225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P04LogY ^ 2) = (q11EdgeS005G012082P04LogY * q11EdgeS005G012082P04LogY) := pow_two q11EdgeS005G012082P04LogY
  have hBridge8 : (q11EdgeS005G012082P04LogY ^ 2) = N3.frac (80282202796898793578889) (6162133002645776393593225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082P04LogH3 = N3.frac (421968346753888015499231998087434336710495271769447) (2923835001956811408478607473551378232513660974348125) := by simp only [q11EdgeS005G012082P04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G012082P04LogH4 = N3.frac (68506002854275629471735476) (610051167261931862965729275) := by simp only [q11EdgeS005G012082P04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6162133002645776393593225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (610051167261931862965729275 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (417690714565258772639801067650196890359094424906875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (80282202796898793578889 : Int) * (68506002854275629471735476 : Int) * (417690714565258772639801067650196890359094424906875 : Int) = (611090312661320408490132919605349478771549551796 : Int) * 6162133002645776393593225 * 610051167261931862965729275 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G012082P04LogY ^ 2) * q11EdgeS005G012082P04LogH4) = N3.frac (611090312661320408490132919605349478771549551796) (417690714565258772639801067650196890359094424906875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (417690714565258772639801067650196890359094424906875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2923835001956811408478607473551378232513660974348125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 417690714565258772639801067650196890359094424906875 + (611090312661320408490132919605349478771549551796 : Int) * 7) * (2923835001956811408478607473551378232513660974348125 : Int) = (421968346753888015499231998087434336710495271769447 : Int) * 7 * 417690714565258772639801067650196890359094424906875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G012082P04LogY ^ 2) * q11EdgeS005G012082P04LogH4)) = N3.frac (421968346753888015499231998087434336710495271769447) (2923835001956811408478607473551378232513660974348125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2923835001956811408478607473551378232513660974348125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2923835001956811408478607473551378232513660974348125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (421968346753888015499231998087434336710495271769447 : Int) * 2923835001956811408478607473551378232513660974348125 = (421968346753888015499231998087434336710495271769447 : Int) * 2923835001956811408478607473551378232513660974348125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G012082P04LogY ^ 2) * q11EdgeS005G012082P04LogH4)) = q11EdgeS005G012082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G012082P04LogY ^ 2) 3 2 q11EdgeS005G012082P04LogH4 q11EdgeS005G012082P04LogH3 q11EdgeS005G012082P04LogH4_exact hBridge32
theorem q11EdgeS005G012082P04LogH2_exact : hsum (q11EdgeS005G012082P04LogY ^ 2) 2 4 = q11EdgeS005G012082P04LogH2 := by
  have hBridge1 : q11EdgeS005G012082P04LogY = N3.frac (283341142083) (2482364397635) := by simp only [q11EdgeS005G012082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2482364397635 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2482364397635 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6162133002645776393593225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (283341142083 : Int) * (283341142083 : Int) * (6162133002645776393593225 : Int) = (80282202796898793578889 : Int) * 2482364397635 * 2482364397635 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082P04LogY * q11EdgeS005G012082P04LogY) = N3.frac (80282202796898793578889) (6162133002645776393593225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P04LogY ^ 2) = (q11EdgeS005G012082P04LogY * q11EdgeS005G012082P04LogY) := pow_two q11EdgeS005G012082P04LogY
  have hBridge8 : (q11EdgeS005G012082P04LogY ^ 2) = N3.frac (80282202796898793578889) (6162133002645776393593225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082P04LogH2 = N3.frac (3637288580357756904782628007199670597965604352368217721440288030020972695008) (18017060159848945781901439355959184148884433559538960158543564220320791453125) := by simp only [q11EdgeS005G012082P04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G012082P04LogH3 = N3.frac (421968346753888015499231998087434336710495271769447) (2923835001956811408478607473551378232513660974348125) := by simp only [q11EdgeS005G012082P04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6162133002645776393593225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2923835001956811408478607473551378232513660974348125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (18017060159848945781901439355959184148884433559538960158543564220320791453125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (80282202796898793578889 : Int) * (421968346753888015499231998087434336710495271769447 : Int) * (18017060159848945781901439355959184148884433559538960158543564220320791453125 : Int) = (33876548387967748402340136007833768188717640460425689731575185956814404383 : Int) * 6162133002645776393593225 * 2923835001956811408478607473551378232513660974348125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G012082P04LogY ^ 2) * q11EdgeS005G012082P04LogH3) = N3.frac (33876548387967748402340136007833768188717640460425689731575185956814404383) (18017060159848945781901439355959184148884433559538960158543564220320791453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (18017060159848945781901439355959184148884433559538960158543564220320791453125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (18017060159848945781901439355959184148884433559538960158543564220320791453125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 18017060159848945781901439355959184148884433559538960158543564220320791453125 + (33876548387967748402340136007833768188717640460425689731575185956814404383 : Int) * 5) * (18017060159848945781901439355959184148884433559538960158543564220320791453125 : Int) = (3637288580357756904782628007199670597965604352368217721440288030020972695008 : Int) * 5 * 18017060159848945781901439355959184148884433559538960158543564220320791453125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G012082P04LogY ^ 2) * q11EdgeS005G012082P04LogH3)) = N3.frac (3637288580357756904782628007199670597965604352368217721440288030020972695008) (18017060159848945781901439355959184148884433559538960158543564220320791453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18017060159848945781901439355959184148884433559538960158543564220320791453125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (18017060159848945781901439355959184148884433559538960158543564220320791453125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3637288580357756904782628007199670597965604352368217721440288030020972695008 : Int) * 18017060159848945781901439355959184148884433559538960158543564220320791453125 = (3637288580357756904782628007199670597965604352368217721440288030020972695008 : Int) * 18017060159848945781901439355959184148884433559538960158543564220320791453125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G012082P04LogY ^ 2) * q11EdgeS005G012082P04LogH3)) = q11EdgeS005G012082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G012082P04LogY ^ 2) 2 3 q11EdgeS005G012082P04LogH3 q11EdgeS005G012082P04LogH2 q11EdgeS005G012082P04LogH3_exact hBridge32
theorem q11EdgeS005G012082P04LogH1_exact : hsum (q11EdgeS005G012082P04LogY ^ 2) 1 5 = q11EdgeS005G012082P04LogH1 := by
  have hBridge1 : q11EdgeS005G012082P04LogY = N3.frac (283341142083) (2482364397635) := by simp only [q11EdgeS005G012082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2482364397635 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2482364397635 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6162133002645776393593225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (283341142083 : Int) * (283341142083 : Int) * (6162133002645776393593225 : Int) = (80282202796898793578889 : Int) * 2482364397635 * 2482364397635 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082P04LogY * q11EdgeS005G012082P04LogY) = N3.frac (80282202796898793578889) (6162133002645776393593225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P04LogY ^ 2) = (q11EdgeS005G012082P04LogY * q11EdgeS005G012082P04LogY) := pow_two q11EdgeS005G012082P04LogY
  have hBridge8 : (q11EdgeS005G012082P04LogY ^ 2) = N3.frac (80282202796898793578889) (6162133002645776393593225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082P04LogH1 = N3.frac (111899549639976952931789040038977806456416472853074888522962055068095778921815795774448022151258536461) (333070563064978728812228939735618943177312287634418829377120913607772856147027167270062277763715234375) := by simp only [q11EdgeS005G012082P04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G012082P04LogH2 = N3.frac (3637288580357756904782628007199670597965604352368217721440288030020972695008) (18017060159848945781901439355959184148884433559538960158543564220320791453125) := by simp only [q11EdgeS005G012082P04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6162133002645776393593225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (18017060159848945781901439355959184148884433559538960158543564220320791453125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (111023521021659576270742979911872981059104095878139609792373637869257618715675722423354092587905078125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (80282202796898793578889 : Int) * (3637288580357756904782628007199670597965604352368217721440288030020972695008 : Int) * (111023521021659576270742979911872981059104095878139609792373637869257618715675722423354092587905078125 : Int) = (292009539439125553682020042368275132437458991645092910196139066279386735380024450364643187784486112 : Int) * 6162133002645776393593225 * 18017060159848945781901439355959184148884433559538960158543564220320791453125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G012082P04LogY ^ 2) * q11EdgeS005G012082P04LogH2) = N3.frac (292009539439125553682020042368275132437458991645092910196139066279386735380024450364643187784486112) (111023521021659576270742979911872981059104095878139609792373637869257618715675722423354092587905078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (111023521021659576270742979911872981059104095878139609792373637869257618715675722423354092587905078125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (333070563064978728812228939735618943177312287634418829377120913607772856147027167270062277763715234375 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 111023521021659576270742979911872981059104095878139609792373637869257618715675722423354092587905078125 + (292009539439125553682020042368275132437458991645092910196139066279386735380024450364643187784486112 : Int) * 3) * (333070563064978728812228939735618943177312287634418829377120913607772856147027167270062277763715234375 : Int) = (111899549639976952931789040038977806456416472853074888522962055068095778921815795774448022151258536461 : Int) * 3 * 111023521021659576270742979911872981059104095878139609792373637869257618715675722423354092587905078125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G012082P04LogY ^ 2) * q11EdgeS005G012082P04LogH2)) = N3.frac (111899549639976952931789040038977806456416472853074888522962055068095778921815795774448022151258536461) (333070563064978728812228939735618943177312287634418829377120913607772856147027167270062277763715234375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (333070563064978728812228939735618943177312287634418829377120913607772856147027167270062277763715234375 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (333070563064978728812228939735618943177312287634418829377120913607772856147027167270062277763715234375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (111899549639976952931789040038977806456416472853074888522962055068095778921815795774448022151258536461 : Int) * 333070563064978728812228939735618943177312287634418829377120913607772856147027167270062277763715234375 = (111899549639976952931789040038977806456416472853074888522962055068095778921815795774448022151258536461 : Int) * 333070563064978728812228939735618943177312287634418829377120913607772856147027167270062277763715234375 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G012082P04LogY ^ 2) * q11EdgeS005G012082P04LogH2)) = q11EdgeS005G012082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G012082P04LogY ^ 2) 1 4 q11EdgeS005G012082P04LogH2 q11EdgeS005G012082P04LogH1 q11EdgeS005G012082P04LogH2_exact hBridge32
theorem q11EdgeS005G012082P04LogH0_exact : hsum (q11EdgeS005G012082P04LogY ^ 2) 0 6 = q11EdgeS005G012082P04LogH0 := by
  have hBridge1 : q11EdgeS005G012082P04LogY = N3.frac (283341142083) (2482364397635) := by simp only [q11EdgeS005G012082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2482364397635 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2482364397635 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6162133002645776393593225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (283341142083 : Int) * (283341142083 : Int) * (6162133002645776393593225 : Int) = (80282202796898793578889 : Int) * 2482364397635 * 2482364397635 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082P04LogY * q11EdgeS005G012082P04LogY) = N3.frac (80282202796898793578889) (6162133002645776393593225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P04LogY ^ 2) = (q11EdgeS005G012082P04LogY * q11EdgeS005G012082P04LogY) := pow_two q11EdgeS005G012082P04LogY
  have hBridge8 : (q11EdgeS005G012082P04LogY ^ 2) = N3.frac (80282202796898793578889) (6162133002645776393593225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082P04LogH0 = N3.frac (687136217069865025130248000092375816605489038934031935983222501168176454548203998485663623893893345155929056054684791257827068) (684141702957505600756670327870878343347198557604782671901486153868405230318376465802110380914523023265250389603405693095703125) := by simp only [q11EdgeS005G012082P04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G012082P04LogH1 = N3.frac (111899549639976952931789040038977806456416472853074888522962055068095778921815795774448022151258536461) (333070563064978728812228939735618943177312287634418829377120913607772856147027167270062277763715234375) := by simp only [q11EdgeS005G012082P04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6162133002645776393593225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (333070563064978728812228939735618943177312287634418829377120913607772856147027167270062277763715234375 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (684141702957505600756670327870878343347198557604782671901486153868405230318376465802110380914523023265250389603405693095703125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (80282202796898793578889 : Int) * (111899549639976952931789040038977806456416472853074888522962055068095778921815795774448022151258536461 : Int) * (684141702957505600756670327870878343347198557604782671901486153868405230318376465802110380914523023265250389603405693095703125 : Int) = (2994514112359424373577672221497473258290481329249264081736347299771224229827532683553242979370321890678666451279098162123943 : Int) * 6162133002645776393593225 * 333070563064978728812228939735618943177312287634418829377120913607772856147027167270062277763715234375 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G012082P04LogY ^ 2) * q11EdgeS005G012082P04LogH1) = N3.frac (2994514112359424373577672221497473258290481329249264081736347299771224229827532683553242979370321890678666451279098162123943) (684141702957505600756670327870878343347198557604782671901486153868405230318376465802110380914523023265250389603405693095703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (684141702957505600756670327870878343347198557604782671901486153868405230318376465802110380914523023265250389603405693095703125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (684141702957505600756670327870878343347198557604782671901486153868405230318376465802110380914523023265250389603405693095703125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 684141702957505600756670327870878343347198557604782671901486153868405230318376465802110380914523023265250389603405693095703125 + (2994514112359424373577672221497473258290481329249264081736347299771224229827532683553242979370321890678666451279098162123943 : Int) * 1) * (684141702957505600756670327870878343347198557604782671901486153868405230318376465802110380914523023265250389603405693095703125 : Int) = (687136217069865025130248000092375816605489038934031935983222501168176454548203998485663623893893345155929056054684791257827068 : Int) * 1 * 684141702957505600756670327870878343347198557604782671901486153868405230318376465802110380914523023265250389603405693095703125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G012082P04LogY ^ 2) * q11EdgeS005G012082P04LogH1)) = N3.frac (687136217069865025130248000092375816605489038934031935983222501168176454548203998485663623893893345155929056054684791257827068) (684141702957505600756670327870878343347198557604782671901486153868405230318376465802110380914523023265250389603405693095703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (684141702957505600756670327870878343347198557604782671901486153868405230318376465802110380914523023265250389603405693095703125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (684141702957505600756670327870878343347198557604782671901486153868405230318376465802110380914523023265250389603405693095703125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (687136217069865025130248000092375816605489038934031935983222501168176454548203998485663623893893345155929056054684791257827068 : Int) * 684141702957505600756670327870878343347198557604782671901486153868405230318376465802110380914523023265250389603405693095703125 = (687136217069865025130248000092375816605489038934031935983222501168176454548203998485663623893893345155929056054684791257827068 : Int) * 684141702957505600756670327870878343347198557604782671901486153868405230318376465802110380914523023265250389603405693095703125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G012082P04LogY ^ 2) * q11EdgeS005G012082P04LogH1)) = q11EdgeS005G012082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G012082P04LogY ^ 2) 0 5 q11EdgeS005G012082P04LogH1 q11EdgeS005G012082P04LogH0 q11EdgeS005G012082P04LogH1_exact hBridge32
theorem q11EdgeS005G012082P04LogP0_exact : (q11EdgeS005G012082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G012082P04LogP0 := by
  have hBridge1 : q11EdgeS005G012082P04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G012082P04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G012082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G012082P04LogP1_exact : (q11EdgeS005G012082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G012082P04LogP1 := by
  have hBridge1 : q11EdgeS005G012082P04LogP1 = N3.frac (80282202796898793578889) (6162133002645776393593225) := by simp only [q11EdgeS005G012082P04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082P04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G012082P04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082P04LogY = N3.frac (283341142083) (2482364397635) := by simp only [q11EdgeS005G012082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2482364397635 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2482364397635 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6162133002645776393593225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (283341142083 : Int) * (283341142083 : Int) * (6162133002645776393593225 : Int) = (80282202796898793578889 : Int) * 2482364397635 * 2482364397635 := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082P04LogY * q11EdgeS005G012082P04LogY) = N3.frac (80282202796898793578889) (6162133002645776393593225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P04LogY ^ 2) = (q11EdgeS005G012082P04LogY * q11EdgeS005G012082P04LogY) := pow_two q11EdgeS005G012082P04LogY
  have hBridge10 : (q11EdgeS005G012082P04LogY ^ 2) = N3.frac (80282202796898793578889) (6162133002645776393593225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6162133002645776393593225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6162133002645776393593225 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (80282202796898793578889 : Int) * (6162133002645776393593225 : Int) = (80282202796898793578889 : Int) * 1 * 6162133002645776393593225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082P04LogP0 * (q11EdgeS005G012082P04LogY ^ 2)) = N3.frac (80282202796898793578889) (6162133002645776393593225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6162133002645776393593225 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6162133002645776393593225 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (80282202796898793578889 : Int) * 6162133002645776393593225 = (80282202796898793578889 : Int) * 6162133002645776393593225 := by decide +kernel
  have hBridge19 : (q11EdgeS005G012082P04LogP0 * (q11EdgeS005G012082P04LogY ^ 2)) = q11EdgeS005G012082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P04LogY ^ 2) 0 q11EdgeS005G012082P04LogP0 q11EdgeS005G012082P04LogP1 q11EdgeS005G012082P04LogP0_exact hBridge19
theorem q11EdgeS005G012082P04LogP2_exact : (q11EdgeS005G012082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G012082P04LogP2 := by
  have hBridge1 : q11EdgeS005G012082P04LogP2 = N3.frac (6445232085922384474361026474644740097066474321) (37971883142296252058163733422745171850826765900625) := by simp only [q11EdgeS005G012082P04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082P04LogP1 = N3.frac (80282202796898793578889) (6162133002645776393593225) := by simp only [q11EdgeS005G012082P04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082P04LogY = N3.frac (283341142083) (2482364397635) := by simp only [q11EdgeS005G012082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2482364397635 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2482364397635 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6162133002645776393593225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (283341142083 : Int) * (283341142083 : Int) * (6162133002645776393593225 : Int) = (80282202796898793578889 : Int) * 2482364397635 * 2482364397635 := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082P04LogY * q11EdgeS005G012082P04LogY) = N3.frac (80282202796898793578889) (6162133002645776393593225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P04LogY ^ 2) = (q11EdgeS005G012082P04LogY * q11EdgeS005G012082P04LogY) := pow_two q11EdgeS005G012082P04LogY
  have hBridge10 : (q11EdgeS005G012082P04LogY ^ 2) = N3.frac (80282202796898793578889) (6162133002645776393593225) := hBridge9.trans hBridge8
  have hInt11 : (6162133002645776393593225 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6162133002645776393593225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (37971883142296252058163733422745171850826765900625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (80282202796898793578889 : Int) * (80282202796898793578889 : Int) * (37971883142296252058163733422745171850826765900625 : Int) = (6445232085922384474361026474644740097066474321 : Int) * 6162133002645776393593225 * 6162133002645776393593225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082P04LogP1 * (q11EdgeS005G012082P04LogY ^ 2)) = N3.frac (6445232085922384474361026474644740097066474321) (37971883142296252058163733422745171850826765900625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (37971883142296252058163733422745171850826765900625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (37971883142296252058163733422745171850826765900625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6445232085922384474361026474644740097066474321 : Int) * 37971883142296252058163733422745171850826765900625 = (6445232085922384474361026474644740097066474321 : Int) * 37971883142296252058163733422745171850826765900625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G012082P04LogP1 * (q11EdgeS005G012082P04LogY ^ 2)) = q11EdgeS005G012082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P04LogY ^ 2) 1 q11EdgeS005G012082P04LogP1 q11EdgeS005G012082P04LogP2 q11EdgeS005G012082P04LogP1_exact hBridge19
theorem q11EdgeS005G012082P04LogP3_exact : (q11EdgeS005G012082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G012082P04LogP3 := by
  have hBridge1 : q11EdgeS005G012082P04LogP3 = N3.frac (517437429395099900299810184652541572574009040897930019221108806209369) (233987794283752542622096615012456936998499137136869612448617717147023265625) := by simp only [q11EdgeS005G012082P04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082P04LogP2 = N3.frac (6445232085922384474361026474644740097066474321) (37971883142296252058163733422745171850826765900625) := by simp only [q11EdgeS005G012082P04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082P04LogY = N3.frac (283341142083) (2482364397635) := by simp only [q11EdgeS005G012082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2482364397635 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2482364397635 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6162133002645776393593225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (283341142083 : Int) * (283341142083 : Int) * (6162133002645776393593225 : Int) = (80282202796898793578889 : Int) * 2482364397635 * 2482364397635 := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082P04LogY * q11EdgeS005G012082P04LogY) = N3.frac (80282202796898793578889) (6162133002645776393593225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P04LogY ^ 2) = (q11EdgeS005G012082P04LogY * q11EdgeS005G012082P04LogY) := pow_two q11EdgeS005G012082P04LogY
  have hBridge10 : (q11EdgeS005G012082P04LogY ^ 2) = N3.frac (80282202796898793578889) (6162133002645776393593225) := hBridge9.trans hBridge8
  have hInt11 : (37971883142296252058163733422745171850826765900625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6162133002645776393593225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (233987794283752542622096615012456936998499137136869612448617717147023265625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6445232085922384474361026474644740097066474321 : Int) * (80282202796898793578889 : Int) * (233987794283752542622096615012456936998499137136869612448617717147023265625 : Int) = (517437429395099900299810184652541572574009040897930019221108806209369 : Int) * 37971883142296252058163733422745171850826765900625 * 6162133002645776393593225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082P04LogP2 * (q11EdgeS005G012082P04LogY ^ 2)) = N3.frac (517437429395099900299810184652541572574009040897930019221108806209369) (233987794283752542622096615012456936998499137136869612448617717147023265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (233987794283752542622096615012456936998499137136869612448617717147023265625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (233987794283752542622096615012456936998499137136869612448617717147023265625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (517437429395099900299810184652541572574009040897930019221108806209369 : Int) * 233987794283752542622096615012456936998499137136869612448617717147023265625 = (517437429395099900299810184652541572574009040897930019221108806209369 : Int) * 233987794283752542622096615012456936998499137136869612448617717147023265625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G012082P04LogP2 * (q11EdgeS005G012082P04LogY ^ 2)) = q11EdgeS005G012082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P04LogY ^ 2) 2 q11EdgeS005G012082P04LogP2 q11EdgeS005G012082P04LogP3 q11EdgeS005G012082P04LogP2_exact hBridge19
theorem q11EdgeS005G012082P04LogP4_exact : (q11EdgeS005G012082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G012082P04LogP4 := by
  have hBridge1 : q11EdgeS005G012082P04LogP4 = N3.frac (41541016641403411243565888534371702806158575321068725453416528036209635037343517109352411041) (1441863909372202289230428310543804948819533712703111815485371920379969074229554836666936267375390625) := by simp only [q11EdgeS005G012082P04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082P04LogP3 = N3.frac (517437429395099900299810184652541572574009040897930019221108806209369) (233987794283752542622096615012456936998499137136869612448617717147023265625) := by simp only [q11EdgeS005G012082P04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082P04LogY = N3.frac (283341142083) (2482364397635) := by simp only [q11EdgeS005G012082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2482364397635 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2482364397635 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6162133002645776393593225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (283341142083 : Int) * (283341142083 : Int) * (6162133002645776393593225 : Int) = (80282202796898793578889 : Int) * 2482364397635 * 2482364397635 := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082P04LogY * q11EdgeS005G012082P04LogY) = N3.frac (80282202796898793578889) (6162133002645776393593225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P04LogY ^ 2) = (q11EdgeS005G012082P04LogY * q11EdgeS005G012082P04LogY) := pow_two q11EdgeS005G012082P04LogY
  have hBridge10 : (q11EdgeS005G012082P04LogY ^ 2) = N3.frac (80282202796898793578889) (6162133002645776393593225) := hBridge9.trans hBridge8
  have hInt11 : (233987794283752542622096615012456936998499137136869612448617717147023265625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6162133002645776393593225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1441863909372202289230428310543804948819533712703111815485371920379969074229554836666936267375390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (517437429395099900299810184652541572574009040897930019221108806209369 : Int) * (80282202796898793578889 : Int) * (1441863909372202289230428310543804948819533712703111815485371920379969074229554836666936267375390625 : Int) = (41541016641403411243565888534371702806158575321068725453416528036209635037343517109352411041 : Int) * 233987794283752542622096615012456936998499137136869612448617717147023265625 * 6162133002645776393593225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082P04LogP3 * (q11EdgeS005G012082P04LogY ^ 2)) = N3.frac (41541016641403411243565888534371702806158575321068725453416528036209635037343517109352411041) (1441863909372202289230428310543804948819533712703111815485371920379969074229554836666936267375390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1441863909372202289230428310543804948819533712703111815485371920379969074229554836666936267375390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1441863909372202289230428310543804948819533712703111815485371920379969074229554836666936267375390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (41541016641403411243565888534371702806158575321068725453416528036209635037343517109352411041 : Int) * 1441863909372202289230428310543804948819533712703111815485371920379969074229554836666936267375390625 = (41541016641403411243565888534371702806158575321068725453416528036209635037343517109352411041 : Int) * 1441863909372202289230428310543804948819533712703111815485371920379969074229554836666936267375390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G012082P04LogP3 * (q11EdgeS005G012082P04LogY ^ 2)) = q11EdgeS005G012082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P04LogY ^ 2) 3 q11EdgeS005G012082P04LogP3 q11EdgeS005G012082P04LogP4 q11EdgeS005G012082P04LogP3_exact hBridge19
theorem q11EdgeS005G012082P04LogP5_exact : (q11EdgeS005G012082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G012082P04LogP5 := by
  have hBridge1 : q11EdgeS005G012082P04LogP5 = N3.frac (3335004322394496270519957692231577908157952215314636578447313586855807561723248738546404480331128928128681388113449) (8884957181266306503333380881439978485028552696166008725993326673615652341797096958468965985902896406042212851992281728515625) := by simp only [q11EdgeS005G012082P04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082P04LogP4 = N3.frac (41541016641403411243565888534371702806158575321068725453416528036209635037343517109352411041) (1441863909372202289230428310543804948819533712703111815485371920379969074229554836666936267375390625) := by simp only [q11EdgeS005G012082P04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082P04LogY = N3.frac (283341142083) (2482364397635) := by simp only [q11EdgeS005G012082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2482364397635 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2482364397635 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6162133002645776393593225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (283341142083 : Int) * (283341142083 : Int) * (6162133002645776393593225 : Int) = (80282202796898793578889 : Int) * 2482364397635 * 2482364397635 := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082P04LogY * q11EdgeS005G012082P04LogY) = N3.frac (80282202796898793578889) (6162133002645776393593225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P04LogY ^ 2) = (q11EdgeS005G012082P04LogY * q11EdgeS005G012082P04LogY) := pow_two q11EdgeS005G012082P04LogY
  have hBridge10 : (q11EdgeS005G012082P04LogY ^ 2) = N3.frac (80282202796898793578889) (6162133002645776393593225) := hBridge9.trans hBridge8
  have hInt11 : (1441863909372202289230428310543804948819533712703111815485371920379969074229554836666936267375390625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6162133002645776393593225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8884957181266306503333380881439978485028552696166008725993326673615652341797096958468965985902896406042212851992281728515625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (41541016641403411243565888534371702806158575321068725453416528036209635037343517109352411041 : Int) * (80282202796898793578889 : Int) * (8884957181266306503333380881439978485028552696166008725993326673615652341797096958468965985902896406042212851992281728515625 : Int) = (3335004322394496270519957692231577908157952215314636578447313586855807561723248738546404480331128928128681388113449 : Int) * 1441863909372202289230428310543804948819533712703111815485371920379969074229554836666936267375390625 * 6162133002645776393593225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082P04LogP4 * (q11EdgeS005G012082P04LogY ^ 2)) = N3.frac (3335004322394496270519957692231577908157952215314636578447313586855807561723248738546404480331128928128681388113449) (8884957181266306503333380881439978485028552696166008725993326673615652341797096958468965985902896406042212851992281728515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8884957181266306503333380881439978485028552696166008725993326673615652341797096958468965985902896406042212851992281728515625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (8884957181266306503333380881439978485028552696166008725993326673615652341797096958468965985902896406042212851992281728515625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3335004322394496270519957692231577908157952215314636578447313586855807561723248738546404480331128928128681388113449 : Int) * 8884957181266306503333380881439978485028552696166008725993326673615652341797096958468965985902896406042212851992281728515625 = (3335004322394496270519957692231577908157952215314636578447313586855807561723248738546404480331128928128681388113449 : Int) * 8884957181266306503333380881439978485028552696166008725993326673615652341797096958468965985902896406042212851992281728515625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G012082P04LogP4 * (q11EdgeS005G012082P04LogY ^ 2)) = q11EdgeS005G012082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P04LogY ^ 2) 4 q11EdgeS005G012082P04LogP4 q11EdgeS005G012082P04LogP5 q11EdgeS005G012082P04LogP4_exact hBridge19
theorem q11EdgeS005G012082P04LogP6_exact : (q11EdgeS005G012082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G012082P04LogP6 := by
  have hBridge1 : q11EdgeS005G012082P04LogP6 = N3.frac (267741493339008994374684153486172687296911867651020024759054880306891153262073949283129134248460763370128707561701152479354295250663378161) (54750287873775699060586230647768918562315822306792215739985026744715470326982070609158816466721647211063725656704030030339947562759996885039306640625) := by simp only [q11EdgeS005G012082P04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082P04LogP5 = N3.frac (3335004322394496270519957692231577908157952215314636578447313586855807561723248738546404480331128928128681388113449) (8884957181266306503333380881439978485028552696166008725993326673615652341797096958468965985902896406042212851992281728515625) := by simp only [q11EdgeS005G012082P04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082P04LogY = N3.frac (283341142083) (2482364397635) := by simp only [q11EdgeS005G012082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2482364397635 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2482364397635 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6162133002645776393593225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (283341142083 : Int) * (283341142083 : Int) * (6162133002645776393593225 : Int) = (80282202796898793578889 : Int) * 2482364397635 * 2482364397635 := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082P04LogY * q11EdgeS005G012082P04LogY) = N3.frac (80282202796898793578889) (6162133002645776393593225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P04LogY ^ 2) = (q11EdgeS005G012082P04LogY * q11EdgeS005G012082P04LogY) := pow_two q11EdgeS005G012082P04LogY
  have hBridge10 : (q11EdgeS005G012082P04LogY ^ 2) = N3.frac (80282202796898793578889) (6162133002645776393593225) := hBridge9.trans hBridge8
  have hInt11 : (8884957181266306503333380881439978485028552696166008725993326673615652341797096958468965985902896406042212851992281728515625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6162133002645776393593225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (54750287873775699060586230647768918562315822306792215739985026744715470326982070609158816466721647211063725656704030030339947562759996885039306640625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3335004322394496270519957692231577908157952215314636578447313586855807561723248738546404480331128928128681388113449 : Int) * (80282202796898793578889 : Int) * (54750287873775699060586230647768918562315822306792215739985026744715470326982070609158816466721647211063725656704030030339947562759996885039306640625 : Int) = (267741493339008994374684153486172687296911867651020024759054880306891153262073949283129134248460763370128707561701152479354295250663378161 : Int) * 8884957181266306503333380881439978485028552696166008725993326673615652341797096958468965985902896406042212851992281728515625 * 6162133002645776393593225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082P04LogP5 * (q11EdgeS005G012082P04LogY ^ 2)) = N3.frac (267741493339008994374684153486172687296911867651020024759054880306891153262073949283129134248460763370128707561701152479354295250663378161) (54750287873775699060586230647768918562315822306792215739985026744715470326982070609158816466721647211063725656704030030339947562759996885039306640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (54750287873775699060586230647768918562315822306792215739985026744715470326982070609158816466721647211063725656704030030339947562759996885039306640625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (54750287873775699060586230647768918562315822306792215739985026744715470326982070609158816466721647211063725656704030030339947562759996885039306640625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (267741493339008994374684153486172687296911867651020024759054880306891153262073949283129134248460763370128707561701152479354295250663378161 : Int) * 54750287873775699060586230647768918562315822306792215739985026744715470326982070609158816466721647211063725656704030030339947562759996885039306640625 = (267741493339008994374684153486172687296911867651020024759054880306891153262073949283129134248460763370128707561701152479354295250663378161 : Int) * 54750287873775699060586230647768918562315822306792215739985026744715470326982070609158816466721647211063725656704030030339947562759996885039306640625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G012082P04LogP5 * (q11EdgeS005G012082P04LogY ^ 2)) = q11EdgeS005G012082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P04LogY ^ 2) 5 q11EdgeS005G012082P04LogP5 q11EdgeS005G012082P04LogP6 q11EdgeS005G012082P04LogP5_exact hBridge19
def q11EdgeS005G012082P04LogPositive : QI := ⟨((252098756615 : Rat) / 1099511627776), ((63024689155 : Rat) / 274877906944)⟩
theorem q11EdgeS005G012082P04LogPositive_exact : logPos q11EdgeS005G012082P04LogArgument q11EdgeS005G012082P04LogK = q11EdgeS005G012082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G012082P04LogArgument q11EdgeS005G012082P04LogK q11EdgeS005G012082P04LogDown q11EdgeS005G012082P04LogUp q11EdgeS005G012082P04LogY q11EdgeS005G012082P04LogH0 q11EdgeS005G012082P04LogP6 q11EdgeS005G012082P04LogPositive
    q11EdgeS005G012082P04LogDown_exact q11EdgeS005G012082P04LogUp_exact q11EdgeS005G012082P04LogY_exact q11EdgeS005G012082P04LogH0_exact q11EdgeS005G012082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G012082P04LogDown = N3.frac (1382852769859) (1099511627776) := by simp only [q11EdgeS005G012082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G012082P04LogUp = N3.frac (345713192465) (274877906944) := by simp only [q11EdgeS005G012082P04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G012082P04LogY = N3.frac (283341142083) (2482364397635) := by simp only [q11EdgeS005G012082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G012082P04LogH0 = N3.frac (687136217069865025130248000092375816605489038934031935983222501168176454548203998485663623893893345155929056054684791257827068) (684141702957505600756670327870878343347198557604782671901486153868405230318376465802110380914523023265250389603405693095703125) := by simp only [q11EdgeS005G012082P04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G012082P04LogP6 = N3.frac (267741493339008994374684153486172687296911867651020024759054880306891153262073949283129134248460763370128707561701152479354295250663378161) (54750287873775699060586230647768918562315822306792215739985026744715470326982070609158816466721647211063725656704030030339947562759996885039306640625) := by simp only [q11EdgeS005G012082P04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1382852769859 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G012082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2482364397635 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2482364397635 ≤ (283341142083 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G012082P04LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2482364397635 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (684141702957505600756670327870878343347198557604782671901486153868405230318376465802110380914523023265250389603405693095703125 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1698289006359091488624470738653470870841435257113337185729818516408836674617360034802015912830660345071182374215307239886044766297412109375 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (283341142083 : Int) * (687136217069865025130248000092375816605489038934031935983222501168176454548203998485663623893893345155929056054684791257827068 : Int) * (1698289006359091488624470738653470870841435257113337185729818516408836674617360034802015912830660345071182374215307239886044766297412109375 : Int) = (194693960511167756023061964175200453377849020538306661637481807007694918286157860707395133696264308025874254461458514857563175560031302644 : Int) * 2482364397635 * 684141702957505600756670327870878343347198557604782671901486153868405230318376465802110380914523023265250389603405693095703125 := by decide +kernel
  have hBridge21 : (q11EdgeS005G012082P04LogY * q11EdgeS005G012082P04LogH0) = N3.frac (194693960511167756023061964175200453377849020538306661637481807007694918286157860707395133696264308025874254461458514857563175560031302644) (1698289006359091488624470738653470870841435257113337185729818516408836674617360034802015912830660345071182374215307239886044766297412109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1698289006359091488624470738653470870841435257113337185729818516408836674617360034802015912830660345071182374215307239886044766297412109375 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1698289006359091488624470738653470870841435257113337185729818516408836674617360034802015912830660345071182374215307239886044766297412109375 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (194693960511167756023061964175200453377849020538306661637481807007694918286157860707395133696264308025874254461458514857563175560031302644 : Int) * (1698289006359091488624470738653470870841435257113337185729818516408836674617360034802015912830660345071182374215307239886044766297412109375 : Int) = (389387921022335512046123928350400906755698041076613323274963614015389836572315721414790267392528616051748508922917029715126351120062605288 : Int) * 1 * 1698289006359091488624470738653470870841435257113337185729818516408836674617360034802015912830660345071182374215307239886044766297412109375 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G012082P04LogY * q11EdgeS005G012082P04LogH0)) = N3.frac (389387921022335512046123928350400906755698041076613323274963614015389836572315721414790267392528616051748508922917029715126351120062605288) (1698289006359091488624470738653470870841435257113337185729818516408836674617360034802015912830660345071182374215307239886044766297412109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2482364397635 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (54750287873775699060586230647768918562315822306792215739985026744715470326982070609158816466721647211063725656704030030339947562759996885039306640625 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (135910165378128058111633173811924067383618486451229954794494896699064983417704564195149562952463000802307183047402994305741774705908206025605074772253133544921875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (283341142083 : Int) * (267741493339008994374684153486172687296911867651020024759054880306891153262073949283129134248460763370128707561701152479354295250663378161 : Int) * (135910165378128058111633173811924067383618486451229954794494896699064983417704564195149562952463000802307183047402994305741774705908206025605074772253133544921875 : Int) = (75862180505682745561532330471174235167268234699236556295133546681829404900445023799084028021929902578106280047237122733837573094714544331520660249363 : Int) * 2482364397635 * 54750287873775699060586230647768918562315822306792215739985026744715470326982070609158816466721647211063725656704030030339947562759996885039306640625 := by decide +kernel
  have hBridge31 : (q11EdgeS005G012082P04LogY * q11EdgeS005G012082P04LogP6) = N3.frac (75862180505682745561532330471174235167268234699236556295133546681829404900445023799084028021929902578106280047237122733837573094714544331520660249363) (135910165378128058111633173811924067383618486451229954794494896699064983417704564195149562952463000802307183047402994305741774705908206025605074772253133544921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2482364397635 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2482364397635 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (6162133002645776393593225 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (283341142083 : Int) * (283341142083 : Int) * (6162133002645776393593225 : Int) = (80282202796898793578889 : Int) * 2482364397635 * 2482364397635 := by decide +kernel
  have hBridge36 : (q11EdgeS005G012082P04LogY * q11EdgeS005G012082P04LogY) = N3.frac (80282202796898793578889) (6162133002645776393593225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G012082P04LogY ^ 2) = (q11EdgeS005G012082P04LogY * q11EdgeS005G012082P04LogY) := pow_two q11EdgeS005G012082P04LogY
  have hBridge38 : (q11EdgeS005G012082P04LogY ^ 2) = N3.frac (80282202796898793578889) (6162133002645776393593225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (6162133002645776393593225 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (6162133002645776393593225 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 6162133002645776393593225 - (80282202796898793578889 : Int) * 1) * (6162133002645776393593225 : Int) = (6081850799848877600014336 : Int) * 1 * 6162133002645776393593225 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G012082P04LogY ^ 2)) = N3.frac (6081850799848877600014336) (6162133002645776393593225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (135910165378128058111633173811924067383618486451229954794494896699064983417704564195149562952463000802307183047402994305741774705908206025605074772253133544921875 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (6162133002645776393593225 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (134139485087007742166930828117803428018565127503904466189681085145521264061317022341866374980595223221729975256644426034085173953630191017308228000153600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (6081850799848877600014336 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (75862180505682745561532330471174235167268234699236556295133546681829404900445023799084028021929902578106280047237122733837573094714544331520660249363 : Int) * 6162133002645776393593225 * (134139485087007742166930828117803428018565127503904466189681085145521264061317022341866374980595223221729975256644426034085173953630191017308228000153600000000000 : Int) = (75862180505682745561532330471174235167268234699236556295133546681829404900445023799084028021929902578106280047237122733837573094714544331520660249363 : Int) * 135910165378128058111633173811924067383618486451229954794494896699064983417704564195149562952463000802307183047402994305741774705908206025605074772253133544921875 * (6081850799848877600014336 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G012082P04LogY * q11EdgeS005G012082P04LogP6) / ((1 : Rat) - (q11EdgeS005G012082P04LogY ^ 2))) = N3.frac (75862180505682745561532330471174235167268234699236556295133546681829404900445023799084028021929902578106280047237122733837573094714544331520660249363) (134139485087007742166930828117803428018565127503904466189681085145521264061317022341866374980595223221729975256644426034085173953630191017308228000153600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (134139485087007742166930828117803428018565127503904466189681085145521264061317022341866374980595223221729975256644426034085173953630191017308228000153600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (67069742543503871083465414058901714009282563751952233094840542572760632030658511170933187490297611610864987628322213017042586976815095508654114000076800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (75862180505682745561532330471174235167268234699236556295133546681829404900445023799084028021929902578106280047237122733837573094714544331520660249363 : Int) * (67069742543503871083465414058901714009282563751952233094840542572760632030658511170933187490297611610864987628322213017042586976815095508654114000076800000000000 : Int) = (75862180505682745561532330471174235167268234699236556295133546681829404900445023799084028021929902578106280047237122733837573094714544331520660249363 : Int) * 1 * 134139485087007742166930828117803428018565127503904466189681085145521264061317022341866374980595223221729975256644426034085173953630191017308228000153600000000000 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G012082P04LogY * q11EdgeS005G012082P04LogP6) / ((1 : Rat) - (q11EdgeS005G012082P04LogY ^ 2)))) = N3.frac (75862180505682745561532330471174235167268234699236556295133546681829404900445023799084028021929902578106280047237122733837573094714544331520660249363) (67069742543503871083465414058901714009282563751952233094840542572760632030658511170933187490297611610864987628322213017042586976815095508654114000076800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G012082P04LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G012082P04LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G012082P04LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G012082P04LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((345713192465 : Int) * 1099511627776 - (1382852769859 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G012082P04LogUp - q11EdgeS005G012082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1382852769859 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1382852769859 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1382852769859 : Int) = (1 : Int) * 1099511627776 * (1382852769859 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G012082P04LogUp - q11EdgeS005G012082P04LogDown) / q11EdgeS005G012082P04LogDown) = N3.frac (1) (1382852769859) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1698289006359091488624470738653470870841435257113337185729818516408836674617360034802015912830660345071182374215307239886044766297412109375 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (67069742543503871083465414058901714009282563751952233094840542572760632030658511170933187490297611610864987628322213017042586976815095508654114000076800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (469488197804527097584257898412311998064977946263665631663883798009324424214609578196532312432083281276054913398255491119298108837705668560578798000537600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((389387921022335512046123928350400906755698041076613323274963614015389836572315721414790267392528616051748508922917029715126351120062605288 : Int) * 67069742543503871083465414058901714009282563751952233094840542572760632030658511170933187490297611610864987628322213017042586976815095508654114000076800000000000 - (75862180505682745561532330471174235167268234699236556295133546681829404900445023799084028021929902578106280047237122733837573094714544331520660249363 : Int) * 1698289006359091488624470738653470870841435257113337185729818516408836674617360034802015912830660345071182374215307239886044766297412109375) * (469488197804527097584257898412311998064977946263665631663883798009324424214609578196532312432083281276054913398255491119298108837705668560578798000537600000000000 : Int) = (107645419950431819948087717125940431787784514095918560866512133819660240500908928596207240419435061578138366915524647261552531084187290628082295130964899301409403 : Int) * 1698289006359091488624470738653470870841435257113337185729818516408836674617360034802015912830660345071182374215307239886044766297412109375 * 67069742543503871083465414058901714009282563751952233094840542572760632030658511170933187490297611610864987628322213017042586976815095508654114000076800000000000 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G012082P04LogY * q11EdgeS005G012082P04LogH0)) - ((2 : Rat) * ((q11EdgeS005G012082P04LogY * q11EdgeS005G012082P04LogP6) / ((1 : Rat) - (q11EdgeS005G012082P04LogY ^ 2))))) = N3.frac (107645419950431819948087717125940431787784514095918560866512133819660240500908928596207240419435061578138366915524647261552531084187290628082295130964899301409403) (469488197804527097584257898412311998064977946263665631663883798009324424214609578196532312432083281276054913398255491119298108837705668560578798000537600000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G012082P04LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (469488197804527097584257898412311998064977946263665631663883798009324424214609578196532312432083281276054913398255491119298108837705668560578798000537600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (469488197804527097584257898412311998064977946263665631663883798009324424214609578196532312432083281276054913398255491119298108837705668560578798000537600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((107645419950431819948087717125940431787784514095918560866512133819660240500908928596207240419435061578138366915524647261552531084187290628082295130964899301409403 : Int) * 1 + (0 : Int) * 469488197804527097584257898412311998064977946263665631663883798009324424214609578196532312432083281276054913398255491119298108837705668560578798000537600000000000) * (469488197804527097584257898412311998064977946263665631663883798009324424214609578196532312432083281276054913398255491119298108837705668560578798000537600000000000 : Int) = (107645419950431819948087717125940431787784514095918560866512133819660240500908928596207240419435061578138366915524647261552531084187290628082295130964899301409403 : Int) * 469488197804527097584257898412311998064977946263665631663883798009324424214609578196532312432083281276054913398255491119298108837705668560578798000537600000000000 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G012082P04LogY * q11EdgeS005G012082P04LogH0)) - ((2 : Rat) * ((q11EdgeS005G012082P04LogY * q11EdgeS005G012082P04LogP6) / ((1 : Rat) - (q11EdgeS005G012082P04LogY ^ 2))))) + ((q11EdgeS005G012082P04LogK : Rat) * L2.lo)) = N3.frac (107645419950431819948087717125940431787784514095918560866512133819660240500908928596207240419435061578138366915524647261552531084187290628082295130964899301409403) (469488197804527097584257898412311998064977946263665631663883798009324424214609578196532312432083281276054913398255491119298108837705668560578798000537600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1698289006359091488624470738653470870841435257113337185729818516408836674617360034802015912830660345071182374215307239886044766297412109375 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (67069742543503871083465414058901714009282563751952233094840542572760632030658511170933187490297611610864987628322213017042586976815095508654114000076800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (93897639560905419516851579682462399612995589252733126332776759601864884842921915639306462486416656255210982679651098223859621767541133712115759600107520000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((389387921022335512046123928350400906755698041076613323274963614015389836572315721414790267392528616051748508922917029715126351120062605288 : Int) * 67069742543503871083465414058901714009282563751952233094840542572760632030658511170933187490297611610864987628322213017042586976815095508654114000076800000000000 + (75862180505682745561532330471174235167268234699236556295133546681829404900445023799084028021929902578106280047237122733837573094714544331520660249363 : Int) * 1698289006359091488624470738653470870841435257113337185729818516408836674617360034802015912830660345071182374215307239886044766297412109375) * (93897639560905419516851579682462399612995589252733126332776759601864884842921915639306462486416656255210982679651098223859621767541133712115759600107520000000000 : Int) = (21529083990298778095033455112760376882876190677652063230460289121558422030890908052962694150524447594089077110323627036442770160492203330281659750321237708980097 : Int) * 1698289006359091488624470738653470870841435257113337185729818516408836674617360034802015912830660345071182374215307239886044766297412109375 * 67069742543503871083465414058901714009282563751952233094840542572760632030658511170933187490297611610864987628322213017042586976815095508654114000076800000000000 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G012082P04LogY * q11EdgeS005G012082P04LogH0)) + ((2 : Rat) * ((q11EdgeS005G012082P04LogY * q11EdgeS005G012082P04LogP6) / ((1 : Rat) - (q11EdgeS005G012082P04LogY ^ 2))))) = N3.frac (21529083990298778095033455112760376882876190677652063230460289121558422030890908052962694150524447594089077110323627036442770160492203330281659750321237708980097) (93897639560905419516851579682462399612995589252733126332776759601864884842921915639306462486416656255210982679651098223859621767541133712115759600107520000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (93897639560905419516851579682462399612995589252733126332776759601864884842921915639306462486416656255210982679651098223859621767541133712115759600107520000000000 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1382852769859 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (93897639560905419516851579682462399612995589252733126332776759601864884842921915639306462486416656255210982679651098223859621767541133712115759600107520000000000 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((21529083990298778095033455112760376882876190677652063230460289121558422030890908052962694150524447594089077110323627036442770160492203330281659750321237708980097 : Int) * 1382852769859 + (1 : Int) * 93897639560905419516851579682462399612995589252733126332776759601864884842921915639306462486416656255210982679651098223859621767541133712115759600107520000000000) * (93897639560905419516851579682462399612995589252733126332776759601864884842921915639306462486416656255210982679651098223859621767541133712115759600107520000000000 : Int) = (21529083990366679495390399487227067748659585544546283838981627392540289070727916975799750892117648049587356887772724839746858627183951068235771499154517708980097 : Int) * 93897639560905419516851579682462399612995589252733126332776759601864884842921915639306462486416656255210982679651098223859621767541133712115759600107520000000000 * 1382852769859 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G012082P04LogY * q11EdgeS005G012082P04LogH0)) + ((2 : Rat) * ((q11EdgeS005G012082P04LogY * q11EdgeS005G012082P04LogP6) / ((1 : Rat) - (q11EdgeS005G012082P04LogY ^ 2))))) + ((q11EdgeS005G012082P04LogUp - q11EdgeS005G012082P04LogDown) / q11EdgeS005G012082P04LogDown)) = N3.frac (21529083990366679495390399487227067748659585544546283838981627392540289070727916975799750892117648049587356887772724839746858627183951068235771499154517708980097) (93897639560905419516851579682462399612995589252733126332776759601864884842921915639306462486416656255210982679651098223859621767541133712115759600107520000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G012082P04LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (93897639560905419516851579682462399612995589252733126332776759601864884842921915639306462486416656255210982679651098223859621767541133712115759600107520000000000 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (93897639560905419516851579682462399612995589252733126332776759601864884842921915639306462486416656255210982679651098223859621767541133712115759600107520000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((21529083990366679495390399487227067748659585544546283838981627392540289070727916975799750892117648049587356887772724839746858627183951068235771499154517708980097 : Int) * 1 + (0 : Int) * 93897639560905419516851579682462399612995589252733126332776759601864884842921915639306462486416656255210982679651098223859621767541133712115759600107520000000000) * (93897639560905419516851579682462399612995589252733126332776759601864884842921915639306462486416656255210982679651098223859621767541133712115759600107520000000000 : Int) = (21529083990366679495390399487227067748659585544546283838981627392540289070727916975799750892117648049587356887772724839746858627183951068235771499154517708980097 : Int) * 93897639560905419516851579682462399612995589252733126332776759601864884842921915639306462486416656255210982679651098223859621767541133712115759600107520000000000 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G012082P04LogY * q11EdgeS005G012082P04LogH0)) + ((2 : Rat) * ((q11EdgeS005G012082P04LogY * q11EdgeS005G012082P04LogP6) / ((1 : Rat) - (q11EdgeS005G012082P04LogY ^ 2))))) + ((q11EdgeS005G012082P04LogUp - q11EdgeS005G012082P04LogDown) / q11EdgeS005G012082P04LogDown)) + ((q11EdgeS005G012082P04LogK : Rat) * L2.hi)) = N3.frac (21529083990366679495390399487227067748659585544546283838981627392540289070727916975799750892117648049587356887772724839746858627183951068235771499154517708980097) (93897639560905419516851579682462399612995589252733126332776759601864884842921915639306462486416656255210982679651098223859621767541133712115759600107520000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (469488197804527097584257898412311998064977946263665631663883798009324424214609578196532312432083281276054913398255491119298108837705668560578798000537600000000000 : Nat) := by decide +kernel
  have hInt113 : (252098756615 : Int) * 469488197804527097584257898412311998064977946263665631663883798009324424214609578196532312432083281276054913398255491119298108837705668560578798000537600000000000 ≤ (107645419950431819948087717125940431787784514095918560866512133819660240500908928596207240419435061578138366915524647261552531084187290628082295130964899301409403 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (107645419950431819948087717125940431787784514095918560866512133819660240500908928596207240419435061578138366915524647261552531084187290628082295130964899301409403 : Int) * 1099511627776 < ((252098756615 : Int)+1) * 469488197804527097584257898412311998064977946263665631663883798009324424214609578196532312432083281276054913398255491119298108837705668560578798000537600000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G012082P04LogY * q11EdgeS005G012082P04LogH0)) - ((2 : Rat) * ((q11EdgeS005G012082P04LogY * q11EdgeS005G012082P04LogP6) / ((1 : Rat) - (q11EdgeS005G012082P04LogY ^ 2))))) + ((q11EdgeS005G012082P04LogK : Rat) * L2.lo))) = N3.frac (252098756615) 1099511627776 := root129_rdn_cert (252098756615 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (93897639560905419516851579682462399612995589252733126332776759601864884842921915639306462486416656255210982679651098223859621767541133712115759600107520000000000 : Nat) := by decide +kernel
  have hInt117 : ((252098756620 : Int)-1) * 93897639560905419516851579682462399612995589252733126332776759601864884842921915639306462486416656255210982679651098223859621767541133712115759600107520000000000 < (21529083990366679495390399487227067748659585544546283838981627392540289070727916975799750892117648049587356887772724839746858627183951068235771499154517708980097 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (21529083990366679495390399487227067748659585544546283838981627392540289070727916975799750892117648049587356887772724839746858627183951068235771499154517708980097 : Int) * 1099511627776 ≤ (252098756620 : Int) * 93897639560905419516851579682462399612995589252733126332776759601864884842921915639306462486416656255210982679651098223859621767541133712115759600107520000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G012082P04LogY * q11EdgeS005G012082P04LogH0)) + ((2 : Rat) * ((q11EdgeS005G012082P04LogY * q11EdgeS005G012082P04LogP6) / ((1 : Rat) - (q11EdgeS005G012082P04LogY ^ 2))))) + ((q11EdgeS005G012082P04LogUp - q11EdgeS005G012082P04LogDown) / q11EdgeS005G012082P04LogDown)) + ((q11EdgeS005G012082P04LogK : Rat) * L2.hi))) = N3.frac (252098756620) 1099511627776 := root129_rup_cert (252098756620 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G012082P04LogPositive.lo = N3.frac (252098756615) (1099511627776) := by simp only [q11EdgeS005G012082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G012082P04LogPositive.hi = N3.frac (63024689155) (274877906944) := by simp only [q11EdgeS005G012082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (252098756615 : Int) * 1099511627776 = (252098756615 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G012082P04LogY * q11EdgeS005G012082P04LogH0)) - ((2 : Rat) * ((q11EdgeS005G012082P04LogY * q11EdgeS005G012082P04LogP6) / ((1 : Rat) - (q11EdgeS005G012082P04LogY ^ 2))))) + ((q11EdgeS005G012082P04LogK : Rat) * L2.lo))) = q11EdgeS005G012082P04LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (252098756620 : Int) * 274877906944 = (63024689155 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G012082P04LogY * q11EdgeS005G012082P04LogH0)) + ((2 : Rat) * ((q11EdgeS005G012082P04LogY * q11EdgeS005G012082P04LogP6) / ((1 : Rat) - (q11EdgeS005G012082P04LogY ^ 2))))) + ((q11EdgeS005G012082P04LogUp - q11EdgeS005G012082P04LogDown) / q11EdgeS005G012082P04LogDown)) + ((q11EdgeS005G012082P04LogK : Rat) * L2.hi))) = q11EdgeS005G012082P04LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G012082P04LogValue : QI := ⟨((252098756615 : Rat) / 1099511627776), ((63024689155 : Rat) / 274877906944)⟩
theorem q11EdgeS005G012082P04LogValue_exact : logI q11EdgeS005G012082P04LogArgument = q11EdgeS005G012082P04LogValue := by
  refine q11LogI082_exact q11EdgeS005G012082P04LogArgument q11EdgeS005G012082P04LogK q11EdgeS005G012082P04LogPositive q11EdgeS005G012082P04LogValue q11EdgeS005G012082P04LogK_exact q11EdgeS005G012082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G012082P04LogArgument = N3.frac (805650508793496490858109576698707635107721) (640575860026164198494969842909218025000000) := by simp only [q11EdgeS005G012082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (640575860026164198494969842909218025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 640575860026164198494969842909218025000000 < (805650508793496490858109576698707635107721 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G012082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G012082P04LogPositive.lo = N3.frac (252098756615) (1099511627776) := by simp only [q11EdgeS005G012082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G012082P04LogPositive.hi = N3.frac (63024689155) (274877906944) := by simp only [q11EdgeS005G012082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G012082P04LogValue.lo = N3.frac (252098756615) (1099511627776) := by simp only [q11EdgeS005G012082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G012082P04LogValue.hi = N3.frac (63024689155) (274877906944) := by simp only [q11EdgeS005G012082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (252098756615 : Int) * 1099511627776 = (252098756615 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G012082P04LogPositive.lo = q11EdgeS005G012082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (63024689155 : Int) * 274877906944 = (63024689155 : Int) * 274877906944 := by decide +kernel
  have hBridge20 : q11EdgeS005G012082P04LogPositive.hi = q11EdgeS005G012082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G012082P04AtanMagnitude : Rat := ((78453579600774975811 : Rat) / 894145147412500000000)
def q11EdgeS005G012082P04AtanReduced : Rat := ((78453579600774975811 : Rat) / 894145147412500000000)
def q11EdgeS005G012082P04AtanRatio : Rat := ((78453579600774975811 : Rat) / 894145147412500000000)
def q11EdgeS005G012082P04AtanDown : Rat := ((24118182395 : Rat) / 274877906944)
def q11EdgeS005G012082P04AtanUp : Rat := ((96472729581 : Rat) / 1099511627776)
def q11EdgeS005G012082P04AtanIndex : Nat := 0
theorem q11EdgeS005G012082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G012082P04AtanArgument = q11EdgeS005G012082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS005G012082P04AtanArgument = N3.frac (78453579600774975811) (894145147412500000000) := by simp only [q11EdgeS005G012082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (894145147412500000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 894145147412500000000 ≤ (78453579600774975811 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G012082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G012082P04AtanMagnitude = N3.frac (78453579600774975811) (894145147412500000000) := by simp only [q11EdgeS005G012082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (78453579600774975811 : Int) * 894145147412500000000 = (78453579600774975811 : Int) * 894145147412500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G012082P04AtanArgument = q11EdgeS005G012082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G012082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS005G012082P04AtanMagnitude = q11EdgeS005G012082P04AtanReduced := by
  have hBridge1 : q11EdgeS005G012082P04AtanMagnitude = N3.frac (78453579600774975811) (894145147412500000000) := by simp only [q11EdgeS005G012082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (894145147412500000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (78453579600774975811 : Int) * 1 ≤ (1 : Int) * 894145147412500000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G012082P04AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G012082P04AtanReduced = N3.frac (78453579600774975811) (894145147412500000000) := by simp only [q11EdgeS005G012082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (78453579600774975811 : Int) * 894145147412500000000 = (78453579600774975811 : Int) * 894145147412500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G012082P04AtanMagnitude = q11EdgeS005G012082P04AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G012082P04AtanIndex_exact : atIdx q11EdgeS005G012082P04AtanReduced = q11EdgeS005G012082P04AtanIndex := by
  have hBridge1 : q11EdgeS005G012082P04AtanReduced = N3.frac (78453579600774975811) (894145147412500000000) := by simp only [q11EdgeS005G012082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (894145147412500000000 : Int) := by decide +kernel
  have hInt11 : 0 < (8 : Int) := by decide +kernel
  have hInt12 : (78453579600774975811 : Int) * 8 < (1 : Int) * 894145147412500000000 := by decide +kernel
  have hBridge13 : q11EdgeS005G012082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS005G012082P04AtanIndex]
theorem q11EdgeS005G012082P04AtanRatio_exact : (q11EdgeS005G012082P04AtanReduced - (q11EdgeS005G012082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS005G012082P04AtanReduced * ((q11EdgeS005G012082P04AtanIndex : Rat) / 4)) = q11EdgeS005G012082P04AtanRatio := by
  have hBridge1 : q11EdgeS005G012082P04AtanReduced = N3.frac (78453579600774975811) (894145147412500000000) := by simp only [q11EdgeS005G012082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS005G012082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS005G012082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS005G012082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G012082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((78453579600774975811 : Int) * 1 - (0 : Int) * 894145147412500000000) * (894145147412500000000 : Int) = (78453579600774975811 : Int) * 894145147412500000000 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeS005G012082P04AtanReduced - ((q11EdgeS005G012082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (78453579600774975811) (894145147412500000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (78453579600774975811 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 894145147412500000000 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeS005G012082P04AtanReduced * ((q11EdgeS005G012082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G012082P04AtanReduced * ((q11EdgeS005G012082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (78453579600774975811 : Int) * 1 * (894145147412500000000 : Int) = (78453579600774975811 : Int) * 894145147412500000000 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G012082P04AtanReduced - ((q11EdgeS005G012082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G012082P04AtanReduced * ((q11EdgeS005G012082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (78453579600774975811) (894145147412500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G012082P04AtanRatio = N3.frac (78453579600774975811) (894145147412500000000) := by simp only [q11EdgeS005G012082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (78453579600774975811 : Int) * 894145147412500000000 = (78453579600774975811 : Int) * 894145147412500000000 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G012082P04AtanReduced - ((q11EdgeS005G012082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G012082P04AtanReduced * ((q11EdgeS005G012082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G012082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G012082P04AtanDown_exact : rdn q11EdgeS005G012082P04AtanRatio = q11EdgeS005G012082P04AtanDown := by
  have hBridge1 : q11EdgeS005G012082P04AtanRatio = N3.frac (78453579600774975811) (894145147412500000000) := by simp only [q11EdgeS005G012082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (894145147412500000000 : Nat) := by decide +kernel
  have hInt3 : (96472729580 : Int) * 894145147412500000000 ≤ (78453579600774975811 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (78453579600774975811 : Int) * 1099511627776 < ((96472729580 : Int)+1) * 894145147412500000000 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G012082P04AtanRatio) = N3.frac (96472729580) 1099511627776 := root129_rdn_cert (96472729580 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G012082P04AtanDown = N3.frac (24118182395) (274877906944) := by simp only [q11EdgeS005G012082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (96472729580 : Int) * 274877906944 = (24118182395 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G012082P04AtanRatio) = q11EdgeS005G012082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G012082P04AtanUp_exact : rup q11EdgeS005G012082P04AtanRatio = q11EdgeS005G012082P04AtanUp := by
  have hBridge1 : q11EdgeS005G012082P04AtanRatio = N3.frac (78453579600774975811) (894145147412500000000) := by simp only [q11EdgeS005G012082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (894145147412500000000 : Nat) := by decide +kernel
  have hInt3 : ((96472729581 : Int)-1) * 894145147412500000000 < (78453579600774975811 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (78453579600774975811 : Int) * 1099511627776 ≤ (96472729581 : Int) * 894145147412500000000 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G012082P04AtanRatio) = N3.frac (96472729581) 1099511627776 := root129_rup_cert (96472729581 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G012082P04AtanUp = N3.frac (96472729581) (1099511627776) := by simp only [q11EdgeS005G012082P04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (96472729581 : Int) * 1099511627776 = (96472729581 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G012082P04AtanRatio) = q11EdgeS005G012082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G012082P04AtanH0 : Rat := ((1702240059670456313749921658255033693881867964852586628108730747923295056941233334863481184402077306569441156223787193 : Rat) / (693 * 2 ^ 380))
def q11EdgeS005G012082P04AtanH1 : Rat := ((7494298125978414657863432317703495739099151519780990397017516703237069511552375612985226318431 : Rat) / (693 * 2 ^ 304))
def q11EdgeS005G012082P04AtanH2 : Rat := ((297297851605055554681836817881953124691142817897067923804063405451377133 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS005G012082P04AtanH3 : Rat := ((561827175488671896999042430437656627617198473679 : Rat) / (693 * 2 ^ 152))
def q11EdgeS005G012082P04AtanH4 : Rat := ((825901320486711166186271 : Rat) / (99 * 2 ^ 76))
def q11EdgeS005G012082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G012082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G012082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G012082P04AtanP1 : Rat := ((581686722038487936025 : Rat) / (1 * 2 ^ 76))
def q11EdgeS005G012082P04AtanP2 : Rat := ((338359442595881126687337241319464492800625 : Rat) / (1 * 2 ^ 152))
def q11EdgeS005G012082P04AtanP3 : Rat := ((196819195034368019864508851544089411534091691787419528080015625 : Rat) / (1 * 2 ^ 228))
def q11EdgeS005G012082P04AtanP4 : Rat := ((114487112393795375403591792019517154116449923181262404267649463311610582456000390625 : Rat) / (1 * 2 ^ 304))
def q11EdgeS005G012082P04AtanP5 : Rat := ((66595633123998777714774117541412992847228843871484329803804418852981003770404429190655311661750009765625 : Rat) / (1 * 2 ^ 380))
def q11EdgeS005G012082P04AtanP6 : Rat := ((38737795533976597008134443251971644990773726532261435419402297738984345285902029783849010731478320127098265346652500244140625 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS005G012082P04AtanH6_exact : hsum (-q11EdgeS005G012082P04AtanDown ^ 2) 6 0 = q11EdgeS005G012082P04AtanH6 := by
  have hBridge1 : q11EdgeS005G012082P04AtanDown = N3.frac (24118182395) (274877906944) := by simp only [q11EdgeS005G012082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24118182395 : Int) * (24118182395 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (581686722038487936025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G012082P04AtanDown * q11EdgeS005G012082P04AtanDown) = N3.frac (581686722038487936025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P04AtanDown ^ 2) = (q11EdgeS005G012082P04AtanDown * q11EdgeS005G012082P04AtanDown) := pow_two q11EdgeS005G012082P04AtanDown
  have hBridge8 : (q11EdgeS005G012082P04AtanDown ^ 2) = N3.frac (581686722038487936025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082P04AtanDown ^ 2)) = N3.frac (-581686722038487936025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (581686722038487936025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082P04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G012082P04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G012082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G012082P04AtanH5_exact : hsum (-q11EdgeS005G012082P04AtanDown ^ 2) 5 1 = q11EdgeS005G012082P04AtanH5 := by
  have hBridge1 : q11EdgeS005G012082P04AtanDown = N3.frac (24118182395) (274877906944) := by simp only [q11EdgeS005G012082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24118182395 : Int) * (24118182395 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (581686722038487936025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G012082P04AtanDown * q11EdgeS005G012082P04AtanDown) = N3.frac (581686722038487936025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P04AtanDown ^ 2) = (q11EdgeS005G012082P04AtanDown * q11EdgeS005G012082P04AtanDown) := pow_two q11EdgeS005G012082P04AtanDown
  have hBridge8 : (q11EdgeS005G012082P04AtanDown ^ 2) = N3.frac (581686722038487936025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082P04AtanDown ^ 2)) = N3.frac (-581686722038487936025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (581686722038487936025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082P04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G012082P04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G012082P04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G012082P04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-581686722038487936025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G012082P04AtanDown ^ 2)) * q11EdgeS005G012082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G012082P04AtanDown ^ 2)) * q11EdgeS005G012082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G012082P04AtanDown ^ 2)) * q11EdgeS005G012082P04AtanH6)) = q11EdgeS005G012082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G012082P04AtanDown ^ 2) 5 0 q11EdgeS005G012082P04AtanH6 q11EdgeS005G012082P04AtanH5 q11EdgeS005G012082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_694ecc5774d9ca9e : q11EdgeS005G012082P04AtanH4 = N3.frac (825901320486711166186271) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G012082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P04AtanH4_exact : hsum (-q11EdgeS005G012082P04AtanDown ^ 2) 4 2 = q11EdgeS005G012082P04AtanH4 := by
  have hBridge1 : q11EdgeS005G012082P04AtanDown = N3.frac (24118182395) (274877906944) := by simp only [q11EdgeS005G012082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24118182395 : Int) * (24118182395 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (581686722038487936025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G012082P04AtanDown * q11EdgeS005G012082P04AtanDown) = N3.frac (581686722038487936025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P04AtanDown ^ 2) = (q11EdgeS005G012082P04AtanDown * q11EdgeS005G012082P04AtanDown) := pow_two q11EdgeS005G012082P04AtanDown
  have hBridge8 : (q11EdgeS005G012082P04AtanDown ^ 2) = N3.frac (581686722038487936025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082P04AtanDown ^ 2)) = N3.frac (-581686722038487936025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (581686722038487936025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082P04AtanH4 = N3.frac (825901320486711166186271) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_694ecc5774d9ca9e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G012082P04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G012082P04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-581686722038487936025 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-581686722038487936025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G012082P04AtanDown ^ 2)) * q11EdgeS005G012082P04AtanH5) = N3.frac (-581686722038487936025) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-581686722038487936025 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (825901320486711166186271 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G012082P04AtanDown ^ 2)) * q11EdgeS005G012082P04AtanH5)) = N3.frac (825901320486711166186271) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (825901320486711166186271 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (825901320486711166186271 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G012082P04AtanDown ^ 2)) * q11EdgeS005G012082P04AtanH5)) = q11EdgeS005G012082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G012082P04AtanDown ^ 2) 4 1 q11EdgeS005G012082P04AtanH5 q11EdgeS005G012082P04AtanH4 q11EdgeS005G012082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_394b1d521d14c6ce : q11EdgeS005G012082P04AtanH3 = N3.frac (561827175488671896999042430437656627617198473679) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G012082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P04AtanH3_exact : hsum (-q11EdgeS005G012082P04AtanDown ^ 2) 3 3 = q11EdgeS005G012082P04AtanH3 := by
  have hBridge1 : q11EdgeS005G012082P04AtanDown = N3.frac (24118182395) (274877906944) := by simp only [q11EdgeS005G012082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24118182395 : Int) * (24118182395 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (581686722038487936025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G012082P04AtanDown * q11EdgeS005G012082P04AtanDown) = N3.frac (581686722038487936025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P04AtanDown ^ 2) = (q11EdgeS005G012082P04AtanDown * q11EdgeS005G012082P04AtanDown) := pow_two q11EdgeS005G012082P04AtanDown
  have hBridge8 : (q11EdgeS005G012082P04AtanDown ^ 2) = N3.frac (581686722038487936025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082P04AtanDown ^ 2)) = N3.frac (-581686722038487936025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (581686722038487936025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082P04AtanH3 = N3.frac (561827175488671896999042430437656627617198473679) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_394b1d521d14c6ce
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G012082P04AtanH4 = N3.frac (825901320486711166186271) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_694ecc5774d9ca9e
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-581686722038487936025 : Int) * (825901320486711166186271 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-480415831841173700005544780620492341481312775 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G012082P04AtanDown ^ 2)) * q11EdgeS005G012082P04AtanH4) = N3.frac (-480415831841173700005544780620492341481312775) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-480415831841173700005544780620492341481312775 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (561827175488671896999042430437656627617198473679 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G012082P04AtanDown ^ 2)) * q11EdgeS005G012082P04AtanH4)) = N3.frac (561827175488671896999042430437656627617198473679) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (561827175488671896999042430437656627617198473679 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (561827175488671896999042430437656627617198473679 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G012082P04AtanDown ^ 2)) * q11EdgeS005G012082P04AtanH4)) = q11EdgeS005G012082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G012082P04AtanDown ^ 2) 3 2 q11EdgeS005G012082P04AtanH4 q11EdgeS005G012082P04AtanH3 q11EdgeS005G012082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_edb302df8b0c9dc1 : q11EdgeS005G012082P04AtanH2 = N3.frac (297297851605055554681836817881953124691142817897067923804063405451377133) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G012082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P04AtanH2_exact : hsum (-q11EdgeS005G012082P04AtanDown ^ 2) 2 4 = q11EdgeS005G012082P04AtanH2 := by
  have hBridge1 : q11EdgeS005G012082P04AtanDown = N3.frac (24118182395) (274877906944) := by simp only [q11EdgeS005G012082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24118182395 : Int) * (24118182395 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (581686722038487936025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G012082P04AtanDown * q11EdgeS005G012082P04AtanDown) = N3.frac (581686722038487936025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P04AtanDown ^ 2) = (q11EdgeS005G012082P04AtanDown * q11EdgeS005G012082P04AtanDown) := pow_two q11EdgeS005G012082P04AtanDown
  have hBridge8 : (q11EdgeS005G012082P04AtanDown ^ 2) = N3.frac (581686722038487936025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082P04AtanDown ^ 2)) = N3.frac (-581686722038487936025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (581686722038487936025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082P04AtanH2 = N3.frac (297297851605055554681836817881953124691142817897067923804063405451377133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_edb302df8b0c9dc1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G012082P04AtanH3 = N3.frac (561827175488671896999042430437656627617198473679) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_394b1d521d14c6ce
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-581686722038487936025 : Int) * (561827175488671896999042430437656627617198473679 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-326807408062147872286209080584108043629167892012388773282684998385975 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G012082P04AtanDown ^ 2)) * q11EdgeS005G012082P04AtanH3) = N3.frac (-326807408062147872286209080584108043629167892012388773282684998385975) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-326807408062147872286209080584108043629167892012388773282684998385975 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (297297851605055554681836817881953124691142817897067923804063405451377133 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G012082P04AtanDown ^ 2)) * q11EdgeS005G012082P04AtanH3)) = N3.frac (297297851605055554681836817881953124691142817897067923804063405451377133) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (297297851605055554681836817881953124691142817897067923804063405451377133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (297297851605055554681836817881953124691142817897067923804063405451377133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G012082P04AtanDown ^ 2)) * q11EdgeS005G012082P04AtanH3)) = q11EdgeS005G012082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G012082P04AtanDown ^ 2) 2 3 q11EdgeS005G012082P04AtanH3 q11EdgeS005G012082P04AtanH2 q11EdgeS005G012082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0fd46b574ce94427 : q11EdgeS005G012082P04AtanH1 = N3.frac (7494298125978414657863432317703495739099151519780990397017516703237069511552375612985226318431) (((693 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G012082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P04AtanH1_exact : hsum (-q11EdgeS005G012082P04AtanDown ^ 2) 1 5 = q11EdgeS005G012082P04AtanH1 := by
  have hBridge1 : q11EdgeS005G012082P04AtanDown = N3.frac (24118182395) (274877906944) := by simp only [q11EdgeS005G012082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24118182395 : Int) * (24118182395 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (581686722038487936025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G012082P04AtanDown * q11EdgeS005G012082P04AtanDown) = N3.frac (581686722038487936025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P04AtanDown ^ 2) = (q11EdgeS005G012082P04AtanDown * q11EdgeS005G012082P04AtanDown) := pow_two q11EdgeS005G012082P04AtanDown
  have hBridge8 : (q11EdgeS005G012082P04AtanDown ^ 2) = N3.frac (581686722038487936025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082P04AtanDown ^ 2)) = N3.frac (-581686722038487936025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (581686722038487936025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082P04AtanH1 = N3.frac (7494298125978414657863432317703495739099151519780990397017516703237069511552375612985226318431) (((693 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_0fd46b574ce94427
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G012082P04AtanH2 = N3.frac (297297851605055554681836817881953124691142817897067923804063405451377133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_edb302df8b0c9dc1
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-581686722038487936025 : Int) * (297297851605055554681836817881953124691142817897067923804063405451377133 : Int) * (((693 * 2 ^ 304 : Nat) : Int) : Int) = (-34586842553845916984742946657565944147075663208309985333658397576723772372916853068610383265 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G012082P04AtanDown ^ 2)) * q11EdgeS005G012082P04AtanH2) = N3.frac (-34586842553845916984742946657565944147075663208309985333658397576723772372916853068610383265) (((693 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 304 : Nat) : Int) + (-34586842553845916984742946657565944147075663208309985333658397576723772372916853068610383265 : Int) * 3) * (((693 * 2 ^ 304 : Nat) : Int) : Int) = (7494298125978414657863432317703495739099151519780990397017516703237069511552375612985226318431 : Int) * 3 * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G012082P04AtanDown ^ 2)) * q11EdgeS005G012082P04AtanH2)) = N3.frac (7494298125978414657863432317703495739099151519780990397017516703237069511552375612985226318431) (((693 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (7494298125978414657863432317703495739099151519780990397017516703237069511552375612985226318431 : Int) * ((693 * 2 ^ 304 : Nat) : Int) = (7494298125978414657863432317703495739099151519780990397017516703237069511552375612985226318431 : Int) * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G012082P04AtanDown ^ 2)) * q11EdgeS005G012082P04AtanH2)) = q11EdgeS005G012082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G012082P04AtanDown ^ 2) 1 4 q11EdgeS005G012082P04AtanH2 q11EdgeS005G012082P04AtanH1 q11EdgeS005G012082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d2c4c5355bd194bc : q11EdgeS005G012082P04AtanH0 = N3.frac (1702240059670456313749921658255033693881867964852586628108730747923295056941233334863481184402077306569441156223787193) (((693 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G012082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P04AtanH0_exact : hsum (-q11EdgeS005G012082P04AtanDown ^ 2) 0 6 = q11EdgeS005G012082P04AtanH0 := by
  have hBridge1 : q11EdgeS005G012082P04AtanDown = N3.frac (24118182395) (274877906944) := by simp only [q11EdgeS005G012082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24118182395 : Int) * (24118182395 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (581686722038487936025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G012082P04AtanDown * q11EdgeS005G012082P04AtanDown) = N3.frac (581686722038487936025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P04AtanDown ^ 2) = (q11EdgeS005G012082P04AtanDown * q11EdgeS005G012082P04AtanDown) := pow_two q11EdgeS005G012082P04AtanDown
  have hBridge8 : (q11EdgeS005G012082P04AtanDown ^ 2) = N3.frac (581686722038487936025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082P04AtanDown ^ 2)) = N3.frac (-581686722038487936025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (581686722038487936025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082P04AtanH0 = N3.frac (1702240059670456313749921658255033693881867964852586628108730747923295056941233334863481184402077306569441156223787193) (((693 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_d2c4c5355bd194bc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G012082P04AtanH1 = N3.frac (7494298125978414657863432317703495739099151519780990397017516703237069511552375612985226318431) (((693 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_0fd46b574ce94427
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-581686722038487936025 : Int) * (7494298125978414657863432317703495739099151519780990397017516703237069511552375612985226318431 : Int) * (((693 * 2 ^ 380 : Nat) : Int) : Int) = (-4359333710879567131914266082436579050648242299448030696779710148097767286739599743399222762625602122995918606376775 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G012082P04AtanDown ^ 2)) * q11EdgeS005G012082P04AtanH1) = N3.frac (-4359333710879567131914266082436579050648242299448030696779710148097767286739599743399222762625602122995918606376775) (((693 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 380 : Nat) : Int) + (-4359333710879567131914266082436579050648242299448030696779710148097767286739599743399222762625602122995918606376775 : Int) * 1) * (((693 * 2 ^ 380 : Nat) : Int) : Int) = (1702240059670456313749921658255033693881867964852586628108730747923295056941233334863481184402077306569441156223787193 : Int) * 1 * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G012082P04AtanDown ^ 2)) * q11EdgeS005G012082P04AtanH1)) = N3.frac (1702240059670456313749921658255033693881867964852586628108730747923295056941233334863481184402077306569441156223787193) (((693 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1702240059670456313749921658255033693881867964852586628108730747923295056941233334863481184402077306569441156223787193 : Int) * ((693 * 2 ^ 380 : Nat) : Int) = (1702240059670456313749921658255033693881867964852586628108730747923295056941233334863481184402077306569441156223787193 : Int) * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G012082P04AtanDown ^ 2)) * q11EdgeS005G012082P04AtanH1)) = q11EdgeS005G012082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G012082P04AtanDown ^ 2) 0 5 q11EdgeS005G012082P04AtanH1 q11EdgeS005G012082P04AtanH0 q11EdgeS005G012082P04AtanH1_exact hBridge33
theorem q11EdgeS005G012082P04AtanP0_exact : (q11EdgeS005G012082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G012082P04AtanP0 := by
  have hBridge1 : q11EdgeS005G012082P04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G012082P04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G012082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c13ba7b97d14e883 : q11EdgeS005G012082P04AtanP1 = N3.frac (581686722038487936025) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G012082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P04AtanP1_exact : (q11EdgeS005G012082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G012082P04AtanP1 := by
  have hBridge1 : q11EdgeS005G012082P04AtanP1 = N3.frac (581686722038487936025) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_c13ba7b97d14e883
  have hBridge2 : q11EdgeS005G012082P04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G012082P04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082P04AtanDown = N3.frac (24118182395) (274877906944) := by simp only [q11EdgeS005G012082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24118182395 : Int) * (24118182395 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (581686722038487936025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G012082P04AtanDown * q11EdgeS005G012082P04AtanDown) = N3.frac (581686722038487936025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P04AtanDown ^ 2) = (q11EdgeS005G012082P04AtanDown * q11EdgeS005G012082P04AtanDown) := pow_two q11EdgeS005G012082P04AtanDown
  have hBridge10 : (q11EdgeS005G012082P04AtanDown ^ 2) = N3.frac (581686722038487936025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (581686722038487936025 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (581686722038487936025 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G012082P04AtanP0 * (q11EdgeS005G012082P04AtanDown ^ 2)) = N3.frac (581686722038487936025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (581686722038487936025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (581686722038487936025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G012082P04AtanP0 * (q11EdgeS005G012082P04AtanDown ^ 2)) = q11EdgeS005G012082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P04AtanDown ^ 2) 0 q11EdgeS005G012082P04AtanP0 q11EdgeS005G012082P04AtanP1 q11EdgeS005G012082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_bf84fcc10715fde9 : q11EdgeS005G012082P04AtanP2 = N3.frac (338359442595881126687337241319464492800625) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G012082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P04AtanP2_exact : (q11EdgeS005G012082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G012082P04AtanP2 := by
  have hBridge1 : q11EdgeS005G012082P04AtanP2 = N3.frac (338359442595881126687337241319464492800625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_bf84fcc10715fde9
  have hBridge2 : q11EdgeS005G012082P04AtanP1 = N3.frac (581686722038487936025) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_c13ba7b97d14e883
  have hBridge3 : q11EdgeS005G012082P04AtanDown = N3.frac (24118182395) (274877906944) := by simp only [q11EdgeS005G012082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24118182395 : Int) * (24118182395 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (581686722038487936025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G012082P04AtanDown * q11EdgeS005G012082P04AtanDown) = N3.frac (581686722038487936025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P04AtanDown ^ 2) = (q11EdgeS005G012082P04AtanDown * q11EdgeS005G012082P04AtanDown) := pow_two q11EdgeS005G012082P04AtanDown
  have hBridge10 : (q11EdgeS005G012082P04AtanDown ^ 2) = N3.frac (581686722038487936025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (581686722038487936025 : Int) * (581686722038487936025 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (338359442595881126687337241319464492800625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G012082P04AtanP1 * (q11EdgeS005G012082P04AtanDown ^ 2)) = N3.frac (338359442595881126687337241319464492800625) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (338359442595881126687337241319464492800625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (338359442595881126687337241319464492800625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G012082P04AtanP1 * (q11EdgeS005G012082P04AtanDown ^ 2)) = q11EdgeS005G012082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P04AtanDown ^ 2) 1 q11EdgeS005G012082P04AtanP1 q11EdgeS005G012082P04AtanP2 q11EdgeS005G012082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ede2404a5dfb984c : q11EdgeS005G012082P04AtanP3 = N3.frac (196819195034368019864508851544089411534091691787419528080015625) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G012082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P04AtanP3_exact : (q11EdgeS005G012082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G012082P04AtanP3 := by
  have hBridge1 : q11EdgeS005G012082P04AtanP3 = N3.frac (196819195034368019864508851544089411534091691787419528080015625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_ede2404a5dfb984c
  have hBridge2 : q11EdgeS005G012082P04AtanP2 = N3.frac (338359442595881126687337241319464492800625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_bf84fcc10715fde9
  have hBridge3 : q11EdgeS005G012082P04AtanDown = N3.frac (24118182395) (274877906944) := by simp only [q11EdgeS005G012082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24118182395 : Int) * (24118182395 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (581686722038487936025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G012082P04AtanDown * q11EdgeS005G012082P04AtanDown) = N3.frac (581686722038487936025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P04AtanDown ^ 2) = (q11EdgeS005G012082P04AtanDown * q11EdgeS005G012082P04AtanDown) := pow_two q11EdgeS005G012082P04AtanDown
  have hBridge10 : (q11EdgeS005G012082P04AtanDown ^ 2) = N3.frac (581686722038487936025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (338359442595881126687337241319464492800625 : Int) * (581686722038487936025 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (196819195034368019864508851544089411534091691787419528080015625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G012082P04AtanP2 * (q11EdgeS005G012082P04AtanDown ^ 2)) = N3.frac (196819195034368019864508851544089411534091691787419528080015625) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (196819195034368019864508851544089411534091691787419528080015625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (196819195034368019864508851544089411534091691787419528080015625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G012082P04AtanP2 * (q11EdgeS005G012082P04AtanDown ^ 2)) = q11EdgeS005G012082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P04AtanDown ^ 2) 2 q11EdgeS005G012082P04AtanP2 q11EdgeS005G012082P04AtanP3 q11EdgeS005G012082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_97781492e3e22ca1 : q11EdgeS005G012082P04AtanP4 = N3.frac (114487112393795375403591792019517154116449923181262404267649463311610582456000390625) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G012082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P04AtanP4_exact : (q11EdgeS005G012082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G012082P04AtanP4 := by
  have hBridge1 : q11EdgeS005G012082P04AtanP4 = N3.frac (114487112393795375403591792019517154116449923181262404267649463311610582456000390625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_97781492e3e22ca1
  have hBridge2 : q11EdgeS005G012082P04AtanP3 = N3.frac (196819195034368019864508851544089411534091691787419528080015625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_ede2404a5dfb984c
  have hBridge3 : q11EdgeS005G012082P04AtanDown = N3.frac (24118182395) (274877906944) := by simp only [q11EdgeS005G012082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24118182395 : Int) * (24118182395 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (581686722038487936025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G012082P04AtanDown * q11EdgeS005G012082P04AtanDown) = N3.frac (581686722038487936025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P04AtanDown ^ 2) = (q11EdgeS005G012082P04AtanDown * q11EdgeS005G012082P04AtanDown) := pow_two q11EdgeS005G012082P04AtanDown
  have hBridge10 : (q11EdgeS005G012082P04AtanDown ^ 2) = N3.frac (581686722038487936025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (196819195034368019864508851544089411534091691787419528080015625 : Int) * (581686722038487936025 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (114487112393795375403591792019517154116449923181262404267649463311610582456000390625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G012082P04AtanP3 * (q11EdgeS005G012082P04AtanDown ^ 2)) = N3.frac (114487112393795375403591792019517154116449923181262404267649463311610582456000390625) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (114487112393795375403591792019517154116449923181262404267649463311610582456000390625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (114487112393795375403591792019517154116449923181262404267649463311610582456000390625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G012082P04AtanP3 * (q11EdgeS005G012082P04AtanDown ^ 2)) = q11EdgeS005G012082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P04AtanDown ^ 2) 3 q11EdgeS005G012082P04AtanP3 q11EdgeS005G012082P04AtanP4 q11EdgeS005G012082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5e50ece888112deb : q11EdgeS005G012082P04AtanP5 = N3.frac (66595633123998777714774117541412992847228843871484329803804418852981003770404429190655311661750009765625) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G012082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P04AtanP5_exact : (q11EdgeS005G012082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G012082P04AtanP5 := by
  have hBridge1 : q11EdgeS005G012082P04AtanP5 = N3.frac (66595633123998777714774117541412992847228843871484329803804418852981003770404429190655311661750009765625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_5e50ece888112deb
  have hBridge2 : q11EdgeS005G012082P04AtanP4 = N3.frac (114487112393795375403591792019517154116449923181262404267649463311610582456000390625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_97781492e3e22ca1
  have hBridge3 : q11EdgeS005G012082P04AtanDown = N3.frac (24118182395) (274877906944) := by simp only [q11EdgeS005G012082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24118182395 : Int) * (24118182395 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (581686722038487936025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G012082P04AtanDown * q11EdgeS005G012082P04AtanDown) = N3.frac (581686722038487936025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P04AtanDown ^ 2) = (q11EdgeS005G012082P04AtanDown * q11EdgeS005G012082P04AtanDown) := pow_two q11EdgeS005G012082P04AtanDown
  have hBridge10 : (q11EdgeS005G012082P04AtanDown ^ 2) = N3.frac (581686722038487936025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (114487112393795375403591792019517154116449923181262404267649463311610582456000390625 : Int) * (581686722038487936025 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (66595633123998777714774117541412992847228843871484329803804418852981003770404429190655311661750009765625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G012082P04AtanP4 * (q11EdgeS005G012082P04AtanDown ^ 2)) = N3.frac (66595633123998777714774117541412992847228843871484329803804418852981003770404429190655311661750009765625) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (66595633123998777714774117541412992847228843871484329803804418852981003770404429190655311661750009765625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (66595633123998777714774117541412992847228843871484329803804418852981003770404429190655311661750009765625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G012082P04AtanP4 * (q11EdgeS005G012082P04AtanDown ^ 2)) = q11EdgeS005G012082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P04AtanDown ^ 2) 4 q11EdgeS005G012082P04AtanP4 q11EdgeS005G012082P04AtanP5 q11EdgeS005G012082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d2865b3ef9a03bfa : q11EdgeS005G012082P04AtanP6 = N3.frac (38737795533976597008134443251971644990773726532261435419402297738984345285902029783849010731478320127098265346652500244140625) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS005G012082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P04AtanP6_exact : (q11EdgeS005G012082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G012082P04AtanP6 := by
  have hBridge1 : q11EdgeS005G012082P04AtanP6 = N3.frac (38737795533976597008134443251971644990773726532261435419402297738984345285902029783849010731478320127098265346652500244140625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_d2865b3ef9a03bfa
  have hBridge2 : q11EdgeS005G012082P04AtanP5 = N3.frac (66595633123998777714774117541412992847228843871484329803804418852981003770404429190655311661750009765625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_5e50ece888112deb
  have hBridge3 : q11EdgeS005G012082P04AtanDown = N3.frac (24118182395) (274877906944) := by simp only [q11EdgeS005G012082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24118182395 : Int) * (24118182395 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (581686722038487936025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G012082P04AtanDown * q11EdgeS005G012082P04AtanDown) = N3.frac (581686722038487936025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P04AtanDown ^ 2) = (q11EdgeS005G012082P04AtanDown * q11EdgeS005G012082P04AtanDown) := pow_two q11EdgeS005G012082P04AtanDown
  have hBridge10 : (q11EdgeS005G012082P04AtanDown ^ 2) = N3.frac (581686722038487936025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (66595633123998777714774117541412992847228843871484329803804418852981003770404429190655311661750009765625 : Int) * (581686722038487936025 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (38737795533976597008134443251971644990773726532261435419402297738984345285902029783849010731478320127098265346652500244140625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G012082P04AtanP5 * (q11EdgeS005G012082P04AtanDown ^ 2)) = N3.frac (38737795533976597008134443251971644990773726532261435419402297738984345285902029783849010731478320127098265346652500244140625) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (38737795533976597008134443251971644990773726532261435419402297738984345285902029783849010731478320127098265346652500244140625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (38737795533976597008134443251971644990773726532261435419402297738984345285902029783849010731478320127098265346652500244140625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G012082P04AtanP5 * (q11EdgeS005G012082P04AtanDown ^ 2)) = q11EdgeS005G012082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P04AtanDown ^ 2) 5 q11EdgeS005G012082P04AtanP5 q11EdgeS005G012082P04AtanP6 q11EdgeS005G012082P04AtanP5_exact hBridge19
def q11EdgeS005G012082P04AtanSeries : QI := ⟨((40326302609295440186361824071653980907021662499052686259101299996376406278016542700022715111025159924396501035310398487460100569373898995323430212182105 : Rat) / (9009 * 2 ^ 494)), ((40326302609715812869973808278464364617430728102553247737277500094262926517002427754076719522461810499365063456486200287104121177826454000146608441548711 : Rat) / (9009 * 2 ^ 494))⟩
def q11EdgeS005G012082P04AtanShifted : QI := ⟨((40326302609295440186361824071653980907021662499052686259101299996376406278016542700022715111025159924396501035310398487460100569373898995323430212182105 : Rat) / (9009 * 2 ^ 494)), ((40326302609715812869973808278464364617430728102553247737277500094262926517002427754076719522461810499365063456486200287104121177826454000146608441548711 : Rat) / (9009 * 2 ^ 494))⟩
def q11EdgeS005G012082P04AtanPositive : QI := ⟨((40326302609295440186361824071653980907021662499052686259101299996376406278016542700022715111025159924396501035310398487460100569373898995323430212182105 : Rat) / (9009 * 2 ^ 494)), ((40326302609715812869973808278464364617430728102553247737277500094262926517002427754076719522461810499365063456486200287104121177826454000146608441548711 : Rat) / (9009 * 2 ^ 494))⟩
def q11EdgeS005G012082P04AtanValue : QI := ⟨((96226299853 : Rat) / 1099511627776), ((96226299855 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_b502d06774e76e3e : q11EdgeS005G012082P04AtanSeries.lo = N3.frac (40326302609295440186361824071653980907021662499052686259101299996376406278016542700022715111025159924396501035310398487460100569373898995323430212182105) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G012082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3f0ed36d3fc36eba : q11EdgeS005G012082P04AtanSeries.hi = N3.frac (40326302609715812869973808278464364617430728102553247737277500094262926517002427754076719522461810499365063456486200287104121177826454000146608441548711) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G012082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P04AtanSeries_exact : atser q11EdgeS005G012082P04AtanRatio = q11EdgeS005G012082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G012082P04AtanRatio q11EdgeS005G012082P04AtanDown q11EdgeS005G012082P04AtanUp q11EdgeS005G012082P04AtanH0 q11EdgeS005G012082P04AtanP6 q11EdgeS005G012082P04AtanSeries
    q11EdgeS005G012082P04AtanDown_exact q11EdgeS005G012082P04AtanUp_exact q11EdgeS005G012082P04AtanH0_exact q11EdgeS005G012082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G012082P04AtanDown = N3.frac (24118182395) (274877906944) := by simp only [q11EdgeS005G012082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G012082P04AtanUp = N3.frac (96472729581) (1099511627776) := by simp only [q11EdgeS005G012082P04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G012082P04AtanH0 = N3.frac (1702240059670456313749921658255033693881867964852586628108730747923295056941233334863481184402077306569441156223787193) (((693 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_d2c4c5355bd194bc
  have hBridge7 : q11EdgeS005G012082P04AtanP6 = N3.frac (38737795533976597008134443251971644990773726532261435419402297738984345285902029783849010731478320127098265346652500244140625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_d2865b3ef9a03bfa
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 274877906944 ≤ (24118182395 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G012082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (24118182395 : Int) * (1702240059670456313749921658255033693881867964852586628108730747923295056941233334863481184402077306569441156223787193 : Int) * (((693 * 2 ^ 418 : Nat) : Int) : Int) = (41054936239207748967899956970755760055913487159622133584264402070358797652710576366491551630059929496732113539024988958439067235 : Int) * 274877906944 * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G012082P04AtanDown * q11EdgeS005G012082P04AtanH0) = N3.frac (41054936239207748967899956970755760055913487159622133584264402070358797652710576366491551630059929496732113539024988958439067235) (((693 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (24118182395 : Int) * (38737795533976597008134443251971644990773726532261435419402297738984345285902029783849010731478320127098265346652500244140625 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (934285218268663986303597801032829077255668828678932151269657938750920541655043576427592865962106492813555545718672903570965623779296875 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G012082P04AtanDown * q11EdgeS005G012082P04AtanP6) = N3.frac (934285218268663986303597801032829077255668828678932151269657938750920541655043576427592865962106492813555545718672903570965623779296875) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (934285218268663986303597801032829077255668828678932151269657938750920541655043576427592865962106492813555545718672903570965623779296875 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (934285218268663986303597801032829077255668828678932151269657938750920541655043576427592865962106492813555545718672903570965623779296875 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G012082P04AtanDown * q11EdgeS005G012082P04AtanP6) / (13 : Rat)) = N3.frac (934285218268663986303597801032829077255668828678932151269657938750920541655043576427592865962106492813555545718672903570965623779296875) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((41054936239207748967899956970755760055913487159622133584264402070358797652710576366491551630059929496732113539024988958439067235 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (934285218268663986303597801032829077255668828678932151269657938750920541655043576427592865962106492813555545718672903570965623779296875 : Int) * ((693 * 2 ^ 418 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (40326302609295440186361824071653980907021662499052686259101299996376406278016542700022715111025159924396501035310398487460100569373898995323430212182105 : Int) * ((693 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G012082P04AtanDown * q11EdgeS005G012082P04AtanH0) - ((q11EdgeS005G012082P04AtanDown * q11EdgeS005G012082P04AtanP6) / (13 : Rat))) = N3.frac (40326302609295440186361824071653980907021662499052686259101299996376406278016542700022715111025159924396501035310398487460100569373898995323430212182105) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((41054936239207748967899956970755760055913487159622133584264402070358797652710576366491551630059929496732113539024988958439067235 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (934285218268663986303597801032829077255668828678932151269657938750920541655043576427592865962106492813555545718672903570965623779296875 : Int) * ((693 * 2 ^ 418 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (40326302609296735105674344439938997693573894000153762616097848996338066023919651475893449001422088568108724514909438075446466650018248353677988317650855 : Int) * ((693 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G012082P04AtanDown * q11EdgeS005G012082P04AtanH0) + ((q11EdgeS005G012082P04AtanDown * q11EdgeS005G012082P04AtanP6) / (13 : Rat))) = N3.frac (40326302609296735105674344439938997693573894000153762616097848996338066023919651475893449001422088568108724514909438075446466650018248353677988317650855) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((96472729581 : Int) * 274877906944 - (24118182395 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge43 : (q11EdgeS005G012082P04AtanUp - q11EdgeS005G012082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((40326302609296735105674344439938997693573894000153762616097848996338066023919651475893449001422088568108724514909438075446466650018248353677988317650855 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 494 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (40326302609715812869973808278464364617430728102553247737277500094262926517002427754076719522461810499365063456486200287104121177826454000146608441548711 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G012082P04AtanDown * q11EdgeS005G012082P04AtanH0) + ((q11EdgeS005G012082P04AtanDown * q11EdgeS005G012082P04AtanP6) / (13 : Rat))) + (q11EdgeS005G012082P04AtanUp - q11EdgeS005G012082P04AtanDown)) = N3.frac (40326302609715812869973808278464364617430728102553247737277500094262926517002427754076719522461810499365063456486200287104121177826454000146608441548711) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G012082P04AtanSeries.lo = N3.frac (40326302609295440186361824071653980907021662499052686259101299996376406278016542700022715111025159924396501035310398487460100569373898995323430212182105) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b502d06774e76e3e
  have hBridge52 : q11EdgeS005G012082P04AtanSeries.hi = N3.frac (40326302609715812869973808278464364617430728102553247737277500094262926517002427754076719522461810499365063456486200287104121177826454000146608441548711) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3f0ed36d3fc36eba
  have hInt53 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (40326302609295440186361824071653980907021662499052686259101299996376406278016542700022715111025159924396501035310398487460100569373898995323430212182105 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (40326302609295440186361824071653980907021662499052686259101299996376406278016542700022715111025159924396501035310398487460100569373898995323430212182105 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G012082P04AtanDown * q11EdgeS005G012082P04AtanH0) - ((q11EdgeS005G012082P04AtanDown * q11EdgeS005G012082P04AtanP6) / (13 : Rat))) = q11EdgeS005G012082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (40326302609715812869973808278464364617430728102553247737277500094262926517002427754076719522461810499365063456486200287104121177826454000146608441548711 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (40326302609715812869973808278464364617430728102553247737277500094262926517002427754076719522461810499365063456486200287104121177826454000146608441548711 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G012082P04AtanDown * q11EdgeS005G012082P04AtanH0) + ((q11EdgeS005G012082P04AtanDown * q11EdgeS005G012082P04AtanP6) / (13 : Rat))) + (q11EdgeS005G012082P04AtanUp - q11EdgeS005G012082P04AtanDown)) = q11EdgeS005G012082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_09b0cfa9c25eb727 : q11EdgeS005G012082P04AtanShifted.lo = N3.frac (40326302609295440186361824071653980907021662499052686259101299996376406278016542700022715111025159924396501035310398487460100569373898995323430212182105) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G012082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b814fbc0ba35a1d6 : q11EdgeS005G012082P04AtanShifted.hi = N3.frac (40326302609715812869973808278464364617430728102553247737277500094262926517002427754076719522461810499365063456486200287104121177826454000146608441548711) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G012082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P04AtanShifted_exact : atanS q11EdgeS005G012082P04AtanReduced = q11EdgeS005G012082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G012082P04AtanReduced q11EdgeS005G012082P04AtanRatio q11EdgeS005G012082P04AtanIndex q11EdgeS005G012082P04AtanSeries q11EdgeS005G012082P04AtanShifted
    q11EdgeS005G012082P04AtanIndex_exact q11EdgeS005G012082P04AtanRatio_exact q11EdgeS005G012082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G012082P04AtanSeries.lo = N3.frac (40326302609295440186361824071653980907021662499052686259101299996376406278016542700022715111025159924396501035310398487460100569373898995323430212182105) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b502d06774e76e3e
  have hBridge5 : q11EdgeS005G012082P04AtanSeries.hi = N3.frac (40326302609715812869973808278464364617430728102553247737277500094262926517002427754076719522461810499365063456486200287104121177826454000146608441548711) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3f0ed36d3fc36eba
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) + (40326302609295440186361824071653980907021662499052686259101299996376406278016542700022715111025159924396501035310398487460100569373898995323430212182105 : Int) * 1) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (40326302609295440186361824071653980907021662499052686259101299996376406278016542700022715111025159924396501035310398487460100569373898995323430212182105 : Int) * 1 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS005G012082P04AtanSeries.lo) = N3.frac (40326302609295440186361824071653980907021662499052686259101299996376406278016542700022715111025159924396501035310398487460100569373898995323430212182105) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) + (40326302609715812869973808278464364617430728102553247737277500094262926517002427754076719522461810499365063456486200287104121177826454000146608441548711 : Int) * 1) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (40326302609715812869973808278464364617430728102553247737277500094262926517002427754076719522461810499365063456486200287104121177826454000146608441548711 : Int) * 1 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS005G012082P04AtanSeries.hi) = N3.frac (40326302609715812869973808278464364617430728102553247737277500094262926517002427754076719522461810499365063456486200287104121177826454000146608441548711) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS005G012082P04AtanShifted.lo = N3.frac (40326302609295440186361824071653980907021662499052686259101299996376406278016542700022715111025159924396501035310398487460100569373898995323430212182105) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_09b0cfa9c25eb727
  have hBridge17 : q11EdgeS005G012082P04AtanShifted.hi = N3.frac (40326302609715812869973808278464364617430728102553247737277500094262926517002427754076719522461810499365063456486200287104121177826454000146608441548711) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b814fbc0ba35a1d6
  have hInt18 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (40326302609295440186361824071653980907021662499052686259101299996376406278016542700022715111025159924396501035310398487460100569373898995323430212182105 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (40326302609295440186361824071653980907021662499052686259101299996376406278016542700022715111025159924396501035310398487460100569373898995323430212182105 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS005G012082P04AtanSeries.lo) = q11EdgeS005G012082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (40326302609715812869973808278464364617430728102553247737277500094262926517002427754076719522461810499365063456486200287104121177826454000146608441548711 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (40326302609715812869973808278464364617430728102553247737277500094262926517002427754076719522461810499365063456486200287104121177826454000146608441548711 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS005G012082P04AtanSeries.hi) = q11EdgeS005G012082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS005G012082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_91a0264f163ae428 : q11EdgeS005G012082P04AtanPositive.lo = N3.frac (40326302609295440186361824071653980907021662499052686259101299996376406278016542700022715111025159924396501035310398487460100569373898995323430212182105) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G012082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1d0a62a3f34276a3 : q11EdgeS005G012082P04AtanPositive.hi = N3.frac (40326302609715812869973808278464364617430728102553247737277500094262926517002427754076719522461810499365063456486200287104121177826454000146608441548711) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G012082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P04AtanPositive_exact : atanP q11EdgeS005G012082P04AtanMagnitude = q11EdgeS005G012082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G012082P04AtanMagnitude q11EdgeS005G012082P04AtanReduced q11EdgeS005G012082P04AtanShifted q11EdgeS005G012082P04AtanPositive
    q11EdgeS005G012082P04AtanReduced_exact q11EdgeS005G012082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G012082P04AtanMagnitude = N3.frac (78453579600774975811) (894145147412500000000) := by simp only [q11EdgeS005G012082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (894145147412500000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (78453579600774975811 : Int) * 1 ≤ (1 : Int) * 894145147412500000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G012082P04AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G012082P04AtanShifted.lo = N3.frac (40326302609295440186361824071653980907021662499052686259101299996376406278016542700022715111025159924396501035310398487460100569373898995323430212182105) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_09b0cfa9c25eb727
  have hBridge10 : q11EdgeS005G012082P04AtanShifted.hi = N3.frac (40326302609715812869973808278464364617430728102553247737277500094262926517002427754076719522461810499365063456486200287104121177826454000146608441548711) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b814fbc0ba35a1d6
  have hBridge11 : q11EdgeS005G012082P04AtanPositive.lo = N3.frac (40326302609295440186361824071653980907021662499052686259101299996376406278016542700022715111025159924396501035310398487460100569373898995323430212182105) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_91a0264f163ae428
  have hBridge12 : q11EdgeS005G012082P04AtanPositive.hi = N3.frac (40326302609715812869973808278464364617430728102553247737277500094262926517002427754076719522461810499365063456486200287104121177826454000146608441548711) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1d0a62a3f34276a3
  have hInt13 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt15 : (40326302609295440186361824071653980907021662499052686259101299996376406278016542700022715111025159924396501035310398487460100569373898995323430212182105 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (40326302609295440186361824071653980907021662499052686259101299996376406278016542700022715111025159924396501035310398487460100569373898995323430212182105 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G012082P04AtanShifted.lo = q11EdgeS005G012082P04AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt18 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (40326302609715812869973808278464364617430728102553247737277500094262926517002427754076719522461810499365063456486200287104121177826454000146608441548711 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (40326302609715812869973808278464364617430728102553247737277500094262926517002427754076719522461810499365063456486200287104121177826454000146608441548711 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G012082P04AtanShifted.hi = q11EdgeS005G012082P04AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G012082P04AtanValue_exact : atanI q11EdgeS005G012082P04AtanArgument = q11EdgeS005G012082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G012082P04AtanArgument q11EdgeS005G012082P04AtanMagnitude q11EdgeS005G012082P04AtanPositive q11EdgeS005G012082P04AtanValue
    q11EdgeS005G012082P04AtanMagnitude_exact q11EdgeS005G012082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G012082P04AtanArgument = N3.frac (78453579600774975811) (894145147412500000000) := by simp only [q11EdgeS005G012082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (894145147412500000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 894145147412500000000 ≤ (78453579600774975811 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G012082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G012082P04AtanPositive.lo = N3.frac (40326302609295440186361824071653980907021662499052686259101299996376406278016542700022715111025159924396501035310398487460100569373898995323430212182105) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_91a0264f163ae428
  have hBridge10 : q11EdgeS005G012082P04AtanPositive.hi = N3.frac (40326302609715812869973808278464364617430728102553247737277500094262926517002427754076719522461810499365063456486200287104121177826454000146608441548711) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1d0a62a3f34276a3
  have hInt11 : 0 < ((9009 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (96226299853 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) ≤ (40326302609295440186361824071653980907021662499052686259101299996376406278016542700022715111025159924396501035310398487460100569373898995323430212182105 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 99367674284766424788002447156840090270549068658258223844391269571249552427576633649775470428102788534934068309056708613797417486671260643778449073242112 rfl
  have hInt13 : (40326302609295440186361824071653980907021662499052686259101299996376406278016542700022715111025159924396501035310398487460100569373898995323430212182105 : Int) * 1099511627776 < ((96226299853 : Int)+1) * ((9009 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 361413200504863920633072958760657421640696684354272568162717666915907781506950132989964846161960813836508715086336864506859430391795637887743999443206143 rfl
  have hBridge14 : (rdn q11EdgeS005G012082P04AtanPositive.lo) = N3.frac (96226299853) 1099511627776 := root129_rdn_cert (96226299853 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((9009 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt16 : ((96226299855 : Int)-1) * ((9009 * 2 ^ 494 : Nat) : Int) < (40326302609715812869973808278464364617430728102553247737277500094262926517002427754076719522461810499365063456486200287104121177826454000146608441548711 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 100791453125914273778216259650368894891377470245201901206780738379831229763998005239831658227049573897160813502210452038099267427512588136898449073242111 rfl
  have hInt17 : (40326302609715812869973808278464364617430728102553247737277500094262926517002427754076719522461810499365063456486200287104121177826454000146608441548711 : Int) * 1099511627776 ≤ (96226299855 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 359989421663716071642859146267128617019868282767328890800328198107326104170528761399908658363014028474281969893183121082557580450954310394623999443206144 rfl
  have hBridge18 : (rup q11EdgeS005G012082P04AtanPositive.hi) = N3.frac (96226299855) 1099511627776 := root129_rup_cert (96226299855 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G012082P04AtanValue.lo = N3.frac (96226299853) (1099511627776) := by simp only [q11EdgeS005G012082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G012082P04AtanValue.hi = N3.frac (96226299855) (1099511627776) := by simp only [q11EdgeS005G012082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (96226299853 : Int) * 1099511627776 = (96226299853 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G012082P04AtanPositive.lo) = q11EdgeS005G012082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (96226299855 : Int) * 1099511627776 = (96226299855 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G012082P04AtanPositive.hi) = q11EdgeS005G012082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G012082P04 : EV := ⟨⟨((1510052199 : Rat) / 137438953472), ((3020104399 : Rat) / 274877906944)⟩, ⟨((252098756615 : Rat) / 2199023255552), ((63024689155 : Rat) / 549755813888)⟩, ⟨((96226299853 : Rat) / 1099511627776), ((96226299855 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G012082P04AtU_exact : edge q11EdgeS005G012082P04U q11EdgeS005G012082Y = q11EdgeS005G012082P04 := by
  refine q11Edge082_exact q11EdgeS005G012082P04U q11EdgeS005G012082Y q11EdgeS005G012082P04LogArgument q11EdgeS005G012082P04AtanArgument q11EdgeS005G012082P04LogValue q11EdgeS005G012082P04AtanValue q11EdgeS005G012082P04
    q11EdgeS005G012082P04LogArgument_exact q11EdgeS005G012082P04AtanArgument_exact q11EdgeS005G012082P04LogValue_exact q11EdgeS005G012082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G012082P04U = N3.frac (78453579600774975811) (800359831592118445000) := by simp only [q11EdgeS005G012082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 800359831592118445000 ≤ (78453579600774975811 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G012082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (160071966318423689 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 160071966318423689 ≤ (178829029482500000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G012082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G012082P04LogValue.lo = N3.frac (252098756615) (1099511627776) := by simp only [q11EdgeS005G012082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G012082P04LogValue.hi = N3.frac (63024689155) (274877906944) := by simp only [q11EdgeS005G012082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (252098756615 : Int) * (2199023255552 : Int) = (252098756615 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P04LogValue.lo) = N3.frac (252098756615) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (63024689155 : Int) * (549755813888 : Int) = (63024689155 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P04LogValue.hi) = N3.frac (63024689155) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G012082P04AtanValue.lo = N3.frac (96226299853) (1099511627776) := by simp only [q11EdgeS005G012082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G012082P04AtanValue.hi = N3.frac (96226299855) (1099511627776) := by simp only [q11EdgeS005G012082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((252098756615 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1946924498937 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1946924498937) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1760009882480750762308287856640000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (78453579600774975811 : Int) * (-1946924498937 : Int) * (1760009882480750762308287856640000 : Int) = (-152743196154052864277719470212907 : Int) * 800359831592118445000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G012082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P04LogValue.lo) - (1 : Rat))) = N3.frac (-152743196154052864277719470212907) (1760009882480750762308287856640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (160071966318423689 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (5500030882752346132213399552 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (178829029482500000 : Int) * (96226299853 : Int) * (5500030882752346132213399552 : Int) = (537751744168875700502265625 : Int) * 160071966318423689 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G012082Y * q11EdgeS005G012082P04AtanValue.lo) = N3.frac (537751744168875700502265625) (5500030882752346132213399552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1760009882480750762308287856640000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (5500030882752346132213399552 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (1760009882480750762308287856640000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-152743196154052864277719470212907 : Int) * 5500030882752346132213399552 + (537751744168875700502265625 : Int) * 1760009882480750762308287856640000) * (1760009882480750762308287856640000 : Int) = (19337361979987359883005529787093 : Int) * 1760009882480750762308287856640000 * 5500030882752346132213399552 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G012082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G012082Y * q11EdgeS005G012082P04AtanValue.lo)) = N3.frac (19337361979987359883005529787093) (1760009882480750762308287856640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((63024689155 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-486731124733 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P04LogValue.hi) - (1 : Rat)) = N3.frac (-486731124733) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (440002470620187690577071964160000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (78453579600774975811 : Int) * (-486731124733 : Int) * (440002470620187690577071964160000 : Int) = (-38185799038415149094928898833463 : Int) * 800359831592118445000 * 549755813888 := by decide +kernel
  have hBridge67 : (q11EdgeS005G012082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P04LogValue.hi) - (1 : Rat))) = N3.frac (-38185799038415149094928898833463) (440002470620187690577071964160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (160071966318423689 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (5500030882752346132213399552 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (178829029482500000 : Int) * (96226299855 : Int) * (5500030882752346132213399552 : Int) = (537751744180052514844921875 : Int) * 160071966318423689 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G012082Y * q11EdgeS005G012082P04AtanValue.hi) = N3.frac (537751744180052514844921875) (5500030882752346132213399552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (440002470620187690577071964160000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (5500030882752346132213399552 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (440002470620187690577071964160000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-38185799038415149094928898833463 : Int) * 5500030882752346132213399552 + (537751744180052514844921875 : Int) * 440002470620187690577071964160000) * (440002470620187690577071964160000 : Int) = (4834340495989052092664851166537 : Int) * 440002470620187690577071964160000 * 5500030882752346132213399552 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G012082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G012082Y * q11EdgeS005G012082P04AtanValue.hi)) = N3.frac (4834340495989052092664851166537) (440002470620187690577071964160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1760009882480750762308287856640000 : Nat) := by decide +kernel
  have hInt79 : (12080417592 : Int) * 1760009882480750762308287856640000 ≤ (19337361979987359883005529787093 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (19337361979987359883005529787093 : Int) * 1099511627776 < ((12080417592 : Int)+1) * 1760009882480750762308287856640000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G012082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G012082Y * q11EdgeS005G012082P04AtanValue.lo))) = N3.frac (12080417592) 1099511627776 := root129_rdn_cert (12080417592 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (440002470620187690577071964160000 : Nat) := by decide +kernel
  have hInt83 : ((12080417596 : Int)-1) * 440002470620187690577071964160000 < (4834340495989052092664851166537 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (4834340495989052092664851166537 : Int) * 1099511627776 ≤ (12080417596 : Int) * 440002470620187690577071964160000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G012082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G012082Y * q11EdgeS005G012082P04AtanValue.hi))) = N3.frac (12080417596) 1099511627776 := root129_rup_cert (12080417596 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G012082P04.g.lo = N3.frac (1510052199) (137438953472) := by simp only [q11EdgeS005G012082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (12080417592 : Int) * 137438953472 = (1510052199 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G012082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G012082Y * q11EdgeS005G012082P04AtanValue.lo))) = q11EdgeS005G012082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G012082P04.g.hi = N3.frac (3020104399) (274877906944) := by simp only [q11EdgeS005G012082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (12080417596 : Int) * 274877906944 = (3020104399 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G012082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G012082Y * q11EdgeS005G012082P04AtanValue.hi))) = q11EdgeS005G012082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G012082P04.l.lo = N3.frac (252098756615) (2199023255552) := by simp only [q11EdgeS005G012082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (252098756615 : Int) * 2199023255552 = (252098756615 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P04LogValue.lo) = q11EdgeS005G012082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G012082P04.l.hi = N3.frac (63024689155) (549755813888) := by simp only [q11EdgeS005G012082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (63024689155 : Int) * 549755813888 = (63024689155 : Int) * 549755813888 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P04LogValue.hi) = q11EdgeS005G012082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G012082P04.a.lo = N3.frac (96226299853) (1099511627776) := by simp only [q11EdgeS005G012082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (96226299853 : Int) * 1099511627776 = (96226299853 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G012082P04AtanValue.lo = q11EdgeS005G012082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G012082P04.a.hi = N3.frac (96226299855) (1099511627776) := by simp only [q11EdgeS005G012082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (96226299855 : Int) * 1099511627776 = (96226299855 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G012082P04AtanValue.hi = q11EdgeS005G012082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G012082P04_exact : edge (q11EdgeS005G012082X - pinnedEdge 4) q11EdgeS005G012082Y = q11EdgeS005G012082P04 := by
  rw [q11EdgeS005G012082P04U_exact]
  exact q11EdgeS005G012082P04AtU_exact

end Li2Lean.P0.Q11Data
end
