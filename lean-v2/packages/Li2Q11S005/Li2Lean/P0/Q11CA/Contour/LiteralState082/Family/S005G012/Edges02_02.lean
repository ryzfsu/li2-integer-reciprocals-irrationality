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

def q11EdgeS005G012082P02U : Rat := ((278543537498804587061 : Rat) / 800359831592118445000)
def q11EdgeS005G012082P02LogArgument : Rat := ((877082046923669312597553015587094728617721 : Rat) / 640575860026164198494969842909218025000000)
def q11EdgeS005G012082P02AtanArgument : Rat := ((278543537498804587061 : Rat) / 894145147412500000000)
theorem q11EdgeS005G012082P02U_exact : q11EdgeS005G012082X - pinnedEdge 2 = q11EdgeS005G012082P02U := by
  have hBridge1 : q11EdgeS005G012082X = N3.frac (678723453294863809561) (800359831592118445000) := by simp only [q11EdgeS005G012082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((678723453294863809561 : Int) * 32 - (16 : Int) * 800359831592118445000) * (800359831592118445000 : Int) = (278543537498804587061 : Int) * 800359831592118445000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G012082X - pinnedEdge 2) = N3.frac (278543537498804587061) (800359831592118445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G012082P02U = N3.frac (278543537498804587061) (800359831592118445000) := by simp only [q11EdgeS005G012082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (278543537498804587061 : Int) * 800359831592118445000 = (278543537498804587061 : Int) * 800359831592118445000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G012082X - pinnedEdge 2) = q11EdgeS005G012082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G012082P02LogArgument_exact : q11EdgeS005G012082P02U ^ 2 + q11EdgeS005G012082Y ^ 2 = q11EdgeS005G012082P02LogArgument := by
  have hBridge1 : q11EdgeS005G012082P02U = N3.frac (278543537498804587061) (800359831592118445000) := by simp only [q11EdgeS005G012082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (640575860026164198494969842909218025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (278543537498804587061 : Int) * (278543537498804587061 : Int) * (640575860026164198494969842909218025000000 : Int) = (77586502282347957152396765587094728617721 : Int) * 800359831592118445000 * 800359831592118445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082P02U * q11EdgeS005G012082P02U) = N3.frac (77586502282347957152396765587094728617721) (640575860026164198494969842909218025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P02U ^ 2) = (q11EdgeS005G012082P02U * q11EdgeS005G012082P02U) := pow_two q11EdgeS005G012082P02U
  have hBridge8 : (q11EdgeS005G012082P02U ^ 2) = N3.frac (77586502282347957152396765587094728617721) (640575860026164198494969842909218025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((77586502282347957152396765587094728617721 : Int) * 25623034401046567939798793716368721 + (31979821785652854217806250000000000 : Int) * 640575860026164198494969842909218025000000) * (640575860026164198494969842909218025000000 : Int) = (877082046923669312597553015587094728617721 : Int) * 640575860026164198494969842909218025000000 * 25623034401046567939798793716368721 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G012082P02U ^ 2) + (q11EdgeS005G012082Y ^ 2)) = N3.frac (877082046923669312597553015587094728617721) (640575860026164198494969842909218025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G012082P02LogArgument = N3.frac (877082046923669312597553015587094728617721) (640575860026164198494969842909218025000000) := by simp only [q11EdgeS005G012082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (640575860026164198494969842909218025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (640575860026164198494969842909218025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (877082046923669312597553015587094728617721 : Int) * 640575860026164198494969842909218025000000 = (877082046923669312597553015587094728617721 : Int) * 640575860026164198494969842909218025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G012082P02U ^ 2) + (q11EdgeS005G012082Y ^ 2)) = q11EdgeS005G012082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G012082P02AtanArgument_exact : q11EdgeS005G012082P02U / q11EdgeS005G012082Y = q11EdgeS005G012082P02AtanArgument := by
  have hBridge1 : q11EdgeS005G012082P02U = N3.frac (278543537498804587061) (800359831592118445000) := by simp only [q11EdgeS005G012082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082Y = N3.frac (178829029482500000) (160071966318423689) := by simp only [q11EdgeS005G012082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (160071966318423689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (178829029482500000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (278543537498804587061 : Int) * 160071966318423689 * (894145147412500000000 : Int) = (278543537498804587061 : Int) * 800359831592118445000 * (178829029482500000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082P02U / q11EdgeS005G012082Y) = N3.frac (278543537498804587061) (894145147412500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G012082P02AtanArgument = N3.frac (278543537498804587061) (894145147412500000000) := by simp only [q11EdgeS005G012082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (278543537498804587061 : Int) * 894145147412500000000 = (278543537498804587061 : Int) * 894145147412500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G012082P02U / q11EdgeS005G012082Y) = q11EdgeS005G012082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G012082P02LogK : Int := 1
def q11EdgeS005G012082P02LogDown : Rat := ((376365224357 : Rat) / 549755813888)
def q11EdgeS005G012082P02LogUp : Rat := ((752730448715 : Rat) / 1099511627776)
def q11EdgeS005G012082P02LogY : Rat := ((-173390589531 : Rat) / 926121038245)
theorem q11EdgeS005G012082P02LogK_exact : logRed q11EdgeS005G012082P02LogArgument = q11EdgeS005G012082P02LogK := by
  have hBridge1 : q11EdgeS005G012082P02LogArgument = N3.frac (877082046923669312597553015587094728617721) (640575860026164198494969842909218025000000) := by simp only [q11EdgeS005G012082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (640575860026164198494969842909218025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (177146511990901056824517238365948086092681 : Int) * 877082046923669312597553015587094728617721 + (-242550547153028352648387699009080650828681 : Int) * 640575860026164198494969842909218025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G012082P02LogArgument.num = (877082046923669312597553015587094728617721 : Int) ∧ q11EdgeS005G012082P02LogArgument.den = (640575860026164198494969842909218025000000 : Nat) := N3.canonical hInt2 (177146511990901056824517238365948086092681) (-242550547153028352648387699009080650828681) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 877082046923669312597553015587094728617721 := by decide +kernel
  have hInt6 : (877082046923669312597553015587094728617721 : Nat) < 2 ^ (139 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 877082046923669312597553015587094728617721 = 139 := N3.log2 hInt5 hInt6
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
  have hInt21 : (877082046923669312597553015587094728617721 : Int) * 1 * (1281151720052328396989939685818436050000000 : Int) = (877082046923669312597553015587094728617721 : Int) * 640575860026164198494969842909218025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G012082P02LogArgument / pow2z (1 : Int)) = N3.frac (877082046923669312597553015587094728617721) (1281151720052328396989939685818436050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (877082046923669312597553015587094728617721 : Int) * 3 ≤ (4 : Int) * 1281151720052328396989939685818436050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G012082P02LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (1281151720052328396989939685818436050000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 1281151720052328396989939685818436050000000 ≤ (877082046923669312597553015587094728617721 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G012082P02LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 138 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G012082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G012082P02LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 877082046923669312597553015587094728617721 : Int) - (Nat.log2 640575860026164198494969842909218025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G012082P02LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G012082P02LogDown_exact : rdn (q11EdgeS005G012082P02LogArgument / pow2z q11EdgeS005G012082P02LogK) = q11EdgeS005G012082P02LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G012082P02LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G012082P02LogK]
  have hBridge8 : pow2z q11EdgeS005G012082P02LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082P02LogArgument = N3.frac (877082046923669312597553015587094728617721) (640575860026164198494969842909218025000000) := by simp only [q11EdgeS005G012082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (640575860026164198494969842909218025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1281151720052328396989939685818436050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (877082046923669312597553015587094728617721 : Int) * 1 * (1281151720052328396989939685818436050000000 : Int) = (877082046923669312597553015587094728617721 : Int) * 640575860026164198494969842909218025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082P02LogArgument / pow2z q11EdgeS005G012082P02LogK) = N3.frac (877082046923669312597553015587094728617721) (1281151720052328396989939685818436050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1281151720052328396989939685818436050000000 : Nat) := by decide +kernel
  have hInt17 : (752730448714 : Int) * 1281151720052328396989939685818436050000000 ≤ (877082046923669312597553015587094728617721 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (877082046923669312597553015587094728617721 : Int) * 1099511627776 < ((752730448714 : Int)+1) * 1281151720052328396989939685818436050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G012082P02LogArgument / pow2z q11EdgeS005G012082P02LogK)) = N3.frac (752730448714) 1099511627776 := root129_rdn_cert (752730448714 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G012082P02LogDown = N3.frac (376365224357) (549755813888) := by simp only [q11EdgeS005G012082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (752730448714 : Int) * 549755813888 = (376365224357 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G012082P02LogArgument / pow2z q11EdgeS005G012082P02LogK)) = q11EdgeS005G012082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G012082P02LogUp_exact : rup (q11EdgeS005G012082P02LogArgument / pow2z q11EdgeS005G012082P02LogK) = q11EdgeS005G012082P02LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G012082P02LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G012082P02LogK]
  have hBridge8 : pow2z q11EdgeS005G012082P02LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082P02LogArgument = N3.frac (877082046923669312597553015587094728617721) (640575860026164198494969842909218025000000) := by simp only [q11EdgeS005G012082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (640575860026164198494969842909218025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1281151720052328396989939685818436050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (877082046923669312597553015587094728617721 : Int) * 1 * (1281151720052328396989939685818436050000000 : Int) = (877082046923669312597553015587094728617721 : Int) * 640575860026164198494969842909218025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082P02LogArgument / pow2z q11EdgeS005G012082P02LogK) = N3.frac (877082046923669312597553015587094728617721) (1281151720052328396989939685818436050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1281151720052328396989939685818436050000000 : Nat) := by decide +kernel
  have hInt17 : ((752730448715 : Int)-1) * 1281151720052328396989939685818436050000000 < (877082046923669312597553015587094728617721 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (877082046923669312597553015587094728617721 : Int) * 1099511627776 ≤ (752730448715 : Int) * 1281151720052328396989939685818436050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G012082P02LogArgument / pow2z q11EdgeS005G012082P02LogK)) = N3.frac (752730448715) 1099511627776 := root129_rup_cert (752730448715 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G012082P02LogUp = N3.frac (752730448715) (1099511627776) := by simp only [q11EdgeS005G012082P02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (752730448715 : Int) * 1099511627776 = (752730448715 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G012082P02LogArgument / pow2z q11EdgeS005G012082P02LogK)) = q11EdgeS005G012082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G012082P02LogY_exact : logCoordinate q11EdgeS005G012082P02LogDown = q11EdgeS005G012082P02LogY := by
  have hBridge1 : q11EdgeS005G012082P02LogDown = N3.frac (376365224357) (549755813888) := by simp only [q11EdgeS005G012082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((376365224357 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-173390589531 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G012082P02LogDown - (1 : Rat)) = N3.frac (-173390589531) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((376365224357 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (926121038245 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G012082P02LogDown + (1 : Rat)) = N3.frac (926121038245) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (926121038245 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (926121038245 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-173390589531 : Int) * 549755813888 * (926121038245 : Int) = (-173390589531 : Int) * 549755813888 * (926121038245 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G012082P02LogDown - (1 : Rat)) / (q11EdgeS005G012082P02LogDown + (1 : Rat))) = N3.frac (-173390589531) (926121038245) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G012082P02LogDown = ((q11EdgeS005G012082P02LogDown - (1 : Rat)) / (q11EdgeS005G012082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G012082P02LogDown = N3.frac (-173390589531) (926121038245) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G012082P02LogY = N3.frac (-173390589531) (926121038245) := by simp only [q11EdgeS005G012082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (926121038245 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (926121038245 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-173390589531 : Int) * 926121038245 = (-173390589531 : Int) * 926121038245 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G012082P02LogDown = q11EdgeS005G012082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G012082P02LogH0 : Rat := ((36167736272403312539037669160391511256643858328251348313864686521847688416105744016159814357931622961341010850474115999932 : Rat) / 35741125535403662007011380533180217716192673772311920411634286100727883484926555715927885957003777390448199883516376953125)
def q11EdgeS005G012082P02LogH1 : Rat := ((42569837261458149710993915869916369735553544309744897594573140797704648121948617194150357711734861 : Rat) / 125012655262872025093388936618952007088854063097741434796726090457474311100544571804070817590234375)
def q11EdgeS005G012082P02LogH2 : Rat := ((9966996042417100491654801282444138931707774934163356535982764692362522592 : Rat) / 48584442654608002557847489164980909771929645659810068736913073528176203125)
def q11EdgeS005G012082P02LogH3 : Rat := ((8319087432501282259142695899388712087789740315847 : Rat) / 56645018772589780509635290656040869700542618048125)
def q11EdgeS005G012082P02LogH4 : Rat := ((9705280621121133820679924 : Rat) / 84912317570519678515322475)
def q11EdgeS005G012082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G012082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G012082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G012082P02LogP1 : Rat := ((30064296537907726799961 : Rat) / 857700177479996752680025)
def q11EdgeS005G012082P02LogP2 : Rat := ((903861926319250527747043136013481437309601521 : Rat) / 735649594449217928696562216312219087020034000625)
def q11EdgeS005G012082P02LogP3 : Rat := ((27173972982186452491765209810863413865754183184294152198877388340681 : Rat) / 630966787722181851400616742402349477557527865711819074505364591275015625)
def q11EdgeS005G012082P02LogP4 : Rat := ((816966381849546269873838598911216147069956081123651313889789129468352427896784455805513441 : Rat) / 541180325813298809928090634714077952765602004752127423362450608041014333768591219931042500390625)
def q11EdgeS005G012082P02LogP5 : Rat := ((24561519565426315855861318244255791191394845318398484444895471449044783987038230582706840429433359361379503775801 : Rat) / 464170461498748857233914032898444385924580178861193771579666053256206279025020204102959557883165940135690907578134765625)
def q11EdgeS005G012082P02LogP6 : Rat := ((738424807636599282271343542307612932592908488613685272903619728055096672919008390033013462757833063328992949239199588234038958519543761 : Rat) / 398119087208448894337463818036456704511135569378135202670491848809692461194371662127251638618020197841144215538714823160626098769102343994140625)
theorem q11EdgeS005G012082P02LogH6_exact : hsum (q11EdgeS005G012082P02LogY ^ 2) 6 0 = q11EdgeS005G012082P02LogH6 := by
  have hBridge1 : q11EdgeS005G012082P02LogY = N3.frac (-173390589531) (926121038245) := by simp only [q11EdgeS005G012082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (926121038245 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (926121038245 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (857700177479996752680025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-173390589531 : Int) * (-173390589531 : Int) * (857700177479996752680025 : Int) = (30064296537907726799961 : Int) * 926121038245 * 926121038245 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082P02LogY * q11EdgeS005G012082P02LogY) = N3.frac (30064296537907726799961) (857700177479996752680025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P02LogY ^ 2) = (q11EdgeS005G012082P02LogY * q11EdgeS005G012082P02LogY) := pow_two q11EdgeS005G012082P02LogY
  have hBridge8 : (q11EdgeS005G012082P02LogY ^ 2) = N3.frac (30064296537907726799961) (857700177479996752680025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082P02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G012082P02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G012082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G012082P02LogH5_exact : hsum (q11EdgeS005G012082P02LogY ^ 2) 5 1 = q11EdgeS005G012082P02LogH5 := by
  have hBridge1 : q11EdgeS005G012082P02LogY = N3.frac (-173390589531) (926121038245) := by simp only [q11EdgeS005G012082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (926121038245 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (926121038245 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (857700177479996752680025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-173390589531 : Int) * (-173390589531 : Int) * (857700177479996752680025 : Int) = (30064296537907726799961 : Int) * 926121038245 * 926121038245 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082P02LogY * q11EdgeS005G012082P02LogY) = N3.frac (30064296537907726799961) (857700177479996752680025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P02LogY ^ 2) = (q11EdgeS005G012082P02LogY * q11EdgeS005G012082P02LogY) := pow_two q11EdgeS005G012082P02LogY
  have hBridge8 : (q11EdgeS005G012082P02LogY ^ 2) = N3.frac (30064296537907726799961) (857700177479996752680025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082P02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G012082P02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G012082P02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G012082P02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (857700177479996752680025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (30064296537907726799961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 857700177479996752680025 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G012082P02LogY ^ 2) * q11EdgeS005G012082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G012082P02LogY ^ 2) * q11EdgeS005G012082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G012082P02LogY ^ 2) * q11EdgeS005G012082P02LogH6)) = q11EdgeS005G012082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G012082P02LogY ^ 2) 5 0 q11EdgeS005G012082P02LogH6 q11EdgeS005G012082P02LogH5 q11EdgeS005G012082P02LogH6_exact hBridge32
theorem q11EdgeS005G012082P02LogH4_exact : hsum (q11EdgeS005G012082P02LogY ^ 2) 4 2 = q11EdgeS005G012082P02LogH4 := by
  have hBridge1 : q11EdgeS005G012082P02LogY = N3.frac (-173390589531) (926121038245) := by simp only [q11EdgeS005G012082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (926121038245 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (926121038245 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (857700177479996752680025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-173390589531 : Int) * (-173390589531 : Int) * (857700177479996752680025 : Int) = (30064296537907726799961 : Int) * 926121038245 * 926121038245 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082P02LogY * q11EdgeS005G012082P02LogY) = N3.frac (30064296537907726799961) (857700177479996752680025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P02LogY ^ 2) = (q11EdgeS005G012082P02LogY * q11EdgeS005G012082P02LogY) := pow_two q11EdgeS005G012082P02LogY
  have hBridge8 : (q11EdgeS005G012082P02LogY ^ 2) = N3.frac (30064296537907726799961) (857700177479996752680025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082P02LogH4 = N3.frac (9705280621121133820679924) (84912317570519678515322475) := by simp only [q11EdgeS005G012082P02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G012082P02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G012082P02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (857700177479996752680025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9434701952279964279480275 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (30064296537907726799961 : Int) * (1 : Int) * (9434701952279964279480275 : Int) = (30064296537907726799961 : Int) * 857700177479996752680025 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G012082P02LogY ^ 2) * q11EdgeS005G012082P02LogH5) = N3.frac (30064296537907726799961) (9434701952279964279480275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (9434701952279964279480275 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (84912317570519678515322475 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 9434701952279964279480275 + (30064296537907726799961 : Int) * 9) * (84912317570519678515322475 : Int) = (9705280621121133820679924 : Int) * 9 * 9434701952279964279480275 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G012082P02LogY ^ 2) * q11EdgeS005G012082P02LogH5)) = N3.frac (9705280621121133820679924) (84912317570519678515322475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (84912317570519678515322475 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (84912317570519678515322475 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (9705280621121133820679924 : Int) * 84912317570519678515322475 = (9705280621121133820679924 : Int) * 84912317570519678515322475 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G012082P02LogY ^ 2) * q11EdgeS005G012082P02LogH5)) = q11EdgeS005G012082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G012082P02LogY ^ 2) 4 1 q11EdgeS005G012082P02LogH5 q11EdgeS005G012082P02LogH4 q11EdgeS005G012082P02LogH5_exact hBridge32
theorem q11EdgeS005G012082P02LogH3_exact : hsum (q11EdgeS005G012082P02LogY ^ 2) 3 3 = q11EdgeS005G012082P02LogH3 := by
  have hBridge1 : q11EdgeS005G012082P02LogY = N3.frac (-173390589531) (926121038245) := by simp only [q11EdgeS005G012082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (926121038245 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (926121038245 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (857700177479996752680025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-173390589531 : Int) * (-173390589531 : Int) * (857700177479996752680025 : Int) = (30064296537907726799961 : Int) * 926121038245 * 926121038245 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082P02LogY * q11EdgeS005G012082P02LogY) = N3.frac (30064296537907726799961) (857700177479996752680025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P02LogY ^ 2) = (q11EdgeS005G012082P02LogY * q11EdgeS005G012082P02LogY) := pow_two q11EdgeS005G012082P02LogY
  have hBridge8 : (q11EdgeS005G012082P02LogY ^ 2) = N3.frac (30064296537907726799961) (857700177479996752680025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082P02LogH3 = N3.frac (8319087432501282259142695899388712087789740315847) (56645018772589780509635290656040869700542618048125) := by simp only [q11EdgeS005G012082P02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G012082P02LogH4 = N3.frac (9705280621121133820679924) (84912317570519678515322475) := by simp only [q11EdgeS005G012082P02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (857700177479996752680025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (84912317570519678515322475 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (8092145538941397215662184379434409957220374006875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (30064296537907726799961 : Int) * (9705280621121133820679924 : Int) * (8092145538941397215662184379434409957220374006875 : Int) = (32420270508555006211501645707757447224195186996 : Int) * 857700177479996752680025 * 84912317570519678515322475 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G012082P02LogY ^ 2) * q11EdgeS005G012082P02LogH4) = N3.frac (32420270508555006211501645707757447224195186996) (8092145538941397215662184379434409957220374006875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (8092145538941397215662184379434409957220374006875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (56645018772589780509635290656040869700542618048125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 8092145538941397215662184379434409957220374006875 + (32420270508555006211501645707757447224195186996 : Int) * 7) * (56645018772589780509635290656040869700542618048125 : Int) = (8319087432501282259142695899388712087789740315847 : Int) * 7 * 8092145538941397215662184379434409957220374006875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G012082P02LogY ^ 2) * q11EdgeS005G012082P02LogH4)) = N3.frac (8319087432501282259142695899388712087789740315847) (56645018772589780509635290656040869700542618048125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (56645018772589780509635290656040869700542618048125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (56645018772589780509635290656040869700542618048125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8319087432501282259142695899388712087789740315847 : Int) * 56645018772589780509635290656040869700542618048125 = (8319087432501282259142695899388712087789740315847 : Int) * 56645018772589780509635290656040869700542618048125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G012082P02LogY ^ 2) * q11EdgeS005G012082P02LogH4)) = q11EdgeS005G012082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G012082P02LogY ^ 2) 3 2 q11EdgeS005G012082P02LogH4 q11EdgeS005G012082P02LogH3 q11EdgeS005G012082P02LogH4_exact hBridge32
theorem q11EdgeS005G012082P02LogH2_exact : hsum (q11EdgeS005G012082P02LogY ^ 2) 2 4 = q11EdgeS005G012082P02LogH2 := by
  have hBridge1 : q11EdgeS005G012082P02LogY = N3.frac (-173390589531) (926121038245) := by simp only [q11EdgeS005G012082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (926121038245 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (926121038245 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (857700177479996752680025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-173390589531 : Int) * (-173390589531 : Int) * (857700177479996752680025 : Int) = (30064296537907726799961 : Int) * 926121038245 * 926121038245 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082P02LogY * q11EdgeS005G012082P02LogY) = N3.frac (30064296537907726799961) (857700177479996752680025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P02LogY ^ 2) = (q11EdgeS005G012082P02LogY * q11EdgeS005G012082P02LogY) := pow_two q11EdgeS005G012082P02LogY
  have hBridge8 : (q11EdgeS005G012082P02LogY ^ 2) = N3.frac (30064296537907726799961) (857700177479996752680025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082P02LogH2 = N3.frac (9966996042417100491654801282444138931707774934163356535982764692362522592) (48584442654608002557847489164980909771929645659810068736913073528176203125) := by simp only [q11EdgeS005G012082P02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G012082P02LogH3 = N3.frac (8319087432501282259142695899388712087789740315847) (56645018772589780509635290656040869700542618048125) := by simp only [q11EdgeS005G012082P02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (857700177479996752680025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (56645018772589780509635290656040869700542618048125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (48584442654608002557847489164980909771929645659810068736913073528176203125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (30064296537907726799961 : Int) * (8319087432501282259142695899388712087789740315847 : Int) * (48584442654608002557847489164980909771929645659810068736913073528176203125 : Int) = (250107511495499980085303449447956977321845802201342788600149986727281967 : Int) * 857700177479996752680025 * 56645018772589780509635290656040869700542618048125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G012082P02LogY ^ 2) * q11EdgeS005G012082P02LogH3) = N3.frac (250107511495499980085303449447956977321845802201342788600149986727281967) (48584442654608002557847489164980909771929645659810068736913073528176203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (48584442654608002557847489164980909771929645659810068736913073528176203125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (48584442654608002557847489164980909771929645659810068736913073528176203125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 48584442654608002557847489164980909771929645659810068736913073528176203125 + (250107511495499980085303449447956977321845802201342788600149986727281967 : Int) * 5) * (48584442654608002557847489164980909771929645659810068736913073528176203125 : Int) = (9966996042417100491654801282444138931707774934163356535982764692362522592 : Int) * 5 * 48584442654608002557847489164980909771929645659810068736913073528176203125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G012082P02LogY ^ 2) * q11EdgeS005G012082P02LogH3)) = N3.frac (9966996042417100491654801282444138931707774934163356535982764692362522592) (48584442654608002557847489164980909771929645659810068736913073528176203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (48584442654608002557847489164980909771929645659810068736913073528176203125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (48584442654608002557847489164980909771929645659810068736913073528176203125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (9966996042417100491654801282444138931707774934163356535982764692362522592 : Int) * 48584442654608002557847489164980909771929645659810068736913073528176203125 = (9966996042417100491654801282444138931707774934163356535982764692362522592 : Int) * 48584442654608002557847489164980909771929645659810068736913073528176203125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G012082P02LogY ^ 2) * q11EdgeS005G012082P02LogH3)) = q11EdgeS005G012082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G012082P02LogY ^ 2) 2 3 q11EdgeS005G012082P02LogH3 q11EdgeS005G012082P02LogH2 q11EdgeS005G012082P02LogH3_exact hBridge32
theorem q11EdgeS005G012082P02LogH1_exact : hsum (q11EdgeS005G012082P02LogY ^ 2) 1 5 = q11EdgeS005G012082P02LogH1 := by
  have hBridge1 : q11EdgeS005G012082P02LogY = N3.frac (-173390589531) (926121038245) := by simp only [q11EdgeS005G012082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (926121038245 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (926121038245 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (857700177479996752680025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-173390589531 : Int) * (-173390589531 : Int) * (857700177479996752680025 : Int) = (30064296537907726799961 : Int) * 926121038245 * 926121038245 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082P02LogY * q11EdgeS005G012082P02LogY) = N3.frac (30064296537907726799961) (857700177479996752680025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P02LogY ^ 2) = (q11EdgeS005G012082P02LogY * q11EdgeS005G012082P02LogY) := pow_two q11EdgeS005G012082P02LogY
  have hBridge8 : (q11EdgeS005G012082P02LogY ^ 2) = N3.frac (30064296537907726799961) (857700177479996752680025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082P02LogH1 = N3.frac (42569837261458149710993915869916369735553544309744897594573140797704648121948617194150357711734861) (125012655262872025093388936618952007088854063097741434796726090457474311100544571804070817590234375) := by simp only [q11EdgeS005G012082P02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G012082P02LogH2 = N3.frac (9966996042417100491654801282444138931707774934163356535982764692362522592) (48584442654608002557847489164980909771929645659810068736913073528176203125) := by simp only [q11EdgeS005G012082P02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (857700177479996752680025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (48584442654608002557847489164980909771929645659810068736913073528176203125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (41670885087624008364462978872984002362951354365913811598908696819158103700181523934690272530078125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (30064296537907726799961 : Int) * (9966996042417100491654801282444138931707774934163356535982764692362522592 : Int) * (41670885087624008364462978872984002362951354365913811598908696819158103700181523934690272530078125 : Int) = (299650724611380448843645665644122457534063314610361998554814659515514807255697753153361727218912 : Int) * 857700177479996752680025 * 48584442654608002557847489164980909771929645659810068736913073528176203125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G012082P02LogY ^ 2) * q11EdgeS005G012082P02LogH2) = N3.frac (299650724611380448843645665644122457534063314610361998554814659515514807255697753153361727218912) (41670885087624008364462978872984002362951354365913811598908696819158103700181523934690272530078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (41670885087624008364462978872984002362951354365913811598908696819158103700181523934690272530078125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (125012655262872025093388936618952007088854063097741434796726090457474311100544571804070817590234375 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 41670885087624008364462978872984002362951354365913811598908696819158103700181523934690272530078125 + (299650724611380448843645665644122457534063314610361998554814659515514807255697753153361727218912 : Int) * 3) * (125012655262872025093388936618952007088854063097741434796726090457474311100544571804070817590234375 : Int) = (42569837261458149710993915869916369735553544309744897594573140797704648121948617194150357711734861 : Int) * 3 * 41670885087624008364462978872984002362951354365913811598908696819158103700181523934690272530078125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G012082P02LogY ^ 2) * q11EdgeS005G012082P02LogH2)) = N3.frac (42569837261458149710993915869916369735553544309744897594573140797704648121948617194150357711734861) (125012655262872025093388936618952007088854063097741434796726090457474311100544571804070817590234375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (125012655262872025093388936618952007088854063097741434796726090457474311100544571804070817590234375 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (125012655262872025093388936618952007088854063097741434796726090457474311100544571804070817590234375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (42569837261458149710993915869916369735553544309744897594573140797704648121948617194150357711734861 : Int) * 125012655262872025093388936618952007088854063097741434796726090457474311100544571804070817590234375 = (42569837261458149710993915869916369735553544309744897594573140797704648121948617194150357711734861 : Int) * 125012655262872025093388936618952007088854063097741434796726090457474311100544571804070817590234375 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G012082P02LogY ^ 2) * q11EdgeS005G012082P02LogH2)) = q11EdgeS005G012082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G012082P02LogY ^ 2) 1 4 q11EdgeS005G012082P02LogH2 q11EdgeS005G012082P02LogH1 q11EdgeS005G012082P02LogH2_exact hBridge32
theorem q11EdgeS005G012082P02LogH0_exact : hsum (q11EdgeS005G012082P02LogY ^ 2) 0 6 = q11EdgeS005G012082P02LogH0 := by
  have hBridge1 : q11EdgeS005G012082P02LogY = N3.frac (-173390589531) (926121038245) := by simp only [q11EdgeS005G012082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (926121038245 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (926121038245 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (857700177479996752680025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-173390589531 : Int) * (-173390589531 : Int) * (857700177479996752680025 : Int) = (30064296537907726799961 : Int) * 926121038245 * 926121038245 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082P02LogY * q11EdgeS005G012082P02LogY) = N3.frac (30064296537907726799961) (857700177479996752680025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P02LogY ^ 2) = (q11EdgeS005G012082P02LogY * q11EdgeS005G012082P02LogY) := pow_two q11EdgeS005G012082P02LogY
  have hBridge8 : (q11EdgeS005G012082P02LogY ^ 2) = N3.frac (30064296537907726799961) (857700177479996752680025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082P02LogH0 = N3.frac (36167736272403312539037669160391511256643858328251348313864686521847688416105744016159814357931622961341010850474115999932) (35741125535403662007011380533180217716192673772311920411634286100727883484926555715927885957003777390448199883516376953125) := by simp only [q11EdgeS005G012082P02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G012082P02LogH1 = N3.frac (42569837261458149710993915869916369735553544309744897594573140797704648121948617194150357711734861) (125012655262872025093388936618952007088854063097741434796726090457474311100544571804070817590234375) := by simp only [q11EdgeS005G012082P02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (857700177479996752680025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (125012655262872025093388936618952007088854063097741434796726090457474311100544571804070817590234375 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (35741125535403662007011380533180217716192673772311920411634286100727883484926555715927885957003777390448199883516376953125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (30064296537907726799961 : Int) * (42569837261458149710993915869916369735553544309744897594573140797704648121948617194150357711734861 : Int) * (35741125535403662007011380533180217716192673772311920411634286100727883484926555715927885957003777390448199883516376953125 : Int) = (426610736999650532026288627211293540451184555939427902230400421119804931179188300231928400927845570892810966957739046807 : Int) * 857700177479996752680025 * 125012655262872025093388936618952007088854063097741434796726090457474311100544571804070817590234375 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G012082P02LogY ^ 2) * q11EdgeS005G012082P02LogH1) = N3.frac (426610736999650532026288627211293540451184555939427902230400421119804931179188300231928400927845570892810966957739046807) (35741125535403662007011380533180217716192673772311920411634286100727883484926555715927885957003777390448199883516376953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (35741125535403662007011380533180217716192673772311920411634286100727883484926555715927885957003777390448199883516376953125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (35741125535403662007011380533180217716192673772311920411634286100727883484926555715927885957003777390448199883516376953125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 35741125535403662007011380533180217716192673772311920411634286100727883484926555715927885957003777390448199883516376953125 + (426610736999650532026288627211293540451184555939427902230400421119804931179188300231928400927845570892810966957739046807 : Int) * 1) * (35741125535403662007011380533180217716192673772311920411634286100727883484926555715927885957003777390448199883516376953125 : Int) = (36167736272403312539037669160391511256643858328251348313864686521847688416105744016159814357931622961341010850474115999932 : Int) * 1 * 35741125535403662007011380533180217716192673772311920411634286100727883484926555715927885957003777390448199883516376953125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G012082P02LogY ^ 2) * q11EdgeS005G012082P02LogH1)) = N3.frac (36167736272403312539037669160391511256643858328251348313864686521847688416105744016159814357931622961341010850474115999932) (35741125535403662007011380533180217716192673772311920411634286100727883484926555715927885957003777390448199883516376953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (35741125535403662007011380533180217716192673772311920411634286100727883484926555715927885957003777390448199883516376953125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (35741125535403662007011380533180217716192673772311920411634286100727883484926555715927885957003777390448199883516376953125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (36167736272403312539037669160391511256643858328251348313864686521847688416105744016159814357931622961341010850474115999932 : Int) * 35741125535403662007011380533180217716192673772311920411634286100727883484926555715927885957003777390448199883516376953125 = (36167736272403312539037669160391511256643858328251348313864686521847688416105744016159814357931622961341010850474115999932 : Int) * 35741125535403662007011380533180217716192673772311920411634286100727883484926555715927885957003777390448199883516376953125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G012082P02LogY ^ 2) * q11EdgeS005G012082P02LogH1)) = q11EdgeS005G012082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G012082P02LogY ^ 2) 0 5 q11EdgeS005G012082P02LogH1 q11EdgeS005G012082P02LogH0 q11EdgeS005G012082P02LogH1_exact hBridge32
theorem q11EdgeS005G012082P02LogP0_exact : (q11EdgeS005G012082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G012082P02LogP0 := by
  have hBridge1 : q11EdgeS005G012082P02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G012082P02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G012082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G012082P02LogP1_exact : (q11EdgeS005G012082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G012082P02LogP1 := by
  have hBridge1 : q11EdgeS005G012082P02LogP1 = N3.frac (30064296537907726799961) (857700177479996752680025) := by simp only [q11EdgeS005G012082P02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082P02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G012082P02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082P02LogY = N3.frac (-173390589531) (926121038245) := by simp only [q11EdgeS005G012082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (926121038245 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (926121038245 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (857700177479996752680025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-173390589531 : Int) * (-173390589531 : Int) * (857700177479996752680025 : Int) = (30064296537907726799961 : Int) * 926121038245 * 926121038245 := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082P02LogY * q11EdgeS005G012082P02LogY) = N3.frac (30064296537907726799961) (857700177479996752680025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P02LogY ^ 2) = (q11EdgeS005G012082P02LogY * q11EdgeS005G012082P02LogY) := pow_two q11EdgeS005G012082P02LogY
  have hBridge10 : (q11EdgeS005G012082P02LogY ^ 2) = N3.frac (30064296537907726799961) (857700177479996752680025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (857700177479996752680025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (857700177479996752680025 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (30064296537907726799961 : Int) * (857700177479996752680025 : Int) = (30064296537907726799961 : Int) * 1 * 857700177479996752680025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082P02LogP0 * (q11EdgeS005G012082P02LogY ^ 2)) = N3.frac (30064296537907726799961) (857700177479996752680025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (857700177479996752680025 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (857700177479996752680025 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (30064296537907726799961 : Int) * 857700177479996752680025 = (30064296537907726799961 : Int) * 857700177479996752680025 := by decide +kernel
  have hBridge19 : (q11EdgeS005G012082P02LogP0 * (q11EdgeS005G012082P02LogY ^ 2)) = q11EdgeS005G012082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P02LogY ^ 2) 0 q11EdgeS005G012082P02LogP0 q11EdgeS005G012082P02LogP1 q11EdgeS005G012082P02LogP0_exact hBridge19
theorem q11EdgeS005G012082P02LogP2_exact : (q11EdgeS005G012082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G012082P02LogP2 := by
  have hBridge1 : q11EdgeS005G012082P02LogP2 = N3.frac (903861926319250527747043136013481437309601521) (735649594449217928696562216312219087020034000625) := by simp only [q11EdgeS005G012082P02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082P02LogP1 = N3.frac (30064296537907726799961) (857700177479996752680025) := by simp only [q11EdgeS005G012082P02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082P02LogY = N3.frac (-173390589531) (926121038245) := by simp only [q11EdgeS005G012082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (926121038245 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (926121038245 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (857700177479996752680025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-173390589531 : Int) * (-173390589531 : Int) * (857700177479996752680025 : Int) = (30064296537907726799961 : Int) * 926121038245 * 926121038245 := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082P02LogY * q11EdgeS005G012082P02LogY) = N3.frac (30064296537907726799961) (857700177479996752680025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P02LogY ^ 2) = (q11EdgeS005G012082P02LogY * q11EdgeS005G012082P02LogY) := pow_two q11EdgeS005G012082P02LogY
  have hBridge10 : (q11EdgeS005G012082P02LogY ^ 2) = N3.frac (30064296537907726799961) (857700177479996752680025) := hBridge9.trans hBridge8
  have hInt11 : (857700177479996752680025 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (857700177479996752680025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (735649594449217928696562216312219087020034000625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (30064296537907726799961 : Int) * (30064296537907726799961 : Int) * (735649594449217928696562216312219087020034000625 : Int) = (903861926319250527747043136013481437309601521 : Int) * 857700177479996752680025 * 857700177479996752680025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082P02LogP1 * (q11EdgeS005G012082P02LogY ^ 2)) = N3.frac (903861926319250527747043136013481437309601521) (735649594449217928696562216312219087020034000625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (735649594449217928696562216312219087020034000625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (735649594449217928696562216312219087020034000625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (903861926319250527747043136013481437309601521 : Int) * 735649594449217928696562216312219087020034000625 = (903861926319250527747043136013481437309601521 : Int) * 735649594449217928696562216312219087020034000625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G012082P02LogP1 * (q11EdgeS005G012082P02LogY ^ 2)) = q11EdgeS005G012082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P02LogY ^ 2) 1 q11EdgeS005G012082P02LogP1 q11EdgeS005G012082P02LogP2 q11EdgeS005G012082P02LogP1_exact hBridge19
theorem q11EdgeS005G012082P02LogP3_exact : (q11EdgeS005G012082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G012082P02LogP3 := by
  have hBridge1 : q11EdgeS005G012082P02LogP3 = N3.frac (27173972982186452491765209810863413865754183184294152198877388340681) (630966787722181851400616742402349477557527865711819074505364591275015625) := by simp only [q11EdgeS005G012082P02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082P02LogP2 = N3.frac (903861926319250527747043136013481437309601521) (735649594449217928696562216312219087020034000625) := by simp only [q11EdgeS005G012082P02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082P02LogY = N3.frac (-173390589531) (926121038245) := by simp only [q11EdgeS005G012082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (926121038245 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (926121038245 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (857700177479996752680025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-173390589531 : Int) * (-173390589531 : Int) * (857700177479996752680025 : Int) = (30064296537907726799961 : Int) * 926121038245 * 926121038245 := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082P02LogY * q11EdgeS005G012082P02LogY) = N3.frac (30064296537907726799961) (857700177479996752680025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P02LogY ^ 2) = (q11EdgeS005G012082P02LogY * q11EdgeS005G012082P02LogY) := pow_two q11EdgeS005G012082P02LogY
  have hBridge10 : (q11EdgeS005G012082P02LogY ^ 2) = N3.frac (30064296537907726799961) (857700177479996752680025) := hBridge9.trans hBridge8
  have hInt11 : (735649594449217928696562216312219087020034000625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (857700177479996752680025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (630966787722181851400616742402349477557527865711819074505364591275015625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (903861926319250527747043136013481437309601521 : Int) * (30064296537907726799961 : Int) * (630966787722181851400616742402349477557527865711819074505364591275015625 : Int) = (27173972982186452491765209810863413865754183184294152198877388340681 : Int) * 735649594449217928696562216312219087020034000625 * 857700177479996752680025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082P02LogP2 * (q11EdgeS005G012082P02LogY ^ 2)) = N3.frac (27173972982186452491765209810863413865754183184294152198877388340681) (630966787722181851400616742402349477557527865711819074505364591275015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (630966787722181851400616742402349477557527865711819074505364591275015625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (630966787722181851400616742402349477557527865711819074505364591275015625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (27173972982186452491765209810863413865754183184294152198877388340681 : Int) * 630966787722181851400616742402349477557527865711819074505364591275015625 = (27173972982186452491765209810863413865754183184294152198877388340681 : Int) * 630966787722181851400616742402349477557527865711819074505364591275015625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G012082P02LogP2 * (q11EdgeS005G012082P02LogY ^ 2)) = q11EdgeS005G012082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P02LogY ^ 2) 2 q11EdgeS005G012082P02LogP2 q11EdgeS005G012082P02LogP3 q11EdgeS005G012082P02LogP2_exact hBridge19
theorem q11EdgeS005G012082P02LogP4_exact : (q11EdgeS005G012082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G012082P02LogP4 := by
  have hBridge1 : q11EdgeS005G012082P02LogP4 = N3.frac (816966381849546269873838598911216147069956081123651313889789129468352427896784455805513441) (541180325813298809928090634714077952765602004752127423362450608041014333768591219931042500390625) := by simp only [q11EdgeS005G012082P02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082P02LogP3 = N3.frac (27173972982186452491765209810863413865754183184294152198877388340681) (630966787722181851400616742402349477557527865711819074505364591275015625) := by simp only [q11EdgeS005G012082P02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082P02LogY = N3.frac (-173390589531) (926121038245) := by simp only [q11EdgeS005G012082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (926121038245 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (926121038245 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (857700177479996752680025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-173390589531 : Int) * (-173390589531 : Int) * (857700177479996752680025 : Int) = (30064296537907726799961 : Int) * 926121038245 * 926121038245 := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082P02LogY * q11EdgeS005G012082P02LogY) = N3.frac (30064296537907726799961) (857700177479996752680025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P02LogY ^ 2) = (q11EdgeS005G012082P02LogY * q11EdgeS005G012082P02LogY) := pow_two q11EdgeS005G012082P02LogY
  have hBridge10 : (q11EdgeS005G012082P02LogY ^ 2) = N3.frac (30064296537907726799961) (857700177479996752680025) := hBridge9.trans hBridge8
  have hInt11 : (630966787722181851400616742402349477557527865711819074505364591275015625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (857700177479996752680025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (541180325813298809928090634714077952765602004752127423362450608041014333768591219931042500390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (27173972982186452491765209810863413865754183184294152198877388340681 : Int) * (30064296537907726799961 : Int) * (541180325813298809928090634714077952765602004752127423362450608041014333768591219931042500390625 : Int) = (816966381849546269873838598911216147069956081123651313889789129468352427896784455805513441 : Int) * 630966787722181851400616742402349477557527865711819074505364591275015625 * 857700177479996752680025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082P02LogP3 * (q11EdgeS005G012082P02LogY ^ 2)) = N3.frac (816966381849546269873838598911216147069956081123651313889789129468352427896784455805513441) (541180325813298809928090634714077952765602004752127423362450608041014333768591219931042500390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (541180325813298809928090634714077952765602004752127423362450608041014333768591219931042500390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (541180325813298809928090634714077952765602004752127423362450608041014333768591219931042500390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (816966381849546269873838598911216147069956081123651313889789129468352427896784455805513441 : Int) * 541180325813298809928090634714077952765602004752127423362450608041014333768591219931042500390625 = (816966381849546269873838598911216147069956081123651313889789129468352427896784455805513441 : Int) * 541180325813298809928090634714077952765602004752127423362450608041014333768591219931042500390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G012082P02LogP3 * (q11EdgeS005G012082P02LogY ^ 2)) = q11EdgeS005G012082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P02LogY ^ 2) 3 q11EdgeS005G012082P02LogP3 q11EdgeS005G012082P02LogP4 q11EdgeS005G012082P02LogP3_exact hBridge19
theorem q11EdgeS005G012082P02LogP5_exact : (q11EdgeS005G012082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G012082P02LogP5 := by
  have hBridge1 : q11EdgeS005G012082P02LogP5 = N3.frac (24561519565426315855861318244255791191394845318398484444895471449044783987038230582706840429433359361379503775801) (464170461498748857233914032898444385924580178861193771579666053256206279025020204102959557883165940135690907578134765625) := by simp only [q11EdgeS005G012082P02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082P02LogP4 = N3.frac (816966381849546269873838598911216147069956081123651313889789129468352427896784455805513441) (541180325813298809928090634714077952765602004752127423362450608041014333768591219931042500390625) := by simp only [q11EdgeS005G012082P02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082P02LogY = N3.frac (-173390589531) (926121038245) := by simp only [q11EdgeS005G012082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (926121038245 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (926121038245 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (857700177479996752680025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-173390589531 : Int) * (-173390589531 : Int) * (857700177479996752680025 : Int) = (30064296537907726799961 : Int) * 926121038245 * 926121038245 := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082P02LogY * q11EdgeS005G012082P02LogY) = N3.frac (30064296537907726799961) (857700177479996752680025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P02LogY ^ 2) = (q11EdgeS005G012082P02LogY * q11EdgeS005G012082P02LogY) := pow_two q11EdgeS005G012082P02LogY
  have hBridge10 : (q11EdgeS005G012082P02LogY ^ 2) = N3.frac (30064296537907726799961) (857700177479996752680025) := hBridge9.trans hBridge8
  have hInt11 : (541180325813298809928090634714077952765602004752127423362450608041014333768591219931042500390625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (857700177479996752680025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (464170461498748857233914032898444385924580178861193771579666053256206279025020204102959557883165940135690907578134765625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (816966381849546269873838598911216147069956081123651313889789129468352427896784455805513441 : Int) * (30064296537907726799961 : Int) * (464170461498748857233914032898444385924580178861193771579666053256206279025020204102959557883165940135690907578134765625 : Int) = (24561519565426315855861318244255791191394845318398484444895471449044783987038230582706840429433359361379503775801 : Int) * 541180325813298809928090634714077952765602004752127423362450608041014333768591219931042500390625 * 857700177479996752680025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082P02LogP4 * (q11EdgeS005G012082P02LogY ^ 2)) = N3.frac (24561519565426315855861318244255791191394845318398484444895471449044783987038230582706840429433359361379503775801) (464170461498748857233914032898444385924580178861193771579666053256206279025020204102959557883165940135690907578134765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (464170461498748857233914032898444385924580178861193771579666053256206279025020204102959557883165940135690907578134765625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (464170461498748857233914032898444385924580178861193771579666053256206279025020204102959557883165940135690907578134765625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (24561519565426315855861318244255791191394845318398484444895471449044783987038230582706840429433359361379503775801 : Int) * 464170461498748857233914032898444385924580178861193771579666053256206279025020204102959557883165940135690907578134765625 = (24561519565426315855861318244255791191394845318398484444895471449044783987038230582706840429433359361379503775801 : Int) * 464170461498748857233914032898444385924580178861193771579666053256206279025020204102959557883165940135690907578134765625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G012082P02LogP4 * (q11EdgeS005G012082P02LogY ^ 2)) = q11EdgeS005G012082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P02LogY ^ 2) 4 q11EdgeS005G012082P02LogP4 q11EdgeS005G012082P02LogP5 q11EdgeS005G012082P02LogP4_exact hBridge19
theorem q11EdgeS005G012082P02LogP6_exact : (q11EdgeS005G012082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G012082P02LogP6 := by
  have hBridge1 : q11EdgeS005G012082P02LogP6 = N3.frac (738424807636599282271343542307612932592908488613685272903619728055096672919008390033013462757833063328992949239199588234038958519543761) (398119087208448894337463818036456704511135569378135202670491848809692461194371662127251638618020197841144215538714823160626098769102343994140625) := by simp only [q11EdgeS005G012082P02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082P02LogP5 = N3.frac (24561519565426315855861318244255791191394845318398484444895471449044783987038230582706840429433359361379503775801) (464170461498748857233914032898444385924580178861193771579666053256206279025020204102959557883165940135690907578134765625) := by simp only [q11EdgeS005G012082P02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082P02LogY = N3.frac (-173390589531) (926121038245) := by simp only [q11EdgeS005G012082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (926121038245 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (926121038245 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (857700177479996752680025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-173390589531 : Int) * (-173390589531 : Int) * (857700177479996752680025 : Int) = (30064296537907726799961 : Int) * 926121038245 * 926121038245 := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082P02LogY * q11EdgeS005G012082P02LogY) = N3.frac (30064296537907726799961) (857700177479996752680025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P02LogY ^ 2) = (q11EdgeS005G012082P02LogY * q11EdgeS005G012082P02LogY) := pow_two q11EdgeS005G012082P02LogY
  have hBridge10 : (q11EdgeS005G012082P02LogY ^ 2) = N3.frac (30064296537907726799961) (857700177479996752680025) := hBridge9.trans hBridge8
  have hInt11 : (464170461498748857233914032898444385924580178861193771579666053256206279025020204102959557883165940135690907578134765625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (857700177479996752680025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (398119087208448894337463818036456704511135569378135202670491848809692461194371662127251638618020197841144215538714823160626098769102343994140625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (24561519565426315855861318244255791191394845318398484444895471449044783987038230582706840429433359361379503775801 : Int) * (30064296537907726799961 : Int) * (398119087208448894337463818036456704511135569378135202670491848809692461194371662127251638618020197841144215538714823160626098769102343994140625 : Int) = (738424807636599282271343542307612932592908488613685272903619728055096672919008390033013462757833063328992949239199588234038958519543761 : Int) * 464170461498748857233914032898444385924580178861193771579666053256206279025020204102959557883165940135690907578134765625 * 857700177479996752680025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082P02LogP5 * (q11EdgeS005G012082P02LogY ^ 2)) = N3.frac (738424807636599282271343542307612932592908488613685272903619728055096672919008390033013462757833063328992949239199588234038958519543761) (398119087208448894337463818036456704511135569378135202670491848809692461194371662127251638618020197841144215538714823160626098769102343994140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (398119087208448894337463818036456704511135569378135202670491848809692461194371662127251638618020197841144215538714823160626098769102343994140625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (398119087208448894337463818036456704511135569378135202670491848809692461194371662127251638618020197841144215538714823160626098769102343994140625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (738424807636599282271343542307612932592908488613685272903619728055096672919008390033013462757833063328992949239199588234038958519543761 : Int) * 398119087208448894337463818036456704511135569378135202670491848809692461194371662127251638618020197841144215538714823160626098769102343994140625 = (738424807636599282271343542307612932592908488613685272903619728055096672919008390033013462757833063328992949239199588234038958519543761 : Int) * 398119087208448894337463818036456704511135569378135202670491848809692461194371662127251638618020197841144215538714823160626098769102343994140625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G012082P02LogP5 * (q11EdgeS005G012082P02LogY ^ 2)) = q11EdgeS005G012082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P02LogY ^ 2) 5 q11EdgeS005G012082P02LogP5 q11EdgeS005G012082P02LogP6 q11EdgeS005G012082P02LogP5_exact hBridge19
def q11EdgeS005G012082P02LogPositive : QI := ⟨((172751412245 : Rat) / 549755813888), ((86375706519 : Rat) / 274877906944)⟩
theorem q11EdgeS005G012082P02LogPositive_exact : logPos q11EdgeS005G012082P02LogArgument q11EdgeS005G012082P02LogK = q11EdgeS005G012082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G012082P02LogArgument q11EdgeS005G012082P02LogK q11EdgeS005G012082P02LogDown q11EdgeS005G012082P02LogUp q11EdgeS005G012082P02LogY q11EdgeS005G012082P02LogH0 q11EdgeS005G012082P02LogP6 q11EdgeS005G012082P02LogPositive
    q11EdgeS005G012082P02LogDown_exact q11EdgeS005G012082P02LogUp_exact q11EdgeS005G012082P02LogY_exact q11EdgeS005G012082P02LogH0_exact q11EdgeS005G012082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G012082P02LogDown = N3.frac (376365224357) (549755813888) := by simp only [q11EdgeS005G012082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G012082P02LogUp = N3.frac (752730448715) (1099511627776) := by simp only [q11EdgeS005G012082P02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G012082P02LogY = N3.frac (-173390589531) (926121038245) := by simp only [q11EdgeS005G012082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G012082P02LogH0 = N3.frac (36167736272403312539037669160391511256643858328251348313864686521847688416105744016159814357931622961341010850474115999932) (35741125535403662007011380533180217716192673772311920411634286100727883484926555715927885957003777390448199883516376953125) := by simp only [q11EdgeS005G012082P02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G012082P02LogP6 = N3.frac (738424807636599282271343542307612932592908488613685272903619728055096672919008390033013462757833063328992949239199588234038958519543761) (398119087208448894337463818036456704511135569378135202670491848809692461194371662127251638618020197841144215538714823160626098769102343994140625) := by simp only [q11EdgeS005G012082P02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (376365224357 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G012082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (926121038245 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-173390589531 : Int) * 1 < (0 : Int) * 926121038245 := by decide +kernel
  have hBridge16 : q11EdgeS005G012082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G012082P02LogY) = N3.frac (173390589531) (926121038245) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-173390589531) (926121038245))
  have hInt18 : (926121038245 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (35741125535403662007011380533180217716192673772311920411634286100727883484926555715927885957003777390448199883516376953125 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (33100608288892920963108440208919644903015501782476096465612552820845480103281570587206973026048293746228743622013475085288914697265625 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-173390589531 : Int) * (36167736272403312539037669160391511256643858328251348313864686521847688416105744016159814357931622961341010850474115999932 : Int) * (33100608288892920963108440208919644903015501782476096465612552820845480103281570587206973026048293746228743622013475085288914697265625 : Int) = (-6271145114273742767340985907136421931557501236045945396486620816985680605858174590197325802233282351054533893691174664084289035911892 : Int) * 926121038245 * 35741125535403662007011380533180217716192673772311920411634286100727883484926555715927885957003777390448199883516376953125 := by decide +kernel
  have hBridge22 : (q11EdgeS005G012082P02LogY * q11EdgeS005G012082P02LogH0) = N3.frac (-6271145114273742767340985907136421931557501236045945396486620816985680605858174590197325802233282351054533893691174664084289035911892) (33100608288892920963108440208919644903015501782476096465612552820845480103281570587206973026048293746228743622013475085288914697265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (33100608288892920963108440208919644903015501782476096465612552820845480103281570587206973026048293746228743622013475085288914697265625 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (33100608288892920963108440208919644903015501782476096465612552820845480103281570587206973026048293746228743622013475085288914697265625 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-6271145114273742767340985907136421931557501236045945396486620816985680605858174590197325802233282351054533893691174664084289035911892 : Int) * (33100608288892920963108440208919644903015501782476096465612552820845480103281570587206973026048293746228743622013475085288914697265625 : Int) = (-12542290228547485534681971814272843863115002472091890792973241633971361211716349180394651604466564702109067787382349328168578071823784 : Int) * 1 * 33100608288892920963108440208919644903015501782476096465612552820845480103281570587206973026048293746228743622013475085288914697265625 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G012082P02LogY * q11EdgeS005G012082P02LogH0)) = N3.frac (-12542290228547485534681971814272843863115002472091890792973241633971361211716349180394651604466564702109067787382349328168578071823784) (33100608288892920963108440208919644903015501782476096465612552820845480103281570587206973026048293746228743622013475085288914697265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (926121038245 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (398119087208448894337463818036456704511135569378135202670491848809692461194371662127251638618020197841144215538714823160626098769102343994140625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (368706462390640388759834292560045040442844048676427802899179407644441949580480856479696632865298402591020788473490634018490614996284979346516655821533203125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (173390589531 : Int) * (738424807636599282271343542307612932592908488613685272903619728055096672919008390033013462757833063328992949239199588234038958519543761 : Int) * (368706462390640388759834292560045040442844048676427802899179407644441949580480856479696632865298402591020788473490634018490614996284979346516655821533203125 : Int) = (128035912720425220365039733508146846531644167270661090383251244791315112166623547363759388860040387938697744873127174538472466218924947704942966091 : Int) * 926121038245 * 398119087208448894337463818036456704511135569378135202670491848809692461194371662127251638618020197841144215538714823160626098769102343994140625 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G012082P02LogY) * q11EdgeS005G012082P02LogP6) = N3.frac (128035912720425220365039733508146846531644167270661090383251244791315112166623547363759388860040387938697744873127174538472466218924947704942966091) (368706462390640388759834292560045040442844048676427802899179407644441949580480856479696632865298402591020788473490634018490614996284979346516655821533203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (926121038245 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (926121038245 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (857700177479996752680025 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-173390589531 : Int) * (-173390589531 : Int) * (857700177479996752680025 : Int) = (30064296537907726799961 : Int) * 926121038245 * 926121038245 := by decide +kernel
  have hBridge37 : (q11EdgeS005G012082P02LogY * q11EdgeS005G012082P02LogY) = N3.frac (30064296537907726799961) (857700177479996752680025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G012082P02LogY ^ 2) = (q11EdgeS005G012082P02LogY * q11EdgeS005G012082P02LogY) := pow_two q11EdgeS005G012082P02LogY
  have hBridge39 : (q11EdgeS005G012082P02LogY ^ 2) = N3.frac (30064296537907726799961) (857700177479996752680025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (857700177479996752680025 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (857700177479996752680025 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 857700177479996752680025 - (30064296537907726799961 : Int) * 1) * (857700177479996752680025 : Int) = (827635880942089025880064 : Int) * 1 * 857700177479996752680025 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G012082P02LogY ^ 2)) = N3.frac (827635880942089025880064) (857700177479996752680025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (368706462390640388759834292560045040442844048676427802899179407644441949580480856479696632865298402591020788473490634018490614996284979346516655821533203125 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (857700177479996752680025 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (355782481829829956960953317148438248815113251499115904978548535827465591480079185358534423365384796697784117875245583342725484112229371019998003200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (827635880942089025880064 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (128035912720425220365039733508146846531644167270661090383251244791315112166623547363759388860040387938697744873127174538472466218924947704942966091 : Int) * 857700177479996752680025 * (355782481829829956960953317148438248815113251499115904978548535827465591480079185358534423365384796697784117875245583342725484112229371019998003200000000000 : Int) = (128035912720425220365039733508146846531644167270661090383251244791315112166623547363759388860040387938697744873127174538472466218924947704942966091 : Int) * 368706462390640388759834292560045040442844048676427802899179407644441949580480856479696632865298402591020788473490634018490614996284979346516655821533203125 * (827635880942089025880064 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G012082P02LogY) * q11EdgeS005G012082P02LogP6) / ((1 : Rat) - (q11EdgeS005G012082P02LogY ^ 2))) = N3.frac (128035912720425220365039733508146846531644167270661090383251244791315112166623547363759388860040387938697744873127174538472466218924947704942966091) (355782481829829956960953317148438248815113251499115904978548535827465591480079185358534423365384796697784117875245583342725484112229371019998003200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (355782481829829956960953317148438248815113251499115904978548535827465591480079185358534423365384796697784117875245583342725484112229371019998003200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (177891240914914978480476658574219124407556625749557952489274267913732795740039592679267211682692398348892058937622791671362742056114685509999001600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (128035912720425220365039733508146846531644167270661090383251244791315112166623547363759388860040387938697744873127174538472466218924947704942966091 : Int) * (177891240914914978480476658574219124407556625749557952489274267913732795740039592679267211682692398348892058937622791671362742056114685509999001600000000000 : Int) = (128035912720425220365039733508146846531644167270661090383251244791315112166623547363759388860040387938697744873127174538472466218924947704942966091 : Int) * 1 * 355782481829829956960953317148438248815113251499115904978548535827465591480079185358534423365384796697784117875245583342725484112229371019998003200000000000 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G012082P02LogY) * q11EdgeS005G012082P02LogP6) / ((1 : Rat) - (q11EdgeS005G012082P02LogY ^ 2)))) = N3.frac (128035912720425220365039733508146846531644167270661090383251244791315112166623547363759388860040387938697744873127174538472466218924947704942966091) (177891240914914978480476658574219124407556625749557952489274267913732795740039592679267211682692398348892058937622791671362742056114685509999001600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G012082P02LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G012082P02LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G012082P02LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G012082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((752730448715 : Int) * 549755813888 - (376365224357 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge71 : (q11EdgeS005G012082P02LogUp - q11EdgeS005G012082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (752730448714 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (376365224357 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 549755813888 * (752730448714 : Int) = (1 : Int) * 1099511627776 * (376365224357 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G012082P02LogUp - q11EdgeS005G012082P02LogDown) / q11EdgeS005G012082P02LogDown) = N3.frac (1) (752730448714) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (33100608288892920963108440208919644903015501782476096465612552820845480103281570587206973026048293746228743622013475085288914697265625 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (177891240914914978480476658574219124407556625749557952489274267913732795740039592679267211682692398348892058937622791671362742056114685509999001600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (2739525110089690668599340542042974515876372036543192468334823725871485054396609727260715059913462934572937707639390991738986227664166156853984624640000000000 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-12542290228547485534681971814272843863115002472091890792973241633971361211716349180394651604466564702109067787382349328168578071823784 : Int) * 177891240914914978480476658574219124407556625749557952489274267913732795740039592679267211682692398348892058937622791671362742056114685509999001600000000000 - (128035912720425220365039733508146846531644167270661090383251244791315112166623547363759388860040387938697744873127174538472466218924947704942966091 : Int) * 33100608288892920963108440208919644903015501782476096465612552820845480103281570587206973026048293746228743622013475085288914697265625) * (2739525110089690668599340542042974515876372036543192468334823725871485054396609727260715059913462934572937707639390991738986227664166156853984624640000000000 : Int) = (-1038044944205278385494661412012357747218653837980061144034219521836293296998394372519127853132052666261462617169190620661865419376594110395056207913334342019 : Int) * 33100608288892920963108440208919644903015501782476096465612552820845480103281570587206973026048293746228743622013475085288914697265625 * 177891240914914978480476658574219124407556625749557952489274267913732795740039592679267211682692398348892058937622791671362742056114685509999001600000000000 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G012082P02LogY * q11EdgeS005G012082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G012082P02LogY) * q11EdgeS005G012082P02LogP6) / ((1 : Rat) - (q11EdgeS005G012082P02LogY ^ 2))))) = N3.frac (-1038044944205278385494661412012357747218653837980061144034219521836293296998394372519127853132052666261462617169190620661865419376594110395056207913334342019) (2739525110089690668599340542042974515876372036543192468334823725871485054396609727260715059913462934572937707639390991738986227664166156853984624640000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G012082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2739525110089690668599340542042974515876372036543192468334823725871485054396609727260715059913462934572937707639390991738986227664166156853984624640000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (133765874516098177177702174904442115033025978346835569742911314739818606171709459338902102534837057352194224005829638268505186897664363127635968000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-1038044944205278385494661412012357747218653837980061144034219521836293296998394372519127853132052666261462617169190620661865419376594110395056207913334342019 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 2739525110089690668599340542042974515876372036543192468334823725871485054396609727260715059913462934572937707639390991738986227664166156853984624640000000000) * (133765874516098177177702174904442115033025978346835569742911314739818606171709459338902102534837057352194224005829638268505186897664363127635968000000000000000000000 : Int) = (42033650484695531442485296123783048002408424335163602661664412954850901211329284582695636005726967037314909928716901056553791695038563595265333509870329546601826281 : Int) * 2739525110089690668599340542042974515876372036543192468334823725871485054396609727260715059913462934572937707639390991738986227664166156853984624640000000000 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G012082P02LogY * q11EdgeS005G012082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G012082P02LogY) * q11EdgeS005G012082P02LogP6) / ((1 : Rat) - (q11EdgeS005G012082P02LogY ^ 2))))) + ((q11EdgeS005G012082P02LogK : Rat) * L2.lo)) = N3.frac (42033650484695531442485296123783048002408424335163602661664412954850901211329284582695636005726967037314909928716901056553791695038563595265333509870329546601826281) (133765874516098177177702174904442115033025978346835569742911314739818606171709459338902102534837057352194224005829638268505186897664363127635968000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (33100608288892920963108440208919644903015501782476096465612552820845480103281570587206973026048293746228743622013475085288914697265625 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (177891240914914978480476658574219124407556625749557952489274267913732795740039592679267211682692398348892058937622791671362742056114685509999001600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (13697625550448453342996702710214872579381860182715962341674118629357425271983048636303575299567314672864688538196954958694931138320830784269923123200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-12542290228547485534681971814272843863115002472091890792973241633971361211716349180394651604466564702109067787382349328168578071823784 : Int) * 177891240914914978480476658574219124407556625749557952489274267913732795740039592679267211682692398348892058937622791671362742056114685509999001600000000000 + (128035912720425220365039733508146846531644167270661090383251244791315112166623547363759388860040387938697744873127174538472466218924947704942966091 : Int) * 33100608288892920963108440208919644903015501782476096465612552820845480103281570587206973026048293746228743622013475085288914697265625) * (13697625550448453342996702710214872579381860182715962341674118629357425271983048636303575299567314672864688538196954958694931138320830784269923123200000000000 : Int) = (-5190224701308861368527823123845669775838654824027103960489289690160774787129444588935612971641317446861093343286500392847742217958210754260839093005454932081 : Int) * 33100608288892920963108440208919644903015501782476096465612552820845480103281570587206973026048293746228743622013475085288914697265625 * 177891240914914978480476658574219124407556625749557952489274267913732795740039592679267211682692398348892058937622791671362742056114685509999001600000000000 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G012082P02LogY * q11EdgeS005G012082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G012082P02LogY) * q11EdgeS005G012082P02LogP6) / ((1 : Rat) - (q11EdgeS005G012082P02LogY ^ 2))))) = N3.frac (-5190224701308861368527823123845669775838654824027103960489289690160774787129444588935612971641317446861093343286500392847742217958210754260839093005454932081) (13697625550448453342996702710214872579381860182715962341674118629357425271983048636303575299567314672864688538196954958694931138320830784269923123200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (13697625550448453342996702710214872579381860182715962341674118629357425271983048636303575299567314672864688538196954958694931138320830784269923123200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (752730448714 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (13697625550448453342996702710214872579381860182715962341674118629357425271983048636303575299567314672864688538196954958694931138320830784269923123200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-5190224701308861368527823123845669775838654824027103960489289690160774787129444588935612971641317446861093343286500392847742217958210754260839093005454932081 : Int) * 752730448714 + (1 : Int) * 13697625550448453342996702710214872579381860182715962341674118629357425271983048636303575299567314672864688538196954958694931138320830784269923123200000000000) * (13697625550448453342996702710214872579381860182715962341674118629357425271983048636303575299567314672864688538196954958694931138320830784269923123200000000000 : Int) = (-5190224701290664116677774917051114438469198019886254722481383829012416757948951291769147301503516555324449301333648709367202510929394536745819624205454932081 : Int) * 13697625550448453342996702710214872579381860182715962341674118629357425271983048636303575299567314672864688538196954958694931138320830784269923123200000000000 * 752730448714 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G012082P02LogY * q11EdgeS005G012082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G012082P02LogY) * q11EdgeS005G012082P02LogP6) / ((1 : Rat) - (q11EdgeS005G012082P02LogY ^ 2))))) + ((q11EdgeS005G012082P02LogUp - q11EdgeS005G012082P02LogDown) / q11EdgeS005G012082P02LogDown)) = N3.frac (-5190224701290664116677774917051114438469198019886254722481383829012416757948951291769147301503516555324449301333648709367202510929394536745819624205454932081) (13697625550448453342996702710214872579381860182715962341674118629357425271983048636303575299567314672864688538196954958694931138320830784269923123200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G012082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (13697625550448453342996702710214872579381860182715962341674118629357425271983048636303575299567314672864688538196954958694931138320830784269923123200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (133765874516098177177702174904442115033025978346835569742911314739818606171709459338902102534837057352194224005829638268505186897664363127635968000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-5190224701290664116677774917051114438469198019886254722481383829012416757948951291769147301503516555324449301333648709367202510929394536745819624205454932081 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 13697625550448453342996702710214872579381860182715962341674118629357425271983048636303575299567314672864688538196954958694931138320830784269923123200000000000) * (133765874516098177177702174904442115033025978346835569742911314739818606171709459338902102534837057352194224005829638268505186897664363127635968000000000000000000000 : Int) = (42033650677427248344919180582387762367321196529736511551011050067661113021726693659412915199366906730861466176879710710997046328747284007259047831154876507522430999 : Int) * 13697625550448453342996702710214872579381860182715962341674118629357425271983048636303575299567314672864688538196954958694931138320830784269923123200000000000 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G012082P02LogY * q11EdgeS005G012082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G012082P02LogY) * q11EdgeS005G012082P02LogP6) / ((1 : Rat) - (q11EdgeS005G012082P02LogY ^ 2))))) + ((q11EdgeS005G012082P02LogUp - q11EdgeS005G012082P02LogDown) / q11EdgeS005G012082P02LogDown)) + ((q11EdgeS005G012082P02LogK : Rat) * L2.hi)) = N3.frac (42033650677427248344919180582387762367321196529736511551011050067661113021726693659412915199366906730861466176879710710997046328747284007259047831154876507522430999) (133765874516098177177702174904442115033025978346835569742911314739818606171709459338902102534837057352194224005829638268505186897664363127635968000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (133765874516098177177702174904442115033025978346835569742911314739818606171709459338902102534837057352194224005829638268505186897664363127635968000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (345502824490 : Int) * 133765874516098177177702174904442115033025978346835569742911314739818606171709459338902102534837057352194224005829638268505186897664363127635968000000000000000000000 ≤ (42033650484695531442485296123783048002408424335163602661664412954850901211329284582695636005726967037314909928716901056553791695038563595265333509870329546601826281 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (42033650484695531442485296123783048002408424335163602661664412954850901211329284582695636005726967037314909928716901056553791695038563595265333509870329546601826281 : Int) * 1099511627776 < ((345502824490 : Int)+1) * 133765874516098177177702174904442115033025978346835569742911314739818606171709459338902102534837057352194224005829638268505186897664363127635968000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G012082P02LogY * q11EdgeS005G012082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G012082P02LogY) * q11EdgeS005G012082P02LogP6) / ((1 : Rat) - (q11EdgeS005G012082P02LogY ^ 2))))) + ((q11EdgeS005G012082P02LogK : Rat) * L2.lo))) = N3.frac (345502824490) 1099511627776 := root129_rdn_cert (345502824490 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (133765874516098177177702174904442115033025978346835569742911314739818606171709459338902102534837057352194224005829638268505186897664363127635968000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((345502826076 : Int)-1) * 133765874516098177177702174904442115033025978346835569742911314739818606171709459338902102534837057352194224005829638268505186897664363127635968000000000000000000000 < (42033650677427248344919180582387762367321196529736511551011050067661113021726693659412915199366906730861466176879710710997046328747284007259047831154876507522430999 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (42033650677427248344919180582387762367321196529736511551011050067661113021726693659412915199366906730861466176879710710997046328747284007259047831154876507522430999 : Int) * 1099511627776 ≤ (345502826076 : Int) * 133765874516098177177702174904442115033025978346835569742911314739818606171709459338902102534837057352194224005829638268505186897664363127635968000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G012082P02LogY * q11EdgeS005G012082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G012082P02LogY) * q11EdgeS005G012082P02LogP6) / ((1 : Rat) - (q11EdgeS005G012082P02LogY ^ 2))))) + ((q11EdgeS005G012082P02LogUp - q11EdgeS005G012082P02LogDown) / q11EdgeS005G012082P02LogDown)) + ((q11EdgeS005G012082P02LogK : Rat) * L2.hi))) = N3.frac (345502826076) 1099511627776 := root129_rup_cert (345502826076 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G012082P02LogPositive.lo = N3.frac (172751412245) (549755813888) := by simp only [q11EdgeS005G012082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G012082P02LogPositive.hi = N3.frac (86375706519) (274877906944) := by simp only [q11EdgeS005G012082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (345502824490 : Int) * 549755813888 = (172751412245 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G012082P02LogY * q11EdgeS005G012082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G012082P02LogY) * q11EdgeS005G012082P02LogP6) / ((1 : Rat) - (q11EdgeS005G012082P02LogY ^ 2))))) + ((q11EdgeS005G012082P02LogK : Rat) * L2.lo))) = q11EdgeS005G012082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (345502826076 : Int) * 274877906944 = (86375706519 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G012082P02LogY * q11EdgeS005G012082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G012082P02LogY) * q11EdgeS005G012082P02LogP6) / ((1 : Rat) - (q11EdgeS005G012082P02LogY ^ 2))))) + ((q11EdgeS005G012082P02LogUp - q11EdgeS005G012082P02LogDown) / q11EdgeS005G012082P02LogDown)) + ((q11EdgeS005G012082P02LogK : Rat) * L2.hi))) = q11EdgeS005G012082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G012082P02LogValue : QI := ⟨((172751412245 : Rat) / 549755813888), ((86375706519 : Rat) / 274877906944)⟩
theorem q11EdgeS005G012082P02LogValue_exact : logI q11EdgeS005G012082P02LogArgument = q11EdgeS005G012082P02LogValue := by
  refine q11LogI082_exact q11EdgeS005G012082P02LogArgument q11EdgeS005G012082P02LogK q11EdgeS005G012082P02LogPositive q11EdgeS005G012082P02LogValue q11EdgeS005G012082P02LogK_exact q11EdgeS005G012082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G012082P02LogArgument = N3.frac (877082046923669312597553015587094728617721) (640575860026164198494969842909218025000000) := by simp only [q11EdgeS005G012082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (640575860026164198494969842909218025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 640575860026164198494969842909218025000000 < (877082046923669312597553015587094728617721 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G012082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G012082P02LogPositive.lo = N3.frac (172751412245) (549755813888) := by simp only [q11EdgeS005G012082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G012082P02LogPositive.hi = N3.frac (86375706519) (274877906944) := by simp only [q11EdgeS005G012082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G012082P02LogValue.lo = N3.frac (172751412245) (549755813888) := by simp only [q11EdgeS005G012082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G012082P02LogValue.hi = N3.frac (86375706519) (274877906944) := by simp only [q11EdgeS005G012082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (172751412245 : Int) * 549755813888 = (172751412245 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G012082P02LogPositive.lo = q11EdgeS005G012082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (86375706519 : Int) * 274877906944 = (86375706519 : Int) * 274877906944 := by decide +kernel
  have hBridge20 : q11EdgeS005G012082P02LogPositive.hi = q11EdgeS005G012082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G012082P02AtanMagnitude : Rat := ((278543537498804587061 : Rat) / 894145147412500000000)
def q11EdgeS005G012082P02AtanReduced : Rat := ((278543537498804587061 : Rat) / 894145147412500000000)
def q11EdgeS005G012082P02AtanRatio : Rat := ((220029002582718348244 : Rat) / 3855124127148804587061)
def q11EdgeS005G012082P02AtanDown : Rat := ((15688499177 : Rat) / 274877906944)
def q11EdgeS005G012082P02AtanUp : Rat := ((62753996709 : Rat) / 1099511627776)
def q11EdgeS005G012082P02AtanIndex : Nat := 1
theorem q11EdgeS005G012082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G012082P02AtanArgument = q11EdgeS005G012082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS005G012082P02AtanArgument = N3.frac (278543537498804587061) (894145147412500000000) := by simp only [q11EdgeS005G012082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (894145147412500000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 894145147412500000000 ≤ (278543537498804587061 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G012082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G012082P02AtanMagnitude = N3.frac (278543537498804587061) (894145147412500000000) := by simp only [q11EdgeS005G012082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (278543537498804587061 : Int) * 894145147412500000000 = (278543537498804587061 : Int) * 894145147412500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G012082P02AtanArgument = q11EdgeS005G012082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G012082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS005G012082P02AtanMagnitude = q11EdgeS005G012082P02AtanReduced := by
  have hBridge1 : q11EdgeS005G012082P02AtanMagnitude = N3.frac (278543537498804587061) (894145147412500000000) := by simp only [q11EdgeS005G012082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (894145147412500000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (278543537498804587061 : Int) * 1 ≤ (1 : Int) * 894145147412500000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G012082P02AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G012082P02AtanReduced = N3.frac (278543537498804587061) (894145147412500000000) := by simp only [q11EdgeS005G012082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (278543537498804587061 : Int) * 894145147412500000000 = (278543537498804587061 : Int) * 894145147412500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G012082P02AtanMagnitude = q11EdgeS005G012082P02AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G012082P02AtanIndex_exact : atIdx q11EdgeS005G012082P02AtanReduced = q11EdgeS005G012082P02AtanIndex := by
  have hBridge1 : q11EdgeS005G012082P02AtanReduced = N3.frac (278543537498804587061) (894145147412500000000) := by simp only [q11EdgeS005G012082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (894145147412500000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 894145147412500000000 ≤ (278543537498804587061 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G012082P02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (894145147412500000000 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (278543537498804587061 : Int) * 8 < (3 : Int) * 894145147412500000000 := by decide +kernel
  have hBridge25 : q11EdgeS005G012082P02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G012082P02AtanIndex]
theorem q11EdgeS005G012082P02AtanRatio_exact : (q11EdgeS005G012082P02AtanReduced - (q11EdgeS005G012082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS005G012082P02AtanReduced * ((q11EdgeS005G012082P02AtanIndex : Rat) / 4)) = q11EdgeS005G012082P02AtanRatio := by
  have hBridge1 : q11EdgeS005G012082P02AtanReduced = N3.frac (278543537498804587061) (894145147412500000000) := by simp only [q11EdgeS005G012082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G012082P02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G012082P02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G012082P02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G012082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((278543537498804587061 : Int) * 4 - (1 : Int) * 894145147412500000000) * (894145147412500000000 : Int) = (55007250645679587061 : Int) * 894145147412500000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G012082P02AtanReduced - ((q11EdgeS005G012082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (55007250645679587061) (894145147412500000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3576580589650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (278543537498804587061 : Int) * (1 : Int) * (3576580589650000000000 : Int) = (278543537498804587061 : Int) * 894145147412500000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G012082P02AtanReduced * ((q11EdgeS005G012082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (278543537498804587061) (3576580589650000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (3576580589650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3576580589650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 3576580589650000000000 + (278543537498804587061 : Int) * 1) * (3576580589650000000000 : Int) = (3855124127148804587061 : Int) * 1 * 3576580589650000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G012082P02AtanReduced * ((q11EdgeS005G012082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (3855124127148804587061) (3576580589650000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (3576580589650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3855124127148804587061 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3855124127148804587061 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (55007250645679587061 : Int) * 3576580589650000000000 * (3855124127148804587061 : Int) = (220029002582718348244 : Int) * 894145147412500000000 * (3855124127148804587061 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G012082P02AtanReduced - ((q11EdgeS005G012082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G012082P02AtanReduced * ((q11EdgeS005G012082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (220029002582718348244) (3855124127148804587061) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G012082P02AtanRatio = N3.frac (220029002582718348244) (3855124127148804587061) := by simp only [q11EdgeS005G012082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (3855124127148804587061 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (3855124127148804587061 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (220029002582718348244 : Int) * 3855124127148804587061 = (220029002582718348244 : Int) * 3855124127148804587061 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G012082P02AtanReduced - ((q11EdgeS005G012082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G012082P02AtanReduced * ((q11EdgeS005G012082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G012082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G012082P02AtanDown_exact : rdn q11EdgeS005G012082P02AtanRatio = q11EdgeS005G012082P02AtanDown := by
  have hBridge1 : q11EdgeS005G012082P02AtanRatio = N3.frac (220029002582718348244) (3855124127148804587061) := by simp only [q11EdgeS005G012082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (3855124127148804587061 : Nat) := by decide +kernel
  have hInt3 : (62753996708 : Int) * 3855124127148804587061 ≤ (220029002582718348244 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (220029002582718348244 : Int) * 1099511627776 < ((62753996708 : Int)+1) * 3855124127148804587061 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G012082P02AtanRatio) = N3.frac (62753996708) 1099511627776 := root129_rdn_cert (62753996708 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G012082P02AtanDown = N3.frac (15688499177) (274877906944) := by simp only [q11EdgeS005G012082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (62753996708 : Int) * 274877906944 = (15688499177 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G012082P02AtanRatio) = q11EdgeS005G012082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G012082P02AtanUp_exact : rup q11EdgeS005G012082P02AtanRatio = q11EdgeS005G012082P02AtanUp := by
  have hBridge1 : q11EdgeS005G012082P02AtanRatio = N3.frac (220029002582718348244) (3855124127148804587061) := by simp only [q11EdgeS005G012082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (3855124127148804587061 : Nat) := by decide +kernel
  have hInt3 : ((62753996709 : Int)-1) * 3855124127148804587061 < (220029002582718348244 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (220029002582718348244 : Int) * 1099511627776 ≤ (62753996709 : Int) * 3855124127148804587061 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G012082P02AtanRatio) = N3.frac (62753996709) 1099511627776 := root129_rup_cert (62753996709 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G012082P02AtanUp = N3.frac (62753996709) (1099511627776) := by simp only [q11EdgeS005G012082P02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (62753996709 : Int) * 1099511627776 = (62753996709 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G012082P02AtanRatio) = q11EdgeS005G012082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G012082P02AtanH0 : Rat := ((8523749649133859264648335548435456650371537465477743252300896774006195667387834434182016280296932326230058029260382293 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS005G012082P02AtanH1 : Rat := ((37571019795966147144761832195442917385069886815618816108622108664734760708099553995876476635643 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS005G012082P02AtanH2 : Rat := ((298238097820492893181758739525407501523189825117397715613428238548713653 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS005G012082P02AtanH3 : Rat := ((563761935210944717336101820990333966187926323999 : Rat) / (693 * 2 ^ 152))
def q11EdgeS005G012082P02AtanH4 : Rat := ((828921339927216990514535 : Rat) / (99 * 2 ^ 76))
def q11EdgeS005G012082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G012082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G012082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G012082P02AtanP1 : Rat := ((246129006426729677329 : Rat) / (1 * 2 ^ 76))
def q11EdgeS005G012082P02AtanP2 : Rat := ((60579487804609138805473227461312456574241 : Rat) / (1 * 2 ^ 152))
def q11EdgeS005G012082P02AtanP3 : Rat := ((14910369143188634836324101236088901245750188959220186663082289 : Rat) / (1 * 2 ^ 228))
def q11EdgeS005G012082P02AtanP4 : Rat := ((3669874342668787376090588072966525040190802611402163345627709281974988421544726081 : Rat) / (1 * 2 ^ 304))
def q11EdgeS005G012082P02AtanP5 : Rat := ((903262525672016318187552222073551497267133435305638685466158272361741101914917499833097478286820717649 : Rat) / (1 * 2 ^ 380))
def q11EdgeS005G012082P02AtanP6 : Rat := ((222319107986151784534679052337051242741954850635010832013694674958306051357833219990715096947274864399093615449629985479521 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS005G012082P02AtanH6_exact : hsum (-q11EdgeS005G012082P02AtanDown ^ 2) 6 0 = q11EdgeS005G012082P02AtanH6 := by
  have hBridge1 : q11EdgeS005G012082P02AtanDown = N3.frac (15688499177) (274877906944) := by simp only [q11EdgeS005G012082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15688499177 : Int) * (15688499177 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (246129006426729677329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G012082P02AtanDown * q11EdgeS005G012082P02AtanDown) = N3.frac (246129006426729677329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P02AtanDown ^ 2) = (q11EdgeS005G012082P02AtanDown * q11EdgeS005G012082P02AtanDown) := pow_two q11EdgeS005G012082P02AtanDown
  have hBridge8 : (q11EdgeS005G012082P02AtanDown ^ 2) = N3.frac (246129006426729677329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082P02AtanDown ^ 2)) = N3.frac (-246129006426729677329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (246129006426729677329) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082P02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G012082P02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G012082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G012082P02AtanH5_exact : hsum (-q11EdgeS005G012082P02AtanDown ^ 2) 5 1 = q11EdgeS005G012082P02AtanH5 := by
  have hBridge1 : q11EdgeS005G012082P02AtanDown = N3.frac (15688499177) (274877906944) := by simp only [q11EdgeS005G012082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15688499177 : Int) * (15688499177 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (246129006426729677329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G012082P02AtanDown * q11EdgeS005G012082P02AtanDown) = N3.frac (246129006426729677329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P02AtanDown ^ 2) = (q11EdgeS005G012082P02AtanDown * q11EdgeS005G012082P02AtanDown) := pow_two q11EdgeS005G012082P02AtanDown
  have hBridge8 : (q11EdgeS005G012082P02AtanDown ^ 2) = N3.frac (246129006426729677329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082P02AtanDown ^ 2)) = N3.frac (-246129006426729677329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (246129006426729677329) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082P02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G012082P02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G012082P02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G012082P02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-246129006426729677329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G012082P02AtanDown ^ 2)) * q11EdgeS005G012082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G012082P02AtanDown ^ 2)) * q11EdgeS005G012082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G012082P02AtanDown ^ 2)) * q11EdgeS005G012082P02AtanH6)) = q11EdgeS005G012082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G012082P02AtanDown ^ 2) 5 0 q11EdgeS005G012082P02AtanH6 q11EdgeS005G012082P02AtanH5 q11EdgeS005G012082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d5c9d4f3240a1c70 : q11EdgeS005G012082P02AtanH4 = N3.frac (828921339927216990514535) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G012082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P02AtanH4_exact : hsum (-q11EdgeS005G012082P02AtanDown ^ 2) 4 2 = q11EdgeS005G012082P02AtanH4 := by
  have hBridge1 : q11EdgeS005G012082P02AtanDown = N3.frac (15688499177) (274877906944) := by simp only [q11EdgeS005G012082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15688499177 : Int) * (15688499177 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (246129006426729677329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G012082P02AtanDown * q11EdgeS005G012082P02AtanDown) = N3.frac (246129006426729677329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P02AtanDown ^ 2) = (q11EdgeS005G012082P02AtanDown * q11EdgeS005G012082P02AtanDown) := pow_two q11EdgeS005G012082P02AtanDown
  have hBridge8 : (q11EdgeS005G012082P02AtanDown ^ 2) = N3.frac (246129006426729677329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082P02AtanDown ^ 2)) = N3.frac (-246129006426729677329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (246129006426729677329) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082P02AtanH4 = N3.frac (828921339927216990514535) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_d5c9d4f3240a1c70
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G012082P02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G012082P02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-246129006426729677329 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-246129006426729677329 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G012082P02AtanDown ^ 2)) * q11EdgeS005G012082P02AtanH5) = N3.frac (-246129006426729677329) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-246129006426729677329 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (828921339927216990514535 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G012082P02AtanDown ^ 2)) * q11EdgeS005G012082P02AtanH5)) = N3.frac (828921339927216990514535) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (828921339927216990514535 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (828921339927216990514535 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G012082P02AtanDown ^ 2)) * q11EdgeS005G012082P02AtanH5)) = q11EdgeS005G012082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G012082P02AtanDown ^ 2) 4 1 q11EdgeS005G012082P02AtanH5 q11EdgeS005G012082P02AtanH4 q11EdgeS005G012082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_03199cba7d0c205d : q11EdgeS005G012082P02AtanH3 = N3.frac (563761935210944717336101820990333966187926323999) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G012082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P02AtanH3_exact : hsum (-q11EdgeS005G012082P02AtanDown ^ 2) 3 3 = q11EdgeS005G012082P02AtanH3 := by
  have hBridge1 : q11EdgeS005G012082P02AtanDown = N3.frac (15688499177) (274877906944) := by simp only [q11EdgeS005G012082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15688499177 : Int) * (15688499177 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (246129006426729677329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G012082P02AtanDown * q11EdgeS005G012082P02AtanDown) = N3.frac (246129006426729677329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P02AtanDown ^ 2) = (q11EdgeS005G012082P02AtanDown * q11EdgeS005G012082P02AtanDown) := pow_two q11EdgeS005G012082P02AtanDown
  have hBridge8 : (q11EdgeS005G012082P02AtanDown ^ 2) = N3.frac (246129006426729677329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082P02AtanDown ^ 2)) = N3.frac (-246129006426729677329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (246129006426729677329) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082P02AtanH3 = N3.frac (563761935210944717336101820990333966187926323999) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_03199cba7d0c205d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G012082P02AtanH4 = N3.frac (828921339927216990514535) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_d5c9d4f3240a1c70
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-246129006426729677329 : Int) * (828921339927216990514535 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-204021585802199366139917558809443974234477015 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G012082P02AtanDown ^ 2)) * q11EdgeS005G012082P02AtanH4) = N3.frac (-204021585802199366139917558809443974234477015) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-204021585802199366139917558809443974234477015 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (563761935210944717336101820990333966187926323999 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G012082P02AtanDown ^ 2)) * q11EdgeS005G012082P02AtanH4)) = N3.frac (563761935210944717336101820990333966187926323999) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (563761935210944717336101820990333966187926323999 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (563761935210944717336101820990333966187926323999 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G012082P02AtanDown ^ 2)) * q11EdgeS005G012082P02AtanH4)) = q11EdgeS005G012082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G012082P02AtanDown ^ 2) 3 2 q11EdgeS005G012082P02AtanH4 q11EdgeS005G012082P02AtanH3 q11EdgeS005G012082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_92ecb278d235a018 : q11EdgeS005G012082P02AtanH2 = N3.frac (298238097820492893181758739525407501523189825117397715613428238548713653) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G012082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P02AtanH2_exact : hsum (-q11EdgeS005G012082P02AtanDown ^ 2) 2 4 = q11EdgeS005G012082P02AtanH2 := by
  have hBridge1 : q11EdgeS005G012082P02AtanDown = N3.frac (15688499177) (274877906944) := by simp only [q11EdgeS005G012082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15688499177 : Int) * (15688499177 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (246129006426729677329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G012082P02AtanDown * q11EdgeS005G012082P02AtanDown) = N3.frac (246129006426729677329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P02AtanDown ^ 2) = (q11EdgeS005G012082P02AtanDown * q11EdgeS005G012082P02AtanDown) := pow_two q11EdgeS005G012082P02AtanDown
  have hBridge8 : (q11EdgeS005G012082P02AtanDown ^ 2) = N3.frac (246129006426729677329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082P02AtanDown ^ 2)) = N3.frac (-246129006426729677329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (246129006426729677329) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082P02AtanH2 = N3.frac (298238097820492893181758739525407501523189825117397715613428238548713653) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_92ecb278d235a018
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G012082P02AtanH3 = N3.frac (563761935210944717336101820990333966187926323999) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_03199cba7d0c205d
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-246129006426729677329 : Int) * (563761935210944717336101820990333966187926323999 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-138758164974680172301824751893232677219766447946430411409718378918671 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G012082P02AtanDown ^ 2)) * q11EdgeS005G012082P02AtanH3) = N3.frac (-138758164974680172301824751893232677219766447946430411409718378918671) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-138758164974680172301824751893232677219766447946430411409718378918671 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298238097820492893181758739525407501523189825117397715613428238548713653 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G012082P02AtanDown ^ 2)) * q11EdgeS005G012082P02AtanH3)) = N3.frac (298238097820492893181758739525407501523189825117397715613428238548713653) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298238097820492893181758739525407501523189825117397715613428238548713653 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298238097820492893181758739525407501523189825117397715613428238548713653 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G012082P02AtanDown ^ 2)) * q11EdgeS005G012082P02AtanH3)) = q11EdgeS005G012082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G012082P02AtanDown ^ 2) 2 3 q11EdgeS005G012082P02AtanH3 q11EdgeS005G012082P02AtanH2 q11EdgeS005G012082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_94cf9fa0dbf7e1d1 : q11EdgeS005G012082P02AtanH1 = N3.frac (37571019795966147144761832195442917385069886815618816108622108664734760708099553995876476635643) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G012082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P02AtanH1_exact : hsum (-q11EdgeS005G012082P02AtanDown ^ 2) 1 5 = q11EdgeS005G012082P02AtanH1 := by
  have hBridge1 : q11EdgeS005G012082P02AtanDown = N3.frac (15688499177) (274877906944) := by simp only [q11EdgeS005G012082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15688499177 : Int) * (15688499177 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (246129006426729677329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G012082P02AtanDown * q11EdgeS005G012082P02AtanDown) = N3.frac (246129006426729677329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P02AtanDown ^ 2) = (q11EdgeS005G012082P02AtanDown * q11EdgeS005G012082P02AtanDown) := pow_two q11EdgeS005G012082P02AtanDown
  have hBridge8 : (q11EdgeS005G012082P02AtanDown ^ 2) = N3.frac (246129006426729677329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082P02AtanDown ^ 2)) = N3.frac (-246129006426729677329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (246129006426729677329) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082P02AtanH1 = N3.frac (37571019795966147144761832195442917385069886815618816108622108664734760708099553995876476635643) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_94cf9fa0dbf7e1d1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G012082P02AtanH2 = N3.frac (298238097820492893181758739525407501523189825117397715613428238548713653) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_92ecb278d235a018
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-246129006426729677329 : Int) * (298238097820492893181758739525407501523189825117397715613428238548713653 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-73405046695155729479044126362391031161249099327685803133766839334205711526908334392706872837 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G012082P02AtanDown ^ 2)) * q11EdgeS005G012082P02AtanH2) = N3.frac (-73405046695155729479044126362391031161249099327685803133766839334205711526908334392706872837) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-73405046695155729479044126362391031161249099327685803133766839334205711526908334392706872837 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37571019795966147144761832195442917385069886815618816108622108664734760708099553995876476635643 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G012082P02AtanDown ^ 2)) * q11EdgeS005G012082P02AtanH2)) = N3.frac (37571019795966147144761832195442917385069886815618816108622108664734760708099553995876476635643) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37571019795966147144761832195442917385069886815618816108622108664734760708099553995876476635643 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37571019795966147144761832195442917385069886815618816108622108664734760708099553995876476635643 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G012082P02AtanDown ^ 2)) * q11EdgeS005G012082P02AtanH2)) = q11EdgeS005G012082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G012082P02AtanDown ^ 2) 1 4 q11EdgeS005G012082P02AtanH2 q11EdgeS005G012082P02AtanH1 q11EdgeS005G012082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0dfa133728ff450a : q11EdgeS005G012082P02AtanH0 = N3.frac (8523749649133859264648335548435456650371537465477743252300896774006195667387834434182016280296932326230058029260382293) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G012082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P02AtanH0_exact : hsum (-q11EdgeS005G012082P02AtanDown ^ 2) 0 6 = q11EdgeS005G012082P02AtanH0 := by
  have hBridge1 : q11EdgeS005G012082P02AtanDown = N3.frac (15688499177) (274877906944) := by simp only [q11EdgeS005G012082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15688499177 : Int) * (15688499177 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (246129006426729677329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G012082P02AtanDown * q11EdgeS005G012082P02AtanDown) = N3.frac (246129006426729677329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P02AtanDown ^ 2) = (q11EdgeS005G012082P02AtanDown * q11EdgeS005G012082P02AtanDown) := pow_two q11EdgeS005G012082P02AtanDown
  have hBridge8 : (q11EdgeS005G012082P02AtanDown ^ 2) = N3.frac (246129006426729677329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082P02AtanDown ^ 2)) = N3.frac (-246129006426729677329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (246129006426729677329) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082P02AtanH0 = N3.frac (8523749649133859264648335548435456650371537465477743252300896774006195667387834434182016280296932326230058029260382293) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_0dfa133728ff450a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G012082P02AtanH1 = N3.frac (37571019795966147144761832195442917385069886815618816108622108664734760708099553995876476635643) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_94cf9fa0dbf7e1d1
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-246129006426729677329 : Int) * (37571019795966147144761832195442917385069886815618816108622108664734760708099553995876476635643 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-9247317772820139760844073251894714291043570282430041726655516350768453752030238852385755526582217232127344890437547 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G012082P02AtanDown ^ 2)) * q11EdgeS005G012082P02AtanH1) = N3.frac (-9247317772820139760844073251894714291043570282430041726655516350768453752030238852385755526582217232127344890437547) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-9247317772820139760844073251894714291043570282430041726655516350768453752030238852385755526582217232127344890437547 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8523749649133859264648335548435456650371537465477743252300896774006195667387834434182016280296932326230058029260382293 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G012082P02AtanDown ^ 2)) * q11EdgeS005G012082P02AtanH1)) = N3.frac (8523749649133859264648335548435456650371537465477743252300896774006195667387834434182016280296932326230058029260382293) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8523749649133859264648335548435456650371537465477743252300896774006195667387834434182016280296932326230058029260382293 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8523749649133859264648335548435456650371537465477743252300896774006195667387834434182016280296932326230058029260382293 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G012082P02AtanDown ^ 2)) * q11EdgeS005G012082P02AtanH1)) = q11EdgeS005G012082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G012082P02AtanDown ^ 2) 0 5 q11EdgeS005G012082P02AtanH1 q11EdgeS005G012082P02AtanH0 q11EdgeS005G012082P02AtanH1_exact hBridge33
theorem q11EdgeS005G012082P02AtanP0_exact : (q11EdgeS005G012082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G012082P02AtanP0 := by
  have hBridge1 : q11EdgeS005G012082P02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G012082P02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G012082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f6d522369bb30294 : q11EdgeS005G012082P02AtanP1 = N3.frac (246129006426729677329) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G012082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P02AtanP1_exact : (q11EdgeS005G012082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G012082P02AtanP1 := by
  have hBridge1 : q11EdgeS005G012082P02AtanP1 = N3.frac (246129006426729677329) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_f6d522369bb30294
  have hBridge2 : q11EdgeS005G012082P02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G012082P02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082P02AtanDown = N3.frac (15688499177) (274877906944) := by simp only [q11EdgeS005G012082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15688499177 : Int) * (15688499177 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (246129006426729677329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G012082P02AtanDown * q11EdgeS005G012082P02AtanDown) = N3.frac (246129006426729677329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P02AtanDown ^ 2) = (q11EdgeS005G012082P02AtanDown * q11EdgeS005G012082P02AtanDown) := pow_two q11EdgeS005G012082P02AtanDown
  have hBridge10 : (q11EdgeS005G012082P02AtanDown ^ 2) = N3.frac (246129006426729677329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (246129006426729677329 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (246129006426729677329 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G012082P02AtanP0 * (q11EdgeS005G012082P02AtanDown ^ 2)) = N3.frac (246129006426729677329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (246129006426729677329 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (246129006426729677329 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G012082P02AtanP0 * (q11EdgeS005G012082P02AtanDown ^ 2)) = q11EdgeS005G012082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P02AtanDown ^ 2) 0 q11EdgeS005G012082P02AtanP0 q11EdgeS005G012082P02AtanP1 q11EdgeS005G012082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a4adba92b46bf189 : q11EdgeS005G012082P02AtanP2 = N3.frac (60579487804609138805473227461312456574241) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G012082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P02AtanP2_exact : (q11EdgeS005G012082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G012082P02AtanP2 := by
  have hBridge1 : q11EdgeS005G012082P02AtanP2 = N3.frac (60579487804609138805473227461312456574241) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_a4adba92b46bf189
  have hBridge2 : q11EdgeS005G012082P02AtanP1 = N3.frac (246129006426729677329) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_f6d522369bb30294
  have hBridge3 : q11EdgeS005G012082P02AtanDown = N3.frac (15688499177) (274877906944) := by simp only [q11EdgeS005G012082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15688499177 : Int) * (15688499177 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (246129006426729677329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G012082P02AtanDown * q11EdgeS005G012082P02AtanDown) = N3.frac (246129006426729677329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P02AtanDown ^ 2) = (q11EdgeS005G012082P02AtanDown * q11EdgeS005G012082P02AtanDown) := pow_two q11EdgeS005G012082P02AtanDown
  have hBridge10 : (q11EdgeS005G012082P02AtanDown ^ 2) = N3.frac (246129006426729677329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (246129006426729677329 : Int) * (246129006426729677329 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (60579487804609138805473227461312456574241 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G012082P02AtanP1 * (q11EdgeS005G012082P02AtanDown ^ 2)) = N3.frac (60579487804609138805473227461312456574241) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (60579487804609138805473227461312456574241 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (60579487804609138805473227461312456574241 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G012082P02AtanP1 * (q11EdgeS005G012082P02AtanDown ^ 2)) = q11EdgeS005G012082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P02AtanDown ^ 2) 1 q11EdgeS005G012082P02AtanP1 q11EdgeS005G012082P02AtanP2 q11EdgeS005G012082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b9f7b0ce85f5f48e : q11EdgeS005G012082P02AtanP3 = N3.frac (14910369143188634836324101236088901245750188959220186663082289) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G012082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P02AtanP3_exact : (q11EdgeS005G012082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G012082P02AtanP3 := by
  have hBridge1 : q11EdgeS005G012082P02AtanP3 = N3.frac (14910369143188634836324101236088901245750188959220186663082289) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_b9f7b0ce85f5f48e
  have hBridge2 : q11EdgeS005G012082P02AtanP2 = N3.frac (60579487804609138805473227461312456574241) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_a4adba92b46bf189
  have hBridge3 : q11EdgeS005G012082P02AtanDown = N3.frac (15688499177) (274877906944) := by simp only [q11EdgeS005G012082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15688499177 : Int) * (15688499177 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (246129006426729677329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G012082P02AtanDown * q11EdgeS005G012082P02AtanDown) = N3.frac (246129006426729677329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P02AtanDown ^ 2) = (q11EdgeS005G012082P02AtanDown * q11EdgeS005G012082P02AtanDown) := pow_two q11EdgeS005G012082P02AtanDown
  have hBridge10 : (q11EdgeS005G012082P02AtanDown ^ 2) = N3.frac (246129006426729677329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (60579487804609138805473227461312456574241 : Int) * (246129006426729677329 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (14910369143188634836324101236088901245750188959220186663082289 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G012082P02AtanP2 * (q11EdgeS005G012082P02AtanDown ^ 2)) = N3.frac (14910369143188634836324101236088901245750188959220186663082289) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14910369143188634836324101236088901245750188959220186663082289 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (14910369143188634836324101236088901245750188959220186663082289 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G012082P02AtanP2 * (q11EdgeS005G012082P02AtanDown ^ 2)) = q11EdgeS005G012082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P02AtanDown ^ 2) 2 q11EdgeS005G012082P02AtanP2 q11EdgeS005G012082P02AtanP3 q11EdgeS005G012082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f30e19207b26addc : q11EdgeS005G012082P02AtanP4 = N3.frac (3669874342668787376090588072966525040190802611402163345627709281974988421544726081) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G012082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P02AtanP4_exact : (q11EdgeS005G012082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G012082P02AtanP4 := by
  have hBridge1 : q11EdgeS005G012082P02AtanP4 = N3.frac (3669874342668787376090588072966525040190802611402163345627709281974988421544726081) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_f30e19207b26addc
  have hBridge2 : q11EdgeS005G012082P02AtanP3 = N3.frac (14910369143188634836324101236088901245750188959220186663082289) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_b9f7b0ce85f5f48e
  have hBridge3 : q11EdgeS005G012082P02AtanDown = N3.frac (15688499177) (274877906944) := by simp only [q11EdgeS005G012082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15688499177 : Int) * (15688499177 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (246129006426729677329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G012082P02AtanDown * q11EdgeS005G012082P02AtanDown) = N3.frac (246129006426729677329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P02AtanDown ^ 2) = (q11EdgeS005G012082P02AtanDown * q11EdgeS005G012082P02AtanDown) := pow_two q11EdgeS005G012082P02AtanDown
  have hBridge10 : (q11EdgeS005G012082P02AtanDown ^ 2) = N3.frac (246129006426729677329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14910369143188634836324101236088901245750188959220186663082289 : Int) * (246129006426729677329 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (3669874342668787376090588072966525040190802611402163345627709281974988421544726081 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G012082P02AtanP3 * (q11EdgeS005G012082P02AtanDown ^ 2)) = N3.frac (3669874342668787376090588072966525040190802611402163345627709281974988421544726081) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3669874342668787376090588072966525040190802611402163345627709281974988421544726081 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (3669874342668787376090588072966525040190802611402163345627709281974988421544726081 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G012082P02AtanP3 * (q11EdgeS005G012082P02AtanDown ^ 2)) = q11EdgeS005G012082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P02AtanDown ^ 2) 3 q11EdgeS005G012082P02AtanP3 q11EdgeS005G012082P02AtanP4 q11EdgeS005G012082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7ba01ea43eee90b0 : q11EdgeS005G012082P02AtanP5 = N3.frac (903262525672016318187552222073551497267133435305638685466158272361741101914917499833097478286820717649) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G012082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P02AtanP5_exact : (q11EdgeS005G012082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G012082P02AtanP5 := by
  have hBridge1 : q11EdgeS005G012082P02AtanP5 = N3.frac (903262525672016318187552222073551497267133435305638685466158272361741101914917499833097478286820717649) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_7ba01ea43eee90b0
  have hBridge2 : q11EdgeS005G012082P02AtanP4 = N3.frac (3669874342668787376090588072966525040190802611402163345627709281974988421544726081) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_f30e19207b26addc
  have hBridge3 : q11EdgeS005G012082P02AtanDown = N3.frac (15688499177) (274877906944) := by simp only [q11EdgeS005G012082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15688499177 : Int) * (15688499177 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (246129006426729677329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G012082P02AtanDown * q11EdgeS005G012082P02AtanDown) = N3.frac (246129006426729677329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P02AtanDown ^ 2) = (q11EdgeS005G012082P02AtanDown * q11EdgeS005G012082P02AtanDown) := pow_two q11EdgeS005G012082P02AtanDown
  have hBridge10 : (q11EdgeS005G012082P02AtanDown ^ 2) = N3.frac (246129006426729677329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3669874342668787376090588072966525040190802611402163345627709281974988421544726081 : Int) * (246129006426729677329 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (903262525672016318187552222073551497267133435305638685466158272361741101914917499833097478286820717649 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G012082P02AtanP4 * (q11EdgeS005G012082P02AtanDown ^ 2)) = N3.frac (903262525672016318187552222073551497267133435305638685466158272361741101914917499833097478286820717649) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (903262525672016318187552222073551497267133435305638685466158272361741101914917499833097478286820717649 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (903262525672016318187552222073551497267133435305638685466158272361741101914917499833097478286820717649 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G012082P02AtanP4 * (q11EdgeS005G012082P02AtanDown ^ 2)) = q11EdgeS005G012082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P02AtanDown ^ 2) 4 q11EdgeS005G012082P02AtanP4 q11EdgeS005G012082P02AtanP5 q11EdgeS005G012082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_04681beb004d4c5a : q11EdgeS005G012082P02AtanP6 = N3.frac (222319107986151784534679052337051242741954850635010832013694674958306051357833219990715096947274864399093615449629985479521) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS005G012082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P02AtanP6_exact : (q11EdgeS005G012082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G012082P02AtanP6 := by
  have hBridge1 : q11EdgeS005G012082P02AtanP6 = N3.frac (222319107986151784534679052337051242741954850635010832013694674958306051357833219990715096947274864399093615449629985479521) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_04681beb004d4c5a
  have hBridge2 : q11EdgeS005G012082P02AtanP5 = N3.frac (903262525672016318187552222073551497267133435305638685466158272361741101914917499833097478286820717649) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_7ba01ea43eee90b0
  have hBridge3 : q11EdgeS005G012082P02AtanDown = N3.frac (15688499177) (274877906944) := by simp only [q11EdgeS005G012082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15688499177 : Int) * (15688499177 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (246129006426729677329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G012082P02AtanDown * q11EdgeS005G012082P02AtanDown) = N3.frac (246129006426729677329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P02AtanDown ^ 2) = (q11EdgeS005G012082P02AtanDown * q11EdgeS005G012082P02AtanDown) := pow_two q11EdgeS005G012082P02AtanDown
  have hBridge10 : (q11EdgeS005G012082P02AtanDown ^ 2) = N3.frac (246129006426729677329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (903262525672016318187552222073551497267133435305638685466158272361741101914917499833097478286820717649 : Int) * (246129006426729677329 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (222319107986151784534679052337051242741954850635010832013694674958306051357833219990715096947274864399093615449629985479521 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G012082P02AtanP5 * (q11EdgeS005G012082P02AtanDown ^ 2)) = N3.frac (222319107986151784534679052337051242741954850635010832013694674958306051357833219990715096947274864399093615449629985479521) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (222319107986151784534679052337051242741954850635010832013694674958306051357833219990715096947274864399093615449629985479521 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (222319107986151784534679052337051242741954850635010832013694674958306051357833219990715096947274864399093615449629985479521 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G012082P02AtanP5 * (q11EdgeS005G012082P02AtanDown ^ 2)) = q11EdgeS005G012082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P02AtanDown ^ 2) 5 q11EdgeS005G012082P02AtanP5 q11EdgeS005G012082P02AtanP6 q11EdgeS005G012082P02AtanP5_exact hBridge19
def q11EdgeS005G012082P02AtanSeries : QI := ⟨((10103963188784385853692023443776031268478669556944571285125891559882231942381669631021562969846295825375651588252590819214474194068707767819069692786411 : Rat) / (3465 * 2 ^ 494)), ((10103963188945571468485838667652452820031138750509808190381316603744161551277640078921457983130757798183832755371551135198943143640969108723232114264341 : Rat) / (3465 * 2 ^ 494))⟩
def q11EdgeS005G012082P02AtanShifted : QI := ⟨((5104057128291131072554338093026140456061839527314574483883266876541895383197451444041286623436691263852570414953792136067570065521710212249021886957324107758131475707 : Rat) / (330448150634765625 * 2 ^ 494)), ((5104057128306502930688442063614602872082693989978687564476031093480870738167640356561843502568619291907202149496984486979756058557784727099936768428794859779592555269 : Rat) / (330448150634765625 * 2 ^ 494))⟩
def q11EdgeS005G012082P02AtanPositive : QI := ⟨((5104057128291131072554338093026140456061839527314574483883266876541895383197451444041286623436691263852570414953792136067570065521710212249021886957324107758131475707 : Rat) / (330448150634765625 * 2 ^ 494)), ((5104057128306502930688442063614602872082693989978687564476031093480870738167640356561843502568619291907202149496984486979756058557784727099936768428794859779592555269 : Rat) / (330448150634765625 * 2 ^ 494))⟩
def q11EdgeS005G012082P02AtanValue : QI := ⟨((332042878065 : Rat) / 1099511627776), ((332042878067 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_faae1f6cea0d1ac1 : q11EdgeS005G012082P02AtanSeries.lo = N3.frac (10103963188784385853692023443776031268478669556944571285125891559882231942381669631021562969846295825375651588252590819214474194068707767819069692786411) (((3465 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G012082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8e5c87a7930bf6e3 : q11EdgeS005G012082P02AtanSeries.hi = N3.frac (10103963188945571468485838667652452820031138750509808190381316603744161551277640078921457983130757798183832755371551135198943143640969108723232114264341) (((3465 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G012082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P02AtanSeries_exact : atser q11EdgeS005G012082P02AtanRatio = q11EdgeS005G012082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G012082P02AtanRatio q11EdgeS005G012082P02AtanDown q11EdgeS005G012082P02AtanUp q11EdgeS005G012082P02AtanH0 q11EdgeS005G012082P02AtanP6 q11EdgeS005G012082P02AtanSeries
    q11EdgeS005G012082P02AtanDown_exact q11EdgeS005G012082P02AtanUp_exact q11EdgeS005G012082P02AtanH0_exact q11EdgeS005G012082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G012082P02AtanDown = N3.frac (15688499177) (274877906944) := by simp only [q11EdgeS005G012082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G012082P02AtanUp = N3.frac (62753996709) (1099511627776) := by simp only [q11EdgeS005G012082P02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G012082P02AtanH0 = N3.frac (8523749649133859264648335548435456650371537465477743252300896774006195667387834434182016280296932326230058029260382293) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_0dfa133728ff450a
  have hBridge7 : q11EdgeS005G012082P02AtanP6 = N3.frac (222319107986151784534679052337051242741954850635010832013694674958306051357833219990715096947274864399093615449629985479521) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_04681beb004d4c5a
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 274877906944 ≤ (15688499177 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G012082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (15688499177 : Int) * (8523749649133859264648335548435456650371537465477743252300896774006195667387834434182016280296932326230058029260382293 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (133724839355390589836269237446049505296973042271372240925539922395358155720715006260476823081639024115684960904713749522435872861 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G012082P02AtanDown * q11EdgeS005G012082P02AtanH0) = N3.frac (133724839355390589836269237446049505296973042271372240925539922395358155720715006260476823081639024115684960904713749522435872861) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (15688499177 : Int) * (222319107986151784534679052337051242741954850635010832013694674958306051357833219990715096947274864399093615449629985479521 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (3487853142672116399069393640548968348363985897558525365432934160812666996041486204327593746098796922517966785527474512149987158854217 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G012082P02AtanDown * q11EdgeS005G012082P02AtanP6) = N3.frac (3487853142672116399069393640548968348363985897558525365432934160812666996041486204327593746098796922517966785527474512149987158854217) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (3487853142672116399069393640548968348363985897558525365432934160812666996041486204327593746098796922517966785527474512149987158854217 : Int) * 1 * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (268296395590162799928414895426843719104921992119886566571764166216358999695498938794430288161445917116766675809805731703845166065709 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G012082P02AtanDown * q11EdgeS005G012082P02AtanP6) / (13 : Rat)) = N3.frac (268296395590162799928414895426843719104921992119886566571764166216358999695498938794430288161445917116766675809805731703845166065709) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : ((133724839355390589836269237446049505296973042271372240925539922395358155720715006260476823081639024115684960904713749522435872861 : Int) * ((1 * 2 ^ 494 : Nat) : Int) - (268296395590162799928414895426843719104921992119886566571764166216358999695498938794430288161445917116766675809805731703845166065709 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((3465 * 2 ^ 494 : Nat) : Int) : Int) = (10103963188784385853692023443776031268478669556944571285125891559882231942381669631021562969846295825375651588252590819214474194068707767819069692786411 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((1 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G012082P02AtanDown * q11EdgeS005G012082P02AtanH0) - ((q11EdgeS005G012082P02AtanDown * q11EdgeS005G012082P02AtanP6) / (13 : Rat))) = N3.frac (10103963188784385853692023443776031268478669556944571285125891559882231942381669631021562969846295825375651588252590819214474194068707767819069692786411) (((3465 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt37 : ((133724839355390589836269237446049505296973042271372240925539922395358155720715006260476823081639024115684960904713749522435872861 : Int) * ((1 * 2 ^ 494 : Nat) : Int) + (268296395590162799928414895426843719104921992119886566571764166216358999695498938794430288161445917116766675809805731703845166065709 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((3465 * 2 ^ 494 : Nat) : Int) : Int) = (10103963188784387712986044883604234772393894864971544682235296950696138284707341510389430859653941670777548547072796438407537556022428475466070528149781 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((1 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G012082P02AtanDown * q11EdgeS005G012082P02AtanH0) + ((q11EdgeS005G012082P02AtanDown * q11EdgeS005G012082P02AtanP6) / (13 : Rat))) = N3.frac (10103963188784387712986044883604234772393894864971544682235296950696138284707341510389430859653941670777548547072796438407537556022428475466070528149781) (((3465 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((62753996709 : Int) * 274877906944 - (15688499177 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge43 : (q11EdgeS005G012082P02AtanUp - q11EdgeS005G012082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt47 : ((10103963188784387712986044883604234772393894864971544682235296950696138284707341510389430859653941670777548547072796438407537556022428475466070528149781 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 494 : Nat) : Int)) * (((3465 * 2 ^ 494 : Nat) : Int) : Int) = (10103963188945571468485838667652452820031138750509808190381316603744161551277640078921457983130757798183832755371551135198943143640969108723232114264341 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G012082P02AtanDown * q11EdgeS005G012082P02AtanH0) + ((q11EdgeS005G012082P02AtanDown * q11EdgeS005G012082P02AtanP6) / (13 : Rat))) + (q11EdgeS005G012082P02AtanUp - q11EdgeS005G012082P02AtanDown)) = N3.frac (10103963188945571468485838667652452820031138750509808190381316603744161551277640078921457983130757798183832755371551135198943143640969108723232114264341) (((3465 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G012082P02AtanSeries.lo = N3.frac (10103963188784385853692023443776031268478669556944571285125891559882231942381669631021562969846295825375651588252590819214474194068707767819069692786411) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_faae1f6cea0d1ac1
  have hBridge52 : q11EdgeS005G012082P02AtanSeries.hi = N3.frac (10103963188945571468485838667652452820031138750509808190381316603744161551277640078921457983130757798183832755371551135198943143640969108723232114264341) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8e5c87a7930bf6e3
  have hInt53 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt54 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (10103963188784385853692023443776031268478669556944571285125891559882231942381669631021562969846295825375651588252590819214474194068707767819069692786411 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) = (10103963188784385853692023443776031268478669556944571285125891559882231942381669631021562969846295825375651588252590819214474194068707767819069692786411 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G012082P02AtanDown * q11EdgeS005G012082P02AtanH0) - ((q11EdgeS005G012082P02AtanDown * q11EdgeS005G012082P02AtanP6) / (13 : Rat))) = q11EdgeS005G012082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt58 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (10103963188945571468485838667652452820031138750509808190381316603744161551277640078921457983130757798183832755371551135198943143640969108723232114264341 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) = (10103963188945571468485838667652452820031138750509808190381316603744161551277640078921457983130757798183832755371551135198943143640969108723232114264341 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G012082P02AtanDown * q11EdgeS005G012082P02AtanH0) + ((q11EdgeS005G012082P02AtanDown * q11EdgeS005G012082P02AtanP6) / (13 : Rat))) + (q11EdgeS005G012082P02AtanUp - q11EdgeS005G012082P02AtanDown)) = q11EdgeS005G012082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_11e549f47ddf883e : q11EdgeS005G012082P02AtanShifted.lo = N3.frac (5104057128291131072554338093026140456061839527314574483883266876541895383197451444041286623436691263852570414953792136067570065521710212249021886957324107758131475707) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G012082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_618a49f01f4dbf24 : q11EdgeS005G012082P02AtanShifted.hi = N3.frac (5104057128306502930688442063614602872082693989978687564476031093480870738167640356561843502568619291907202149496984486979756058557784727099936768428794859779592555269) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G012082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P02AtanShifted_exact : atanS q11EdgeS005G012082P02AtanReduced = q11EdgeS005G012082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G012082P02AtanReduced q11EdgeS005G012082P02AtanRatio q11EdgeS005G012082P02AtanIndex q11EdgeS005G012082P02AtanSeries q11EdgeS005G012082P02AtanShifted
    q11EdgeS005G012082P02AtanIndex_exact q11EdgeS005G012082P02AtanRatio_exact q11EdgeS005G012082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G012082P02AtanSeries.lo = N3.frac (10103963188784385853692023443776031268478669556944571285125891559882231942381669631021562969846295825375651588252590819214474194068707767819069692786411) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_faae1f6cea0d1ac1
  have hBridge9 : q11EdgeS005G012082P02AtanSeries.hi = N3.frac (10103963188945571468485838667652452820031138750509808190381316603744161551277640078921457983130757798183832755371551135198943143640969108723232114264341) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8e5c87a7930bf6e3
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt12 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt13 : ((244978663126864154172 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) + (10103963188784385853692023443776031268478669556944571285125891559882231942381669631021562969846295825375651588252590819214474194068707767819069692786411 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) = (5104057128291131072554338093026140456061839527314574483883266876541895383197451444041286623436691263852570414953792136067570065521710212249021886957324107758131475707 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G012082P02AtanSeries.lo) = N3.frac (5104057128291131072554338093026140456061839527314574483883266876541895383197451444041286623436691263852570414953792136067570065521710212249021886957324107758131475707) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt17 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt18 : ((244978663126864154174 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) + (10103963188945571468485838667652452820031138750509808190381316603744161551277640078921457983130757798183832755371551135198943143640969108723232114264341 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) = (5104057128306502930688442063614602872082693989978687564476031093480870738167640356561843502568619291907202149496984486979756058557784727099936768428794859779592555269 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G012082P02AtanSeries.hi) = N3.frac (5104057128306502930688442063614602872082693989978687564476031093480870738167640356561843502568619291907202149496984486979756058557784727099936768428794859779592555269) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G012082P02AtanShifted.lo = N3.frac (5104057128291131072554338093026140456061839527314574483883266876541895383197451444041286623436691263852570414953792136067570065521710212249021886957324107758131475707) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_11e549f47ddf883e
  have hBridge21 : q11EdgeS005G012082P02AtanShifted.hi = N3.frac (5104057128306502930688442063614602872082693989978687564476031093480870738167640356561843502568619291907202149496984486979756058557784727099936768428794859779592555269) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_618a49f01f4dbf24
  have hInt22 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt23 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt24 : (5104057128291131072554338093026140456061839527314574483883266876541895383197451444041286623436691263852570414953792136067570065521710212249021886957324107758131475707 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) = (5104057128291131072554338093026140456061839527314574483883266876541895383197451444041286623436691263852570414953792136067570065521710212249021886957324107758131475707 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G012082P02AtanSeries.lo) = q11EdgeS005G012082P02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt27 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt28 : (5104057128306502930688442063614602872082693989978687564476031093480870738167640356561843502568619291907202149496984486979756058557784727099936768428794859779592555269 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) = (5104057128306502930688442063614602872082693989978687564476031093480870738167640356561843502568619291907202149496984486979756058557784727099936768428794859779592555269 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G012082P02AtanSeries.hi) = q11EdgeS005G012082P02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G012082P02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_b04548af2d9c9971 : q11EdgeS005G012082P02AtanPositive.lo = N3.frac (5104057128291131072554338093026140456061839527314574483883266876541895383197451444041286623436691263852570414953792136067570065521710212249021886957324107758131475707) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G012082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d52040b5e1ca0e51 : q11EdgeS005G012082P02AtanPositive.hi = N3.frac (5104057128306502930688442063614602872082693989978687564476031093480870738167640356561843502568619291907202149496984486979756058557784727099936768428794859779592555269) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G012082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P02AtanPositive_exact : atanP q11EdgeS005G012082P02AtanMagnitude = q11EdgeS005G012082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G012082P02AtanMagnitude q11EdgeS005G012082P02AtanReduced q11EdgeS005G012082P02AtanShifted q11EdgeS005G012082P02AtanPositive
    q11EdgeS005G012082P02AtanReduced_exact q11EdgeS005G012082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G012082P02AtanMagnitude = N3.frac (278543537498804587061) (894145147412500000000) := by simp only [q11EdgeS005G012082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (894145147412500000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (278543537498804587061 : Int) * 1 ≤ (1 : Int) * 894145147412500000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G012082P02AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G012082P02AtanShifted.lo = N3.frac (5104057128291131072554338093026140456061839527314574483883266876541895383197451444041286623436691263852570414953792136067570065521710212249021886957324107758131475707) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_11e549f47ddf883e
  have hBridge10 : q11EdgeS005G012082P02AtanShifted.hi = N3.frac (5104057128306502930688442063614602872082693989978687564476031093480870738167640356561843502568619291907202149496984486979756058557784727099936768428794859779592555269) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_618a49f01f4dbf24
  have hBridge11 : q11EdgeS005G012082P02AtanPositive.lo = N3.frac (5104057128291131072554338093026140456061839527314574483883266876541895383197451444041286623436691263852570414953792136067570065521710212249021886957324107758131475707) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b04548af2d9c9971
  have hBridge12 : q11EdgeS005G012082P02AtanPositive.hi = N3.frac (5104057128306502930688442063614602872082693989978687564476031093480870738167640356561843502568619291907202149496984486979756058557784727099936768428794859779592555269) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d52040b5e1ca0e51
  have hInt13 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt14 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt15 : (5104057128291131072554338093026140456061839527314574483883266876541895383197451444041286623436691263852570414953792136067570065521710212249021886957324107758131475707 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) = (5104057128291131072554338093026140456061839527314574483883266876541895383197451444041286623436691263852570414953792136067570065521710212249021886957324107758131475707 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G012082P02AtanShifted.lo = q11EdgeS005G012082P02AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt18 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt19 : (5104057128306502930688442063614602872082693989978687564476031093480870738167640356561843502568619291907202149496984486979756058557784727099936768428794859779592555269 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) = (5104057128306502930688442063614602872082693989978687564476031093480870738167640356561843502568619291907202149496984486979756058557784727099936768428794859779592555269 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G012082P02AtanShifted.hi = q11EdgeS005G012082P02AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G012082P02AtanValue_exact : atanI q11EdgeS005G012082P02AtanArgument = q11EdgeS005G012082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G012082P02AtanArgument q11EdgeS005G012082P02AtanMagnitude q11EdgeS005G012082P02AtanPositive q11EdgeS005G012082P02AtanValue
    q11EdgeS005G012082P02AtanMagnitude_exact q11EdgeS005G012082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G012082P02AtanArgument = N3.frac (278543537498804587061) (894145147412500000000) := by simp only [q11EdgeS005G012082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (894145147412500000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 894145147412500000000 ≤ (278543537498804587061 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G012082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G012082P02AtanPositive.lo = N3.frac (5104057128291131072554338093026140456061839527314574483883266876541895383197451444041286623436691263852570414953792136067570065521710212249021886957324107758131475707) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b04548af2d9c9971
  have hBridge10 : q11EdgeS005G012082P02AtanPositive.hi = N3.frac (5104057128306502930688442063614602872082693989978687564476031093480870738167640356561843502568619291907202149496984486979756058557784727099936768428794859779592555269) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d52040b5e1ca0e51
  have hInt11 : 0 < ((330448150634765625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt12 : (332042878065 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) ≤ (5104057128291131072554338093026140456061839527314574483883266876541895383197451444041286623436691263852570414953792136067570065521710212249021886957324107758131475707 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7676623425893190093667010882468316684341442563844015892286049258578142401418271420809236549600477315191868920600699169862031659862383945866892926349968954824570437632 rfl
  have hInt13 : (5104057128291131072554338093026140456061839527314574483883266876541895383197451444041286623436691263852570414953792136067570065521710212249021886957324107758131475707 : Int) * 1099511627776 < ((332042878065 : Int)+1) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9224718334801986596547417869458747767875577067928054479162355218143596778285615881873358211516709684915631573673791374407854645963762786299193729650031045175429562367 rfl
  have hBridge14 : (rdn q11EdgeS005G012082P02AtanPositive.lo) = N3.frac (332042878065) 1099511627776 := root129_rdn_cert (332042878065 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((330448150634765625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt16 : ((332042878067 : Int)-1) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) < (5104057128306502930688442063614602872082693989978687564476031093480870738167640356561843502568619291907202149496984486979756058557784727099936768428794859779592555269 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7676818424168416204397721774628643238337213713956004654776429382676226381419145354467313768109223418896117957256028263153435466995144503219714930241483029869435551743 rfl
  have hInt17 : (5104057128306502930688442063614602872082693989978687564476031093480870738167640356561843502568619291907202149496984486979756058557784727099936768428794859779592555269 : Int) * 1099511627776 ≤ (332042878067 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9224523336526760485816706977298421213879805917816065716671975094045512798284741948215280993007963581211382537018462281116450838831002228946371725758516970130564448256 rfl
  have hBridge18 : (rup q11EdgeS005G012082P02AtanPositive.hi) = N3.frac (332042878067) 1099511627776 := root129_rup_cert (332042878067 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G012082P02AtanValue.lo = N3.frac (332042878065) (1099511627776) := by simp only [q11EdgeS005G012082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G012082P02AtanValue.hi = N3.frac (332042878067) (1099511627776) := by simp only [q11EdgeS005G012082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (332042878065 : Int) * 1099511627776 = (332042878065 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G012082P02AtanPositive.lo) = q11EdgeS005G012082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (332042878067 : Int) * 1099511627776 = (332042878067 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G012082P02AtanPositive.hi) = q11EdgeS005G012082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G012082P02 : EV := ⟨⟨((24208773215 : Rat) / 549755813888), ((24208773355 : Rat) / 549755813888)⟩, ⟨((172751412245 : Rat) / 1099511627776), ((86375706519 : Rat) / 549755813888)⟩, ⟨((332042878065 : Rat) / 1099511627776), ((332042878067 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G012082P02AtU_exact : edge q11EdgeS005G012082P02U q11EdgeS005G012082Y = q11EdgeS005G012082P02 := by
  refine q11Edge082_exact q11EdgeS005G012082P02U q11EdgeS005G012082Y q11EdgeS005G012082P02LogArgument q11EdgeS005G012082P02AtanArgument q11EdgeS005G012082P02LogValue q11EdgeS005G012082P02AtanValue q11EdgeS005G012082P02
    q11EdgeS005G012082P02LogArgument_exact q11EdgeS005G012082P02AtanArgument_exact q11EdgeS005G012082P02LogValue_exact q11EdgeS005G012082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G012082P02U = N3.frac (278543537498804587061) (800359831592118445000) := by simp only [q11EdgeS005G012082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 800359831592118445000 ≤ (278543537498804587061 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G012082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (160071966318423689 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 160071966318423689 ≤ (178829029482500000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G012082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G012082P02LogValue.lo = N3.frac (172751412245) (549755813888) := by simp only [q11EdgeS005G012082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G012082P02LogValue.hi = N3.frac (86375706519) (274877906944) := by simp only [q11EdgeS005G012082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (172751412245 : Int) * (1099511627776 : Int) = (172751412245 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P02LogValue.lo) = N3.frac (172751412245) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (86375706519 : Int) * (549755813888 : Int) = (86375706519 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P02LogValue.hi) = N3.frac (86375706519) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G012082P02AtanValue.lo = N3.frac (332042878065) (1099511627776) := by simp only [q11EdgeS005G012082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G012082P02AtanValue.hi = N3.frac (332042878067) (1099511627776) := by simp only [q11EdgeS005G012082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((172751412245 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-926760215531 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P02LogValue.lo) - (1 : Rat)) = N3.frac (-926760215531) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (880004941240375381154143928320000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (278543537498804587061 : Int) * (-926760215531 : Int) * (880004941240375381154143928320000 : Int) = (-258143068847159319759503813844391 : Int) * 800359831592118445000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G012082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P02LogValue.lo) - (1 : Rat))) = N3.frac (-258143068847159319759503813844391) (880004941240375381154143928320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (160071966318423689 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (5500030882752346132213399552 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (178829029482500000 : Int) * (332042878065 : Int) * (5500030882752346132213399552 : Int) = (1855590800966876173480078125 : Int) * 160071966318423689 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G012082Y * q11EdgeS005G012082P02AtanValue.lo) = N3.frac (1855590800966876173480078125) (5500030882752346132213399552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (880004941240375381154143928320000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (5500030882752346132213399552 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (880004941240375381154143928320000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-258143068847159319759503813844391 : Int) * 5500030882752346132213399552 + (1855590800966876173480078125 : Int) * 880004941240375381154143928320000) * (880004941240375381154143928320000 : Int) = (38751459307540867997308686155609 : Int) * 880004941240375381154143928320000 * 5500030882752346132213399552 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G012082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G012082Y * q11EdgeS005G012082P02AtanValue.lo)) = N3.frac (38751459307540867997308686155609) (880004941240375381154143928320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((86375706519 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-463380107369 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P02LogValue.hi) - (1 : Rat)) = N3.frac (-463380107369) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (440002470620187690577071964160000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (278543537498804587061 : Int) * (-463380107369 : Int) * (440002470620187690577071964160000 : Int) = (-129071534313137147261475888152509 : Int) * 800359831592118445000 * 549755813888 := by decide +kernel
  have hBridge67 : (q11EdgeS005G012082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P02LogValue.hi) - (1 : Rat))) = N3.frac (-129071534313137147261475888152509) (440002470620187690577071964160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (160071966318423689 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (5500030882752346132213399552 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (178829029482500000 : Int) * (332042878067 : Int) * (5500030882752346132213399552 : Int) = (1855590800978052987822734375 : Int) * 160071966318423689 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G012082Y * q11EdgeS005G012082P02AtanValue.hi) = N3.frac (1855590800978052987822734375) (5500030882752346132213399552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (440002470620187690577071964160000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (5500030882752346132213399552 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (440002470620187690577071964160000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-129071534313137147261475888152509 : Int) * 5500030882752346132213399552 + (1855590800978052987822734375 : Int) * 440002470620187690577071964160000) * (440002470620187690577071964160000 : Int) = (19375729765107091764342861847491 : Int) * 440002470620187690577071964160000 * 5500030882752346132213399552 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G012082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G012082Y * q11EdgeS005G012082P02AtanValue.hi)) = N3.frac (19375729765107091764342861847491) (440002470620187690577071964160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (880004941240375381154143928320000 : Nat) := by decide +kernel
  have hInt79 : (48417546430 : Int) * 880004941240375381154143928320000 ≤ (38751459307540867997308686155609 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (38751459307540867997308686155609 : Int) * 1099511627776 < ((48417546430 : Int)+1) * 880004941240375381154143928320000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G012082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G012082Y * q11EdgeS005G012082P02AtanValue.lo))) = N3.frac (48417546430) 1099511627776 := root129_rdn_cert (48417546430 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (440002470620187690577071964160000 : Nat) := by decide +kernel
  have hInt83 : ((48417546710 : Int)-1) * 440002470620187690577071964160000 < (19375729765107091764342861847491 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (19375729765107091764342861847491 : Int) * 1099511627776 ≤ (48417546710 : Int) * 440002470620187690577071964160000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G012082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G012082Y * q11EdgeS005G012082P02AtanValue.hi))) = N3.frac (48417546710) 1099511627776 := root129_rup_cert (48417546710 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G012082P02.g.lo = N3.frac (24208773215) (549755813888) := by simp only [q11EdgeS005G012082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (48417546430 : Int) * 549755813888 = (24208773215 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G012082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G012082Y * q11EdgeS005G012082P02AtanValue.lo))) = q11EdgeS005G012082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G012082P02.g.hi = N3.frac (24208773355) (549755813888) := by simp only [q11EdgeS005G012082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (48417546710 : Int) * 549755813888 = (24208773355 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G012082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G012082Y * q11EdgeS005G012082P02AtanValue.hi))) = q11EdgeS005G012082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G012082P02.l.lo = N3.frac (172751412245) (1099511627776) := by simp only [q11EdgeS005G012082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (172751412245 : Int) * 1099511627776 = (172751412245 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P02LogValue.lo) = q11EdgeS005G012082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G012082P02.l.hi = N3.frac (86375706519) (549755813888) := by simp only [q11EdgeS005G012082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (86375706519 : Int) * 549755813888 = (86375706519 : Int) * 549755813888 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P02LogValue.hi) = q11EdgeS005G012082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G012082P02.a.lo = N3.frac (332042878065) (1099511627776) := by simp only [q11EdgeS005G012082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (332042878065 : Int) * 1099511627776 = (332042878065 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G012082P02AtanValue.lo = q11EdgeS005G012082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G012082P02.a.hi = N3.frac (332042878067) (1099511627776) := by simp only [q11EdgeS005G012082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (332042878067 : Int) * 1099511627776 = (332042878067 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G012082P02AtanValue.hi = q11EdgeS005G012082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G012082P02_exact : edge (q11EdgeS005G012082X - pinnedEdge 2) q11EdgeS005G012082Y = q11EdgeS005G012082P02 := by
  rw [q11EdgeS005G012082P02U_exact]
  exact q11EdgeS005G012082P02AtU_exact

end Li2Lean.P0.Q11Data
end
