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

def q11EdgeS005G012082P06U : Rat := ((-121636378297254635439 : Rat) / 800359831592118445000)
def q11EdgeS005G012082P06LogArgument : Rat := ((814290953166594193930537368173972794722721 : Rat) / 640575860026164198494969842909218025000000)
def q11EdgeS005G012082P06AtanArgument : Rat := ((-121636378297254635439 : Rat) / 894145147412500000000)
theorem q11EdgeS005G012082P06U_exact : q11EdgeS005G012082X - pinnedEdge 6 = q11EdgeS005G012082P06U := by
  have hBridge1 : q11EdgeS005G012082X = N3.frac (678723453294863809561) (800359831592118445000) := by simp only [q11EdgeS005G012082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((678723453294863809561 : Int) * 32 - (32 : Int) * 800359831592118445000) * (800359831592118445000 : Int) = (-121636378297254635439 : Int) * 800359831592118445000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G012082X - pinnedEdge 6) = N3.frac (-121636378297254635439) (800359831592118445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G012082P06U = N3.frac (-121636378297254635439) (800359831592118445000) := by simp only [q11EdgeS005G012082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-121636378297254635439 : Int) * 800359831592118445000 = (-121636378297254635439 : Int) * 800359831592118445000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G012082X - pinnedEdge 6) = q11EdgeS005G012082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G012082P06LogArgument_exact : q11EdgeS005G012082P06U ^ 2 + q11EdgeS005G012082Y ^ 2 = q11EdgeS005G012082P06LogArgument := by
  have hBridge1 : q11EdgeS005G012082P06U = N3.frac (-121636378297254635439) (800359831592118445000) := by simp only [q11EdgeS005G012082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (640575860026164198494969842909218025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-121636378297254635439 : Int) * (-121636378297254635439 : Int) * (640575860026164198494969842909218025000000 : Int) = (14795408525272838485381118173972794722721 : Int) * 800359831592118445000 * 800359831592118445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082P06U * q11EdgeS005G012082P06U) = N3.frac (14795408525272838485381118173972794722721) (640575860026164198494969842909218025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P06U ^ 2) = (q11EdgeS005G012082P06U * q11EdgeS005G012082P06U) := pow_two q11EdgeS005G012082P06U
  have hBridge8 : (q11EdgeS005G012082P06U ^ 2) = N3.frac (14795408525272838485381118173972794722721) (640575860026164198494969842909218025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((14795408525272838485381118173972794722721 : Int) * 25623034401046567939798793716368721 + (31979821785652854217806250000000000 : Int) * 640575860026164198494969842909218025000000) * (640575860026164198494969842909218025000000 : Int) = (814290953166594193930537368173972794722721 : Int) * 640575860026164198494969842909218025000000 * 25623034401046567939798793716368721 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G012082P06U ^ 2) + (q11EdgeS005G012082Y ^ 2)) = N3.frac (814290953166594193930537368173972794722721) (640575860026164198494969842909218025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G012082P06LogArgument = N3.frac (814290953166594193930537368173972794722721) (640575860026164198494969842909218025000000) := by simp only [q11EdgeS005G012082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (640575860026164198494969842909218025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (640575860026164198494969842909218025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (814290953166594193930537368173972794722721 : Int) * 640575860026164198494969842909218025000000 = (814290953166594193930537368173972794722721 : Int) * 640575860026164198494969842909218025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G012082P06U ^ 2) + (q11EdgeS005G012082Y ^ 2)) = q11EdgeS005G012082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G012082P06AtanArgument_exact : q11EdgeS005G012082P06U / q11EdgeS005G012082Y = q11EdgeS005G012082P06AtanArgument := by
  have hBridge1 : q11EdgeS005G012082P06U = N3.frac (-121636378297254635439) (800359831592118445000) := by simp only [q11EdgeS005G012082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082Y = N3.frac (178829029482500000) (160071966318423689) := by simp only [q11EdgeS005G012082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (160071966318423689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (178829029482500000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-121636378297254635439 : Int) * 160071966318423689 * (894145147412500000000 : Int) = (-121636378297254635439 : Int) * 800359831592118445000 * (178829029482500000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082P06U / q11EdgeS005G012082Y) = N3.frac (-121636378297254635439) (894145147412500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G012082P06AtanArgument = N3.frac (-121636378297254635439) (894145147412500000000) := by simp only [q11EdgeS005G012082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-121636378297254635439 : Int) * 894145147412500000000 = (-121636378297254635439 : Int) * 894145147412500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G012082P06U / q11EdgeS005G012082Y) = q11EdgeS005G012082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G012082P06LogK : Int := 0
def q11EdgeS005G012082P06LogDown : Rat := ((1397683595761 : Rat) / 1099511627776)
def q11EdgeS005G012082P06LogUp : Rat := ((698841797881 : Rat) / 549755813888)
def q11EdgeS005G012082P06LogY : Rat := ((298171967985 : Rat) / 2497195223537)
theorem q11EdgeS005G012082P06LogK_exact : logRed q11EdgeS005G012082P06LogArgument = q11EdgeS005G012082P06LogK := by
  have hBridge1 : q11EdgeS005G012082P06LogArgument = N3.frac (814290953166594193930537368173972794722721) (640575860026164198494969842909218025000000) := by simp only [q11EdgeS005G012082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (640575860026164198494969842909218025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (205167961133990641206578321787613395187681 : Int) * 814290953166594193930537368173972794722721 + (-260806603958226267333759193279576792116246 : Int) * 640575860026164198494969842909218025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G012082P06LogArgument.num = (814290953166594193930537368173972794722721 : Int) ∧ q11EdgeS005G012082P06LogArgument.den = (640575860026164198494969842909218025000000 : Nat) := N3.canonical hInt2 (205167961133990641206578321787613395187681) (-260806603958226267333759193279576792116246) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 814290953166594193930537368173972794722721 := by decide +kernel
  have hInt6 : (814290953166594193930537368173972794722721 : Nat) < 2 ^ (139 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 814290953166594193930537368173972794722721 = 139 := N3.log2 hInt5 hInt6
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
  have hInt21 : (814290953166594193930537368173972794722721 : Int) * 1 * (1281151720052328396989939685818436050000000 : Int) = (814290953166594193930537368173972794722721 : Int) * 640575860026164198494969842909218025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G012082P06LogArgument / pow2z (1 : Int)) = N3.frac (814290953166594193930537368173972794722721) (1281151720052328396989939685818436050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (814290953166594193930537368173972794722721 : Int) * 3 ≤ (4 : Int) * 1281151720052328396989939685818436050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G012082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (1281151720052328396989939685818436050000000 : Int) := by decide +kernel
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : (814290953166594193930537368173972794722721 : Int) * 3 < (2 : Int) * 1281151720052328396989939685818436050000000 := by decide +kernel
  have hBridge46 : (q11EdgeS005G012082P06LogArgument / pow2z (1 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 138 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G012082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G012082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 814290953166594193930537368173972794722721 : Int) - (Nat.log2 640575860026164198494969842909218025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS005G012082P06LogArgument 1 he hBridge42 hBridge46
theorem q11EdgeS005G012082P06LogDown_exact : rdn (q11EdgeS005G012082P06LogArgument / pow2z q11EdgeS005G012082P06LogK) = q11EdgeS005G012082P06LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G012082P06LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G012082P06LogK]
  have hBridge8 : pow2z q11EdgeS005G012082P06LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082P06LogArgument = N3.frac (814290953166594193930537368173972794722721) (640575860026164198494969842909218025000000) := by simp only [q11EdgeS005G012082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (640575860026164198494969842909218025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (640575860026164198494969842909218025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (814290953166594193930537368173972794722721 : Int) * 1 * (640575860026164198494969842909218025000000 : Int) = (814290953166594193930537368173972794722721 : Int) * 640575860026164198494969842909218025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082P06LogArgument / pow2z q11EdgeS005G012082P06LogK) = N3.frac (814290953166594193930537368173972794722721) (640575860026164198494969842909218025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (640575860026164198494969842909218025000000 : Nat) := by decide +kernel
  have hInt17 : (1397683595761 : Int) * 640575860026164198494969842909218025000000 ≤ (814290953166594193930537368173972794722721 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (814290953166594193930537368173972794722721 : Int) * 1099511627776 < ((1397683595761 : Int)+1) * 640575860026164198494969842909218025000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G012082P06LogArgument / pow2z q11EdgeS005G012082P06LogK)) = N3.frac (1397683595761) 1099511627776 := root129_rdn_cert (1397683595761 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G012082P06LogDown = N3.frac (1397683595761) (1099511627776) := by simp only [q11EdgeS005G012082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1397683595761 : Int) * 1099511627776 = (1397683595761 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G012082P06LogArgument / pow2z q11EdgeS005G012082P06LogK)) = q11EdgeS005G012082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G012082P06LogUp_exact : rup (q11EdgeS005G012082P06LogArgument / pow2z q11EdgeS005G012082P06LogK) = q11EdgeS005G012082P06LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G012082P06LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G012082P06LogK]
  have hBridge8 : pow2z q11EdgeS005G012082P06LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082P06LogArgument = N3.frac (814290953166594193930537368173972794722721) (640575860026164198494969842909218025000000) := by simp only [q11EdgeS005G012082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (640575860026164198494969842909218025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (640575860026164198494969842909218025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (814290953166594193930537368173972794722721 : Int) * 1 * (640575860026164198494969842909218025000000 : Int) = (814290953166594193930537368173972794722721 : Int) * 640575860026164198494969842909218025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082P06LogArgument / pow2z q11EdgeS005G012082P06LogK) = N3.frac (814290953166594193930537368173972794722721) (640575860026164198494969842909218025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (640575860026164198494969842909218025000000 : Nat) := by decide +kernel
  have hInt17 : ((1397683595762 : Int)-1) * 640575860026164198494969842909218025000000 < (814290953166594193930537368173972794722721 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (814290953166594193930537368173972794722721 : Int) * 1099511627776 ≤ (1397683595762 : Int) * 640575860026164198494969842909218025000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G012082P06LogArgument / pow2z q11EdgeS005G012082P06LogK)) = N3.frac (1397683595762) 1099511627776 := root129_rup_cert (1397683595762 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G012082P06LogUp = N3.frac (698841797881) (549755813888) := by simp only [q11EdgeS005G012082P06LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1397683595762 : Int) * 549755813888 = (698841797881 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G012082P06LogArgument / pow2z q11EdgeS005G012082P06LogK)) = q11EdgeS005G012082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G012082P06LogY_exact : logCoordinate q11EdgeS005G012082P06LogDown = q11EdgeS005G012082P06LogY := by
  have hBridge1 : q11EdgeS005G012082P06LogDown = N3.frac (1397683595761) (1099511627776) := by simp only [q11EdgeS005G012082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1397683595761 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (298171967985 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G012082P06LogDown - (1 : Rat)) = N3.frac (298171967985) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1397683595761 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2497195223537 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G012082P06LogDown + (1 : Rat)) = N3.frac (2497195223537) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2497195223537 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2497195223537 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (298171967985 : Int) * 1099511627776 * (2497195223537 : Int) = (298171967985 : Int) * 1099511627776 * (2497195223537 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G012082P06LogDown - (1 : Rat)) / (q11EdgeS005G012082P06LogDown + (1 : Rat))) = N3.frac (298171967985) (2497195223537) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G012082P06LogDown = ((q11EdgeS005G012082P06LogDown - (1 : Rat)) / (q11EdgeS005G012082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G012082P06LogDown = N3.frac (298171967985) (2497195223537) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G012082P06LogY = N3.frac (298171967985) (2497195223537) := by simp only [q11EdgeS005G012082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2497195223537 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2497195223537 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (298171967985 : Int) * 2497195223537 = (298171967985 : Int) * 2497195223537 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G012082P06LogDown = q11EdgeS005G012082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G012082P06LogH0 : Rat := ((104230403450866702831065003129383739402603575127032734014095193262366011259718976287105755089415833066503607727655927992764164 : Rat) / 103733167872759944923763889672817692421618134450508145008288065386683504829521348009982147080454227814972376525857076478391339)
def q11EdgeS005G012082P06LogH1 : Rat := ((16778372300566559716527727055172651393120203811585242899585687306559753885925018521075195409364635371 : Rat) / 49903833042866153338687825814331333012102005243661487851838863111085465949142461002929811025528511393)
def q11EdgeS005G012082P06LogH2 : Rat := ((2694989490988517165749145078549478712811950820593762947492723902505042494624 : Rat) / 13337599211088920746570010205585032182459489259327796863665704572127719737495)
def q11EdgeS005G012082P06LogH3 : Rat := ((61794451072338377723238599544064950001140264750353 : Rat) / 427762458798310041198016695489169256896168478717771)
def q11EdgeS005G012082P06LogH4 : Rat := ((69395982531444512171336084 : Rat) / 617362414461144732480246531)
def q11EdgeS005G012082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G012082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G012082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G012082P06LogP1 : Rat := ((88906522492047864960225 : Rat) / 6235983984456007398790369)
def q11EdgeS005G012082P06LogP2 : Rat := ((7904369741629012904389647586815817340832050625 : Rat) / 38887496254391821927092426862651750626924407156161)
def q11EdgeS005G012082P06LogP3 : Rat := ((702750026219602406847163214938568609283693045217464948871570811390625 : Rat) / 242501803837980377210363821919727857862899804715050852066649174038685813409)
def q11EdgeS005G012082P06LogP4 : Rat := ((62479061012380308217707770151649934194502933445752318041422383448524360755957983242562890625 : Rat) / 1512237364935337979960237145888828273094000158898832965207238276093498968155832151603933667440257921)
def q11EdgeS005G012082P06LogP5 : Rat := ((5554796043179220720785781231356244948432877121473101276133883278636733836045688877024404206875774926786826650390625 : Rat) / 9430287988432722265796717242983426583783466768228013182571642307880318620865577091816558825495838892270216047805188770762849)
def q11EdgeS005G012082P06LogP6 : Rat := ((493857599351651870291238271741712354421893388139782591619092619001409024956720218342090653220882002602019088520645825893112417246337890625 : Rat) / 58807124864674314406477786792633492245323624614880825828655109572750264017033892310434278167248483574651624009772599748875979955952540491115964201281)
theorem q11EdgeS005G012082P06LogH6_exact : hsum (q11EdgeS005G012082P06LogY ^ 2) 6 0 = q11EdgeS005G012082P06LogH6 := by
  have hBridge1 : q11EdgeS005G012082P06LogY = N3.frac (298171967985) (2497195223537) := by simp only [q11EdgeS005G012082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2497195223537 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2497195223537 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6235983984456007398790369 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (298171967985 : Int) * (298171967985 : Int) * (6235983984456007398790369 : Int) = (88906522492047864960225 : Int) * 2497195223537 * 2497195223537 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082P06LogY * q11EdgeS005G012082P06LogY) = N3.frac (88906522492047864960225) (6235983984456007398790369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P06LogY ^ 2) = (q11EdgeS005G012082P06LogY * q11EdgeS005G012082P06LogY) := pow_two q11EdgeS005G012082P06LogY
  have hBridge8 : (q11EdgeS005G012082P06LogY ^ 2) = N3.frac (88906522492047864960225) (6235983984456007398790369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082P06LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G012082P06LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G012082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G012082P06LogH5_exact : hsum (q11EdgeS005G012082P06LogY ^ 2) 5 1 = q11EdgeS005G012082P06LogH5 := by
  have hBridge1 : q11EdgeS005G012082P06LogY = N3.frac (298171967985) (2497195223537) := by simp only [q11EdgeS005G012082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2497195223537 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2497195223537 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6235983984456007398790369 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (298171967985 : Int) * (298171967985 : Int) * (6235983984456007398790369 : Int) = (88906522492047864960225 : Int) * 2497195223537 * 2497195223537 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082P06LogY * q11EdgeS005G012082P06LogY) = N3.frac (88906522492047864960225) (6235983984456007398790369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P06LogY ^ 2) = (q11EdgeS005G012082P06LogY * q11EdgeS005G012082P06LogY) := pow_two q11EdgeS005G012082P06LogY
  have hBridge8 : (q11EdgeS005G012082P06LogY ^ 2) = N3.frac (88906522492047864960225) (6235983984456007398790369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082P06LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G012082P06LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G012082P06LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G012082P06LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6235983984456007398790369 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (88906522492047864960225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6235983984456007398790369 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G012082P06LogY ^ 2) * q11EdgeS005G012082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G012082P06LogY ^ 2) * q11EdgeS005G012082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G012082P06LogY ^ 2) * q11EdgeS005G012082P06LogH6)) = q11EdgeS005G012082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G012082P06LogY ^ 2) 5 0 q11EdgeS005G012082P06LogH6 q11EdgeS005G012082P06LogH5 q11EdgeS005G012082P06LogH6_exact hBridge32
theorem q11EdgeS005G012082P06LogH4_exact : hsum (q11EdgeS005G012082P06LogY ^ 2) 4 2 = q11EdgeS005G012082P06LogH4 := by
  have hBridge1 : q11EdgeS005G012082P06LogY = N3.frac (298171967985) (2497195223537) := by simp only [q11EdgeS005G012082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2497195223537 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2497195223537 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6235983984456007398790369 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (298171967985 : Int) * (298171967985 : Int) * (6235983984456007398790369 : Int) = (88906522492047864960225 : Int) * 2497195223537 * 2497195223537 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082P06LogY * q11EdgeS005G012082P06LogY) = N3.frac (88906522492047864960225) (6235983984456007398790369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P06LogY ^ 2) = (q11EdgeS005G012082P06LogY * q11EdgeS005G012082P06LogY) := pow_two q11EdgeS005G012082P06LogY
  have hBridge8 : (q11EdgeS005G012082P06LogY ^ 2) = N3.frac (88906522492047864960225) (6235983984456007398790369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082P06LogH4 = N3.frac (69395982531444512171336084) (617362414461144732480246531) := by simp only [q11EdgeS005G012082P06LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G012082P06LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G012082P06LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6235983984456007398790369 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (68595823829016081386694059 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (88906522492047864960225 : Int) * (1 : Int) * (68595823829016081386694059 : Int) = (88906522492047864960225 : Int) * 6235983984456007398790369 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G012082P06LogY ^ 2) * q11EdgeS005G012082P06LogH5) = N3.frac (88906522492047864960225) (68595823829016081386694059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (68595823829016081386694059 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (617362414461144732480246531 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 68595823829016081386694059 + (88906522492047864960225 : Int) * 9) * (617362414461144732480246531 : Int) = (69395982531444512171336084 : Int) * 9 * 68595823829016081386694059 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G012082P06LogY ^ 2) * q11EdgeS005G012082P06LogH5)) = N3.frac (69395982531444512171336084) (617362414461144732480246531) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (617362414461144732480246531 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (617362414461144732480246531 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (69395982531444512171336084 : Int) * 617362414461144732480246531 = (69395982531444512171336084 : Int) * 617362414461144732480246531 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G012082P06LogY ^ 2) * q11EdgeS005G012082P06LogH5)) = q11EdgeS005G012082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G012082P06LogY ^ 2) 4 1 q11EdgeS005G012082P06LogH5 q11EdgeS005G012082P06LogH4 q11EdgeS005G012082P06LogH5_exact hBridge32
theorem q11EdgeS005G012082P06LogH3_exact : hsum (q11EdgeS005G012082P06LogY ^ 2) 3 3 = q11EdgeS005G012082P06LogH3 := by
  have hBridge1 : q11EdgeS005G012082P06LogY = N3.frac (298171967985) (2497195223537) := by simp only [q11EdgeS005G012082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2497195223537 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2497195223537 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6235983984456007398790369 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (298171967985 : Int) * (298171967985 : Int) * (6235983984456007398790369 : Int) = (88906522492047864960225 : Int) * 2497195223537 * 2497195223537 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082P06LogY * q11EdgeS005G012082P06LogY) = N3.frac (88906522492047864960225) (6235983984456007398790369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P06LogY ^ 2) = (q11EdgeS005G012082P06LogY * q11EdgeS005G012082P06LogY) := pow_two q11EdgeS005G012082P06LogY
  have hBridge8 : (q11EdgeS005G012082P06LogY ^ 2) = N3.frac (88906522492047864960225) (6235983984456007398790369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082P06LogH3 = N3.frac (61794451072338377723238599544064950001140264750353) (427762458798310041198016695489169256896168478717771) := by simp only [q11EdgeS005G012082P06LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G012082P06LogH4 = N3.frac (69395982531444512171336084) (617362414461144732480246531) := by simp only [q11EdgeS005G012082P06LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6235983984456007398790369 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (617362414461144732480246531 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (427762458798310041198016695489169256896168478717771 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (88906522492047864960225 : Int) * (69395982531444512171336084 : Int) * (427762458798310041198016695489169256896168478717771 : Int) = (685528386865514694950500188469341873116196362100 : Int) * 6235983984456007398790369 * 617362414461144732480246531 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G012082P06LogY ^ 2) * q11EdgeS005G012082P06LogH4) = N3.frac (685528386865514694950500188469341873116196362100) (427762458798310041198016695489169256896168478717771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (427762458798310041198016695489169256896168478717771 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (427762458798310041198016695489169256896168478717771 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 427762458798310041198016695489169256896168478717771 + (685528386865514694950500188469341873116196362100 : Int) * 7) * (427762458798310041198016695489169256896168478717771 : Int) = (61794451072338377723238599544064950001140264750353 : Int) * 7 * 427762458798310041198016695489169256896168478717771 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G012082P06LogY ^ 2) * q11EdgeS005G012082P06LogH4)) = N3.frac (61794451072338377723238599544064950001140264750353) (427762458798310041198016695489169256896168478717771) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (427762458798310041198016695489169256896168478717771 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (427762458798310041198016695489169256896168478717771 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (61794451072338377723238599544064950001140264750353 : Int) * 427762458798310041198016695489169256896168478717771 = (61794451072338377723238599544064950001140264750353 : Int) * 427762458798310041198016695489169256896168478717771 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G012082P06LogY ^ 2) * q11EdgeS005G012082P06LogH4)) = q11EdgeS005G012082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G012082P06LogY ^ 2) 3 2 q11EdgeS005G012082P06LogH4 q11EdgeS005G012082P06LogH3 q11EdgeS005G012082P06LogH4_exact hBridge32
theorem q11EdgeS005G012082P06LogH2_exact : hsum (q11EdgeS005G012082P06LogY ^ 2) 2 4 = q11EdgeS005G012082P06LogH2 := by
  have hBridge1 : q11EdgeS005G012082P06LogY = N3.frac (298171967985) (2497195223537) := by simp only [q11EdgeS005G012082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2497195223537 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2497195223537 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6235983984456007398790369 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (298171967985 : Int) * (298171967985 : Int) * (6235983984456007398790369 : Int) = (88906522492047864960225 : Int) * 2497195223537 * 2497195223537 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082P06LogY * q11EdgeS005G012082P06LogY) = N3.frac (88906522492047864960225) (6235983984456007398790369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P06LogY ^ 2) = (q11EdgeS005G012082P06LogY * q11EdgeS005G012082P06LogY) := pow_two q11EdgeS005G012082P06LogY
  have hBridge8 : (q11EdgeS005G012082P06LogY ^ 2) = N3.frac (88906522492047864960225) (6235983984456007398790369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082P06LogH2 = N3.frac (2694989490988517165749145078549478712811950820593762947492723902505042494624) (13337599211088920746570010205585032182459489259327796863665704572127719737495) := by simp only [q11EdgeS005G012082P06LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G012082P06LogH3 = N3.frac (61794451072338377723238599544064950001140264750353) (427762458798310041198016695489169256896168478717771) := by simp only [q11EdgeS005G012082P06LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6235983984456007398790369 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (427762458798310041198016695489169256896168478717771 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2667519842217784149314002041117006436491897851865559372733140914425543947499 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (88906522492047864960225 : Int) * (61794451072338377723238599544064950001140264750353 : Int) * (2667519842217784149314002041117006436491897851865559372733140914425543947499 : Int) = (5493929754146603287028607486494455264010593745640714951916597615899709425 : Int) * 6235983984456007398790369 * 427762458798310041198016695489169256896168478717771 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G012082P06LogY ^ 2) * q11EdgeS005G012082P06LogH3) = N3.frac (5493929754146603287028607486494455264010593745640714951916597615899709425) (2667519842217784149314002041117006436491897851865559372733140914425543947499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2667519842217784149314002041117006436491897851865559372733140914425543947499 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (13337599211088920746570010205585032182459489259327796863665704572127719737495 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2667519842217784149314002041117006436491897851865559372733140914425543947499 + (5493929754146603287028607486494455264010593745640714951916597615899709425 : Int) * 5) * (13337599211088920746570010205585032182459489259327796863665704572127719737495 : Int) = (2694989490988517165749145078549478712811950820593762947492723902505042494624 : Int) * 5 * 2667519842217784149314002041117006436491897851865559372733140914425543947499 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G012082P06LogY ^ 2) * q11EdgeS005G012082P06LogH3)) = N3.frac (2694989490988517165749145078549478712811950820593762947492723902505042494624) (13337599211088920746570010205585032182459489259327796863665704572127719737495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13337599211088920746570010205585032182459489259327796863665704572127719737495 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (13337599211088920746570010205585032182459489259327796863665704572127719737495 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2694989490988517165749145078549478712811950820593762947492723902505042494624 : Int) * 13337599211088920746570010205585032182459489259327796863665704572127719737495 = (2694989490988517165749145078549478712811950820593762947492723902505042494624 : Int) * 13337599211088920746570010205585032182459489259327796863665704572127719737495 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G012082P06LogY ^ 2) * q11EdgeS005G012082P06LogH3)) = q11EdgeS005G012082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G012082P06LogY ^ 2) 2 3 q11EdgeS005G012082P06LogH3 q11EdgeS005G012082P06LogH2 q11EdgeS005G012082P06LogH3_exact hBridge32
theorem q11EdgeS005G012082P06LogH1_exact : hsum (q11EdgeS005G012082P06LogY ^ 2) 1 5 = q11EdgeS005G012082P06LogH1 := by
  have hBridge1 : q11EdgeS005G012082P06LogY = N3.frac (298171967985) (2497195223537) := by simp only [q11EdgeS005G012082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2497195223537 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2497195223537 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6235983984456007398790369 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (298171967985 : Int) * (298171967985 : Int) * (6235983984456007398790369 : Int) = (88906522492047864960225 : Int) * 2497195223537 * 2497195223537 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082P06LogY * q11EdgeS005G012082P06LogY) = N3.frac (88906522492047864960225) (6235983984456007398790369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P06LogY ^ 2) = (q11EdgeS005G012082P06LogY * q11EdgeS005G012082P06LogY) := pow_two q11EdgeS005G012082P06LogY
  have hBridge8 : (q11EdgeS005G012082P06LogY ^ 2) = N3.frac (88906522492047864960225) (6235983984456007398790369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082P06LogH1 = N3.frac (16778372300566559716527727055172651393120203811585242899585687306559753885925018521075195409364635371) (49903833042866153338687825814331333012102005243661487851838863111085465949142461002929811025528511393) := by simp only [q11EdgeS005G012082P06LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G012082P06LogH2 = N3.frac (2694989490988517165749145078549478712811950820593762947492723902505042494624) (13337599211088920746570010205585032182459489259327796863665704572127719737495) := by simp only [q11EdgeS005G012082P06LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6235983984456007398790369 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (13337599211088920746570010205585032182459489259327796863665704572127719737495 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (16634611014288717779562608604777111004034001747887162617279621037028488649714153667643270341842837131 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (88906522492047864960225 : Int) * (2694989490988517165749145078549478712811950820593762947492723902505042494624 : Int) * (16634611014288717779562608604777111004034001747887162617279621037028488649714153667643270341842837131 : Int) = (47920428759280645655039483465180129695400687899360094102022089843755078736954951143975022507266080 : Int) * 6235983984456007398790369 * 13337599211088920746570010205585032182459489259327796863665704572127719737495 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G012082P06LogY ^ 2) * q11EdgeS005G012082P06LogH2) = N3.frac (47920428759280645655039483465180129695400687899360094102022089843755078736954951143975022507266080) (16634611014288717779562608604777111004034001747887162617279621037028488649714153667643270341842837131) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (16634611014288717779562608604777111004034001747887162617279621037028488649714153667643270341842837131 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (49903833042866153338687825814331333012102005243661487851838863111085465949142461002929811025528511393 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 16634611014288717779562608604777111004034001747887162617279621037028488649714153667643270341842837131 + (47920428759280645655039483465180129695400687899360094102022089843755078736954951143975022507266080 : Int) * 3) * (49903833042866153338687825814331333012102005243661487851838863111085465949142461002929811025528511393 : Int) = (16778372300566559716527727055172651393120203811585242899585687306559753885925018521075195409364635371 : Int) * 3 * 16634611014288717779562608604777111004034001747887162617279621037028488649714153667643270341842837131 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G012082P06LogY ^ 2) * q11EdgeS005G012082P06LogH2)) = N3.frac (16778372300566559716527727055172651393120203811585242899585687306559753885925018521075195409364635371) (49903833042866153338687825814331333012102005243661487851838863111085465949142461002929811025528511393) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (49903833042866153338687825814331333012102005243661487851838863111085465949142461002929811025528511393 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (49903833042866153338687825814331333012102005243661487851838863111085465949142461002929811025528511393 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (16778372300566559716527727055172651393120203811585242899585687306559753885925018521075195409364635371 : Int) * 49903833042866153338687825814331333012102005243661487851838863111085465949142461002929811025528511393 = (16778372300566559716527727055172651393120203811585242899585687306559753885925018521075195409364635371 : Int) * 49903833042866153338687825814331333012102005243661487851838863111085465949142461002929811025528511393 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G012082P06LogY ^ 2) * q11EdgeS005G012082P06LogH2)) = q11EdgeS005G012082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G012082P06LogY ^ 2) 1 4 q11EdgeS005G012082P06LogH2 q11EdgeS005G012082P06LogH1 q11EdgeS005G012082P06LogH2_exact hBridge32
theorem q11EdgeS005G012082P06LogH0_exact : hsum (q11EdgeS005G012082P06LogY ^ 2) 0 6 = q11EdgeS005G012082P06LogH0 := by
  have hBridge1 : q11EdgeS005G012082P06LogY = N3.frac (298171967985) (2497195223537) := by simp only [q11EdgeS005G012082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2497195223537 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2497195223537 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6235983984456007398790369 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (298171967985 : Int) * (298171967985 : Int) * (6235983984456007398790369 : Int) = (88906522492047864960225 : Int) * 2497195223537 * 2497195223537 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082P06LogY * q11EdgeS005G012082P06LogY) = N3.frac (88906522492047864960225) (6235983984456007398790369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P06LogY ^ 2) = (q11EdgeS005G012082P06LogY * q11EdgeS005G012082P06LogY) := pow_two q11EdgeS005G012082P06LogY
  have hBridge8 : (q11EdgeS005G012082P06LogY ^ 2) = N3.frac (88906522492047864960225) (6235983984456007398790369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082P06LogH0 = N3.frac (104230403450866702831065003129383739402603575127032734014095193262366011259718976287105755089415833066503607727655927992764164) (103733167872759944923763889672817692421618134450508145008288065386683504829521348009982147080454227814972376525857076478391339) := by simp only [q11EdgeS005G012082P06LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G012082P06LogH1 = N3.frac (16778372300566559716527727055172651393120203811585242899585687306559753885925018521075195409364635371) (49903833042866153338687825814331333012102005243661487851838863111085465949142461002929811025528511393) := by simp only [q11EdgeS005G012082P06LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6235983984456007398790369 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (49903833042866153338687825814331333012102005243661487851838863111085465949142461002929811025528511393 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (103733167872759944923763889672817692421618134450508145008288065386683504829521348009982147080454227814972376525857076478391339 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (88906522492047864960225 : Int) * (16778372300566559716527727055172651393120203811585242899585687306559753885925018521075195409364635371 : Int) * (103733167872759944923763889672817692421618134450508145008288065386683504829521348009982147080454227814972376525857076478391339 : Int) = (497235578106757907301113456566046980985440676524589005807127875682506430197628277123608008961605251531231201798851514372825 : Int) * 6235983984456007398790369 * 49903833042866153338687825814331333012102005243661487851838863111085465949142461002929811025528511393 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G012082P06LogY ^ 2) * q11EdgeS005G012082P06LogH1) = N3.frac (497235578106757907301113456566046980985440676524589005807127875682506430197628277123608008961605251531231201798851514372825) (103733167872759944923763889672817692421618134450508145008288065386683504829521348009982147080454227814972376525857076478391339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (103733167872759944923763889672817692421618134450508145008288065386683504829521348009982147080454227814972376525857076478391339 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (103733167872759944923763889672817692421618134450508145008288065386683504829521348009982147080454227814972376525857076478391339 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 103733167872759944923763889672817692421618134450508145008288065386683504829521348009982147080454227814972376525857076478391339 + (497235578106757907301113456566046980985440676524589005807127875682506430197628277123608008961605251531231201798851514372825 : Int) * 1) * (103733167872759944923763889672817692421618134450508145008288065386683504829521348009982147080454227814972376525857076478391339 : Int) = (104230403450866702831065003129383739402603575127032734014095193262366011259718976287105755089415833066503607727655927992764164 : Int) * 1 * 103733167872759944923763889672817692421618134450508145008288065386683504829521348009982147080454227814972376525857076478391339 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G012082P06LogY ^ 2) * q11EdgeS005G012082P06LogH1)) = N3.frac (104230403450866702831065003129383739402603575127032734014095193262366011259718976287105755089415833066503607727655927992764164) (103733167872759944923763889672817692421618134450508145008288065386683504829521348009982147080454227814972376525857076478391339) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (103733167872759944923763889672817692421618134450508145008288065386683504829521348009982147080454227814972376525857076478391339 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (103733167872759944923763889672817692421618134450508145008288065386683504829521348009982147080454227814972376525857076478391339 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (104230403450866702831065003129383739402603575127032734014095193262366011259718976287105755089415833066503607727655927992764164 : Int) * 103733167872759944923763889672817692421618134450508145008288065386683504829521348009982147080454227814972376525857076478391339 = (104230403450866702831065003129383739402603575127032734014095193262366011259718976287105755089415833066503607727655927992764164 : Int) * 103733167872759944923763889672817692421618134450508145008288065386683504829521348009982147080454227814972376525857076478391339 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G012082P06LogY ^ 2) * q11EdgeS005G012082P06LogH1)) = q11EdgeS005G012082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G012082P06LogY ^ 2) 0 5 q11EdgeS005G012082P06LogH1 q11EdgeS005G012082P06LogH0 q11EdgeS005G012082P06LogH1_exact hBridge32
theorem q11EdgeS005G012082P06LogP0_exact : (q11EdgeS005G012082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G012082P06LogP0 := by
  have hBridge1 : q11EdgeS005G012082P06LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G012082P06LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G012082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G012082P06LogP1_exact : (q11EdgeS005G012082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G012082P06LogP1 := by
  have hBridge1 : q11EdgeS005G012082P06LogP1 = N3.frac (88906522492047864960225) (6235983984456007398790369) := by simp only [q11EdgeS005G012082P06LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082P06LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G012082P06LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082P06LogY = N3.frac (298171967985) (2497195223537) := by simp only [q11EdgeS005G012082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2497195223537 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2497195223537 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6235983984456007398790369 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (298171967985 : Int) * (298171967985 : Int) * (6235983984456007398790369 : Int) = (88906522492047864960225 : Int) * 2497195223537 * 2497195223537 := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082P06LogY * q11EdgeS005G012082P06LogY) = N3.frac (88906522492047864960225) (6235983984456007398790369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P06LogY ^ 2) = (q11EdgeS005G012082P06LogY * q11EdgeS005G012082P06LogY) := pow_two q11EdgeS005G012082P06LogY
  have hBridge10 : (q11EdgeS005G012082P06LogY ^ 2) = N3.frac (88906522492047864960225) (6235983984456007398790369) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6235983984456007398790369 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6235983984456007398790369 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (88906522492047864960225 : Int) * (6235983984456007398790369 : Int) = (88906522492047864960225 : Int) * 1 * 6235983984456007398790369 := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082P06LogP0 * (q11EdgeS005G012082P06LogY ^ 2)) = N3.frac (88906522492047864960225) (6235983984456007398790369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6235983984456007398790369 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6235983984456007398790369 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (88906522492047864960225 : Int) * 6235983984456007398790369 = (88906522492047864960225 : Int) * 6235983984456007398790369 := by decide +kernel
  have hBridge19 : (q11EdgeS005G012082P06LogP0 * (q11EdgeS005G012082P06LogY ^ 2)) = q11EdgeS005G012082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P06LogY ^ 2) 0 q11EdgeS005G012082P06LogP0 q11EdgeS005G012082P06LogP1 q11EdgeS005G012082P06LogP0_exact hBridge19
theorem q11EdgeS005G012082P06LogP2_exact : (q11EdgeS005G012082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G012082P06LogP2 := by
  have hBridge1 : q11EdgeS005G012082P06LogP2 = N3.frac (7904369741629012904389647586815817340832050625) (38887496254391821927092426862651750626924407156161) := by simp only [q11EdgeS005G012082P06LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082P06LogP1 = N3.frac (88906522492047864960225) (6235983984456007398790369) := by simp only [q11EdgeS005G012082P06LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082P06LogY = N3.frac (298171967985) (2497195223537) := by simp only [q11EdgeS005G012082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2497195223537 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2497195223537 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6235983984456007398790369 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (298171967985 : Int) * (298171967985 : Int) * (6235983984456007398790369 : Int) = (88906522492047864960225 : Int) * 2497195223537 * 2497195223537 := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082P06LogY * q11EdgeS005G012082P06LogY) = N3.frac (88906522492047864960225) (6235983984456007398790369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P06LogY ^ 2) = (q11EdgeS005G012082P06LogY * q11EdgeS005G012082P06LogY) := pow_two q11EdgeS005G012082P06LogY
  have hBridge10 : (q11EdgeS005G012082P06LogY ^ 2) = N3.frac (88906522492047864960225) (6235983984456007398790369) := hBridge9.trans hBridge8
  have hInt11 : (6235983984456007398790369 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6235983984456007398790369 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (38887496254391821927092426862651750626924407156161 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (88906522492047864960225 : Int) * (88906522492047864960225 : Int) * (38887496254391821927092426862651750626924407156161 : Int) = (7904369741629012904389647586815817340832050625 : Int) * 6235983984456007398790369 * 6235983984456007398790369 := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082P06LogP1 * (q11EdgeS005G012082P06LogY ^ 2)) = N3.frac (7904369741629012904389647586815817340832050625) (38887496254391821927092426862651750626924407156161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (38887496254391821927092426862651750626924407156161 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (38887496254391821927092426862651750626924407156161 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (7904369741629012904389647586815817340832050625 : Int) * 38887496254391821927092426862651750626924407156161 = (7904369741629012904389647586815817340832050625 : Int) * 38887496254391821927092426862651750626924407156161 := by decide +kernel
  have hBridge19 : (q11EdgeS005G012082P06LogP1 * (q11EdgeS005G012082P06LogY ^ 2)) = q11EdgeS005G012082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P06LogY ^ 2) 1 q11EdgeS005G012082P06LogP1 q11EdgeS005G012082P06LogP2 q11EdgeS005G012082P06LogP1_exact hBridge19
theorem q11EdgeS005G012082P06LogP3_exact : (q11EdgeS005G012082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G012082P06LogP3 := by
  have hBridge1 : q11EdgeS005G012082P06LogP3 = N3.frac (702750026219602406847163214938568609283693045217464948871570811390625) (242501803837980377210363821919727857862899804715050852066649174038685813409) := by simp only [q11EdgeS005G012082P06LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082P06LogP2 = N3.frac (7904369741629012904389647586815817340832050625) (38887496254391821927092426862651750626924407156161) := by simp only [q11EdgeS005G012082P06LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082P06LogY = N3.frac (298171967985) (2497195223537) := by simp only [q11EdgeS005G012082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2497195223537 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2497195223537 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6235983984456007398790369 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (298171967985 : Int) * (298171967985 : Int) * (6235983984456007398790369 : Int) = (88906522492047864960225 : Int) * 2497195223537 * 2497195223537 := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082P06LogY * q11EdgeS005G012082P06LogY) = N3.frac (88906522492047864960225) (6235983984456007398790369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P06LogY ^ 2) = (q11EdgeS005G012082P06LogY * q11EdgeS005G012082P06LogY) := pow_two q11EdgeS005G012082P06LogY
  have hBridge10 : (q11EdgeS005G012082P06LogY ^ 2) = N3.frac (88906522492047864960225) (6235983984456007398790369) := hBridge9.trans hBridge8
  have hInt11 : (38887496254391821927092426862651750626924407156161 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6235983984456007398790369 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (242501803837980377210363821919727857862899804715050852066649174038685813409 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7904369741629012904389647586815817340832050625 : Int) * (88906522492047864960225 : Int) * (242501803837980377210363821919727857862899804715050852066649174038685813409 : Int) = (702750026219602406847163214938568609283693045217464948871570811390625 : Int) * 38887496254391821927092426862651750626924407156161 * 6235983984456007398790369 := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082P06LogP2 * (q11EdgeS005G012082P06LogY ^ 2)) = N3.frac (702750026219602406847163214938568609283693045217464948871570811390625) (242501803837980377210363821919727857862899804715050852066649174038685813409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (242501803837980377210363821919727857862899804715050852066649174038685813409 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (242501803837980377210363821919727857862899804715050852066649174038685813409 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (702750026219602406847163214938568609283693045217464948871570811390625 : Int) * 242501803837980377210363821919727857862899804715050852066649174038685813409 = (702750026219602406847163214938568609283693045217464948871570811390625 : Int) * 242501803837980377210363821919727857862899804715050852066649174038685813409 := by decide +kernel
  have hBridge19 : (q11EdgeS005G012082P06LogP2 * (q11EdgeS005G012082P06LogY ^ 2)) = q11EdgeS005G012082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P06LogY ^ 2) 2 q11EdgeS005G012082P06LogP2 q11EdgeS005G012082P06LogP3 q11EdgeS005G012082P06LogP2_exact hBridge19
theorem q11EdgeS005G012082P06LogP4_exact : (q11EdgeS005G012082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G012082P06LogP4 := by
  have hBridge1 : q11EdgeS005G012082P06LogP4 = N3.frac (62479061012380308217707770151649934194502933445752318041422383448524360755957983242562890625) (1512237364935337979960237145888828273094000158898832965207238276093498968155832151603933667440257921) := by simp only [q11EdgeS005G012082P06LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082P06LogP3 = N3.frac (702750026219602406847163214938568609283693045217464948871570811390625) (242501803837980377210363821919727857862899804715050852066649174038685813409) := by simp only [q11EdgeS005G012082P06LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082P06LogY = N3.frac (298171967985) (2497195223537) := by simp only [q11EdgeS005G012082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2497195223537 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2497195223537 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6235983984456007398790369 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (298171967985 : Int) * (298171967985 : Int) * (6235983984456007398790369 : Int) = (88906522492047864960225 : Int) * 2497195223537 * 2497195223537 := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082P06LogY * q11EdgeS005G012082P06LogY) = N3.frac (88906522492047864960225) (6235983984456007398790369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P06LogY ^ 2) = (q11EdgeS005G012082P06LogY * q11EdgeS005G012082P06LogY) := pow_two q11EdgeS005G012082P06LogY
  have hBridge10 : (q11EdgeS005G012082P06LogY ^ 2) = N3.frac (88906522492047864960225) (6235983984456007398790369) := hBridge9.trans hBridge8
  have hInt11 : (242501803837980377210363821919727857862899804715050852066649174038685813409 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6235983984456007398790369 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1512237364935337979960237145888828273094000158898832965207238276093498968155832151603933667440257921 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (702750026219602406847163214938568609283693045217464948871570811390625 : Int) * (88906522492047864960225 : Int) * (1512237364935337979960237145888828273094000158898832965207238276093498968155832151603933667440257921 : Int) = (62479061012380308217707770151649934194502933445752318041422383448524360755957983242562890625 : Int) * 242501803837980377210363821919727857862899804715050852066649174038685813409 * 6235983984456007398790369 := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082P06LogP3 * (q11EdgeS005G012082P06LogY ^ 2)) = N3.frac (62479061012380308217707770151649934194502933445752318041422383448524360755957983242562890625) (1512237364935337979960237145888828273094000158898832965207238276093498968155832151603933667440257921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1512237364935337979960237145888828273094000158898832965207238276093498968155832151603933667440257921 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1512237364935337979960237145888828273094000158898832965207238276093498968155832151603933667440257921 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (62479061012380308217707770151649934194502933445752318041422383448524360755957983242562890625 : Int) * 1512237364935337979960237145888828273094000158898832965207238276093498968155832151603933667440257921 = (62479061012380308217707770151649934194502933445752318041422383448524360755957983242562890625 : Int) * 1512237364935337979960237145888828273094000158898832965207238276093498968155832151603933667440257921 := by decide +kernel
  have hBridge19 : (q11EdgeS005G012082P06LogP3 * (q11EdgeS005G012082P06LogY ^ 2)) = q11EdgeS005G012082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P06LogY ^ 2) 3 q11EdgeS005G012082P06LogP3 q11EdgeS005G012082P06LogP4 q11EdgeS005G012082P06LogP3_exact hBridge19
theorem q11EdgeS005G012082P06LogP5_exact : (q11EdgeS005G012082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G012082P06LogP5 := by
  have hBridge1 : q11EdgeS005G012082P06LogP5 = N3.frac (5554796043179220720785781231356244948432877121473101276133883278636733836045688877024404206875774926786826650390625) (9430287988432722265796717242983426583783466768228013182571642307880318620865577091816558825495838892270216047805188770762849) := by simp only [q11EdgeS005G012082P06LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082P06LogP4 = N3.frac (62479061012380308217707770151649934194502933445752318041422383448524360755957983242562890625) (1512237364935337979960237145888828273094000158898832965207238276093498968155832151603933667440257921) := by simp only [q11EdgeS005G012082P06LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082P06LogY = N3.frac (298171967985) (2497195223537) := by simp only [q11EdgeS005G012082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2497195223537 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2497195223537 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6235983984456007398790369 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (298171967985 : Int) * (298171967985 : Int) * (6235983984456007398790369 : Int) = (88906522492047864960225 : Int) * 2497195223537 * 2497195223537 := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082P06LogY * q11EdgeS005G012082P06LogY) = N3.frac (88906522492047864960225) (6235983984456007398790369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P06LogY ^ 2) = (q11EdgeS005G012082P06LogY * q11EdgeS005G012082P06LogY) := pow_two q11EdgeS005G012082P06LogY
  have hBridge10 : (q11EdgeS005G012082P06LogY ^ 2) = N3.frac (88906522492047864960225) (6235983984456007398790369) := hBridge9.trans hBridge8
  have hInt11 : (1512237364935337979960237145888828273094000158898832965207238276093498968155832151603933667440257921 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6235983984456007398790369 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (9430287988432722265796717242983426583783466768228013182571642307880318620865577091816558825495838892270216047805188770762849 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (62479061012380308217707770151649934194502933445752318041422383448524360755957983242562890625 : Int) * (88906522492047864960225 : Int) * (9430287988432722265796717242983426583783466768228013182571642307880318620865577091816558825495838892270216047805188770762849 : Int) = (5554796043179220720785781231356244948432877121473101276133883278636733836045688877024404206875774926786826650390625 : Int) * 1512237364935337979960237145888828273094000158898832965207238276093498968155832151603933667440257921 * 6235983984456007398790369 := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082P06LogP4 * (q11EdgeS005G012082P06LogY ^ 2)) = N3.frac (5554796043179220720785781231356244948432877121473101276133883278636733836045688877024404206875774926786826650390625) (9430287988432722265796717242983426583783466768228013182571642307880318620865577091816558825495838892270216047805188770762849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9430287988432722265796717242983426583783466768228013182571642307880318620865577091816558825495838892270216047805188770762849 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (9430287988432722265796717242983426583783466768228013182571642307880318620865577091816558825495838892270216047805188770762849 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5554796043179220720785781231356244948432877121473101276133883278636733836045688877024404206875774926786826650390625 : Int) * 9430287988432722265796717242983426583783466768228013182571642307880318620865577091816558825495838892270216047805188770762849 = (5554796043179220720785781231356244948432877121473101276133883278636733836045688877024404206875774926786826650390625 : Int) * 9430287988432722265796717242983426583783466768228013182571642307880318620865577091816558825495838892270216047805188770762849 := by decide +kernel
  have hBridge19 : (q11EdgeS005G012082P06LogP4 * (q11EdgeS005G012082P06LogY ^ 2)) = q11EdgeS005G012082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P06LogY ^ 2) 4 q11EdgeS005G012082P06LogP4 q11EdgeS005G012082P06LogP5 q11EdgeS005G012082P06LogP4_exact hBridge19
theorem q11EdgeS005G012082P06LogP6_exact : (q11EdgeS005G012082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G012082P06LogP6 := by
  have hBridge1 : q11EdgeS005G012082P06LogP6 = N3.frac (493857599351651870291238271741712354421893388139782591619092619001409024956720218342090653220882002602019088520645825893112417246337890625) (58807124864674314406477786792633492245323624614880825828655109572750264017033892310434278167248483574651624009772599748875979955952540491115964201281) := by simp only [q11EdgeS005G012082P06LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082P06LogP5 = N3.frac (5554796043179220720785781231356244948432877121473101276133883278636733836045688877024404206875774926786826650390625) (9430287988432722265796717242983426583783466768228013182571642307880318620865577091816558825495838892270216047805188770762849) := by simp only [q11EdgeS005G012082P06LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082P06LogY = N3.frac (298171967985) (2497195223537) := by simp only [q11EdgeS005G012082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2497195223537 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2497195223537 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6235983984456007398790369 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (298171967985 : Int) * (298171967985 : Int) * (6235983984456007398790369 : Int) = (88906522492047864960225 : Int) * 2497195223537 * 2497195223537 := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082P06LogY * q11EdgeS005G012082P06LogY) = N3.frac (88906522492047864960225) (6235983984456007398790369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P06LogY ^ 2) = (q11EdgeS005G012082P06LogY * q11EdgeS005G012082P06LogY) := pow_two q11EdgeS005G012082P06LogY
  have hBridge10 : (q11EdgeS005G012082P06LogY ^ 2) = N3.frac (88906522492047864960225) (6235983984456007398790369) := hBridge9.trans hBridge8
  have hInt11 : (9430287988432722265796717242983426583783466768228013182571642307880318620865577091816558825495838892270216047805188770762849 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6235983984456007398790369 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (58807124864674314406477786792633492245323624614880825828655109572750264017033892310434278167248483574651624009772599748875979955952540491115964201281 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5554796043179220720785781231356244948432877121473101276133883278636733836045688877024404206875774926786826650390625 : Int) * (88906522492047864960225 : Int) * (58807124864674314406477786792633492245323624614880825828655109572750264017033892310434278167248483574651624009772599748875979955952540491115964201281 : Int) = (493857599351651870291238271741712354421893388139782591619092619001409024956720218342090653220882002602019088520645825893112417246337890625 : Int) * 9430287988432722265796717242983426583783466768228013182571642307880318620865577091816558825495838892270216047805188770762849 * 6235983984456007398790369 := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082P06LogP5 * (q11EdgeS005G012082P06LogY ^ 2)) = N3.frac (493857599351651870291238271741712354421893388139782591619092619001409024956720218342090653220882002602019088520645825893112417246337890625) (58807124864674314406477786792633492245323624614880825828655109572750264017033892310434278167248483574651624009772599748875979955952540491115964201281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (58807124864674314406477786792633492245323624614880825828655109572750264017033892310434278167248483574651624009772599748875979955952540491115964201281 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (58807124864674314406477786792633492245323624614880825828655109572750264017033892310434278167248483574651624009772599748875979955952540491115964201281 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (493857599351651870291238271741712354421893388139782591619092619001409024956720218342090653220882002602019088520645825893112417246337890625 : Int) * 58807124864674314406477786792633492245323624614880825828655109572750264017033892310434278167248483574651624009772599748875979955952540491115964201281 = (493857599351651870291238271741712354421893388139782591619092619001409024956720218342090653220882002602019088520645825893112417246337890625 : Int) * 58807124864674314406477786792633492245323624614880825828655109572750264017033892310434278167248483574651624009772599748875979955952540491115964201281 := by decide +kernel
  have hBridge19 : (q11EdgeS005G012082P06LogP5 * (q11EdgeS005G012082P06LogY ^ 2)) = q11EdgeS005G012082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P06LogY ^ 2) 5 q11EdgeS005G012082P06LogP5 q11EdgeS005G012082P06LogP6 q11EdgeS005G012082P06LogP5_exact hBridge19
def q11EdgeS005G012082P06LogPositive : QI := ⟨((32978502363 : Rat) / 137438953472), ((263828018911 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G012082P06LogPositive_exact : logPos q11EdgeS005G012082P06LogArgument q11EdgeS005G012082P06LogK = q11EdgeS005G012082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G012082P06LogArgument q11EdgeS005G012082P06LogK q11EdgeS005G012082P06LogDown q11EdgeS005G012082P06LogUp q11EdgeS005G012082P06LogY q11EdgeS005G012082P06LogH0 q11EdgeS005G012082P06LogP6 q11EdgeS005G012082P06LogPositive
    q11EdgeS005G012082P06LogDown_exact q11EdgeS005G012082P06LogUp_exact q11EdgeS005G012082P06LogY_exact q11EdgeS005G012082P06LogH0_exact q11EdgeS005G012082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G012082P06LogDown = N3.frac (1397683595761) (1099511627776) := by simp only [q11EdgeS005G012082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G012082P06LogUp = N3.frac (698841797881) (549755813888) := by simp only [q11EdgeS005G012082P06LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G012082P06LogY = N3.frac (298171967985) (2497195223537) := by simp only [q11EdgeS005G012082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G012082P06LogH0 = N3.frac (104230403450866702831065003129383739402603575127032734014095193262366011259718976287105755089415833066503607727655927992764164) (103733167872759944923763889672817692421618134450508145008288065386683504829521348009982147080454227814972376525857076478391339) := by simp only [q11EdgeS005G012082P06LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G012082P06LogP6 = N3.frac (493857599351651870291238271741712354421893388139782591619092619001409024956720218342090653220882002602019088520645825893112417246337890625) (58807124864674314406477786792633492245323624614880825828655109572750264017033892310434278167248483574651624009772599748875979955952540491115964201281) := by simp only [q11EdgeS005G012082P06LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1397683595761 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G012082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2497195223537 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2497195223537 ≤ (298171967985 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G012082P06LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2497195223537 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (103733167872759944923763889672817692421618134450508145008288065386683504829521348009982147080454227814972376525857076478391339 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (259041971334217917437038374894920583219451208110389607837211126160988387185827181720500937885954107351906666873967793556969764544269746043 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (298171967985 : Int) * (104230403450866702831065003129383739402603575127032734014095193262366011259718976287105755089415833066503607727655927992764164 : Int) * (259041971334217917437038374894920583219451208110389607837211126160988387185827181720500937885954107351906666873967793556969764544269746043 : Int) = (31078584520815460037046822976548533157932696228424146674497812504168586014685076117575871374830548589457618099257621960553941619863289540 : Int) * 2497195223537 * 103733167872759944923763889672817692421618134450508145008288065386683504829521348009982147080454227814972376525857076478391339 := by decide +kernel
  have hBridge21 : (q11EdgeS005G012082P06LogY * q11EdgeS005G012082P06LogH0) = N3.frac (31078584520815460037046822976548533157932696228424146674497812504168586014685076117575871374830548589457618099257621960553941619863289540) (259041971334217917437038374894920583219451208110389607837211126160988387185827181720500937885954107351906666873967793556969764544269746043) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (259041971334217917437038374894920583219451208110389607837211126160988387185827181720500937885954107351906666873967793556969764544269746043 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (259041971334217917437038374894920583219451208110389607837211126160988387185827181720500937885954107351906666873967793556969764544269746043 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (31078584520815460037046822976548533157932696228424146674497812504168586014685076117575871374830548589457618099257621960553941619863289540 : Int) * (259041971334217917437038374894920583219451208110389607837211126160988387185827181720500937885954107351906666873967793556969764544269746043 : Int) = (62157169041630920074093645953097066315865392456848293348995625008337172029370152235151742749661097178915236198515243921107883239726579080 : Int) * 1 * 259041971334217917437038374894920583219451208110389607837211126160988387185827181720500937885954107351906666873967793556969764544269746043 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G012082P06LogY * q11EdgeS005G012082P06LogH0)) = N3.frac (62157169041630920074093645953097066315865392456848293348995625008337172029370152235151742749661097178915236198515243921107883239726579080) (259041971334217917437038374894920583219451208110389607837211126160988387185827181720500937885954107351906666873967793556969764544269746043) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2497195223537 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (58807124864674314406477786792633492245323624614880825828655109572750264017033892310434278167248483574651624009772599748875979955952540491115964201281 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (146852871322008645438986516270455419932473884813064399391803559609601324115892718283860112665409315612426435045984163502431982830594835765475373986207196456750897 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (298171967985 : Int) * (493857599351651870291238271741712354421893388139782591619092619001409024956720218342090653220882002602019088520645825893112417246337890625 : Int) * (146852871322008645438986516270455419932473884813064399391803559609601324115892718283860112665409315612426435045984163502431982830594835765475373986207196456750897 : Int) = (147254492303029698225344470587776586331763768511498433613108413707637934459285246954100064030144565613311922358736888209724999707181023381929931640625 : Int) * 2497195223537 * 58807124864674314406477786792633492245323624614880825828655109572750264017033892310434278167248483574651624009772599748875979955952540491115964201281 := by decide +kernel
  have hBridge31 : (q11EdgeS005G012082P06LogY * q11EdgeS005G012082P06LogP6) = N3.frac (147254492303029698225344470587776586331763768511498433613108413707637934459285246954100064030144565613311922358736888209724999707181023381929931640625) (146852871322008645438986516270455419932473884813064399391803559609601324115892718283860112665409315612426435045984163502431982830594835765475373986207196456750897) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2497195223537 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2497195223537 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (6235983984456007398790369 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (298171967985 : Int) * (298171967985 : Int) * (6235983984456007398790369 : Int) = (88906522492047864960225 : Int) * 2497195223537 * 2497195223537 := by decide +kernel
  have hBridge36 : (q11EdgeS005G012082P06LogY * q11EdgeS005G012082P06LogY) = N3.frac (88906522492047864960225) (6235983984456007398790369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G012082P06LogY ^ 2) = (q11EdgeS005G012082P06LogY * q11EdgeS005G012082P06LogY) := pow_two q11EdgeS005G012082P06LogY
  have hBridge38 : (q11EdgeS005G012082P06LogY ^ 2) = N3.frac (88906522492047864960225) (6235983984456007398790369) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (6235983984456007398790369 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (6235983984456007398790369 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 6235983984456007398790369 - (88906522492047864960225 : Int) * 1) * (6235983984456007398790369 : Int) = (6147077461963959533830144 : Int) * 1 * 6235983984456007398790369 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G012082P06LogY ^ 2)) = N3.frac (6147077461963959533830144) (6235983984456007398790369) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (146852871322008645438986516270455419932473884813064399391803559609601324115892718283860112665409315612426435045984163502431982830594835765475373986207196456750897 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (6235983984456007398790369 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (144759187608298639660850155433886148010263881120515921271568595749731056377973066276463928628191002030551793316306914106082511935290690522262778842043376543465472 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (6147077461963959533830144 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (147254492303029698225344470587776586331763768511498433613108413707637934459285246954100064030144565613311922358736888209724999707181023381929931640625 : Int) * 6235983984456007398790369 * (144759187608298639660850155433886148010263881120515921271568595749731056377973066276463928628191002030551793316306914106082511935290690522262778842043376543465472 : Int) = (147254492303029698225344470587776586331763768511498433613108413707637934459285246954100064030144565613311922358736888209724999707181023381929931640625 : Int) * 146852871322008645438986516270455419932473884813064399391803559609601324115892718283860112665409315612426435045984163502431982830594835765475373986207196456750897 * (6147077461963959533830144 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G012082P06LogY * q11EdgeS005G012082P06LogP6) / ((1 : Rat) - (q11EdgeS005G012082P06LogY ^ 2))) = N3.frac (147254492303029698225344470587776586331763768511498433613108413707637934459285246954100064030144565613311922358736888209724999707181023381929931640625) (144759187608298639660850155433886148010263881120515921271568595749731056377973066276463928628191002030551793316306914106082511935290690522262778842043376543465472) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (144759187608298639660850155433886148010263881120515921271568595749731056377973066276463928628191002030551793316306914106082511935290690522262778842043376543465472 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (72379593804149319830425077716943074005131940560257960635784297874865528188986533138231964314095501015275896658153457053041255967645345261131389421021688271732736 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (147254492303029698225344470587776586331763768511498433613108413707637934459285246954100064030144565613311922358736888209724999707181023381929931640625 : Int) * (72379593804149319830425077716943074005131940560257960635784297874865528188986533138231964314095501015275896658153457053041255967645345261131389421021688271732736 : Int) = (147254492303029698225344470587776586331763768511498433613108413707637934459285246954100064030144565613311922358736888209724999707181023381929931640625 : Int) * 1 * 144759187608298639660850155433886148010263881120515921271568595749731056377973066276463928628191002030551793316306914106082511935290690522262778842043376543465472 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G012082P06LogY * q11EdgeS005G012082P06LogP6) / ((1 : Rat) - (q11EdgeS005G012082P06LogY ^ 2)))) = N3.frac (147254492303029698225344470587776586331763768511498433613108413707637934459285246954100064030144565613311922358736888209724999707181023381929931640625) (72379593804149319830425077716943074005131940560257960635784297874865528188986533138231964314095501015275896658153457053041255967645345261131389421021688271732736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G012082P06LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G012082P06LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G012082P06LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G012082P06LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((698841797881 : Int) * 1099511627776 - (1397683595761 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G012082P06LogUp - q11EdgeS005G012082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1397683595761 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1397683595761 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1397683595761 : Int) = (1 : Int) * 1099511627776 * (1397683595761 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G012082P06LogUp - q11EdgeS005G012082P06LogDown) / q11EdgeS005G012082P06LogDown) = N3.frac (1) (1397683595761) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (259041971334217917437038374894920583219451208110389607837211126160988387185827181720500937885954107351906666873967793556969764544269746043 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (72379593804149319830425077716943074005131940560257960635784297874865528188986533138231964314095501015275896658153457053041255967645345261131389421021688271732736 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (796175531845642518134675854886373814056451346162837566993627276623520810078851864520551607455050511168034863239688027583453815644098797872445283631238570989060096 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((62157169041630920074093645953097066315865392456848293348995625008337172029370152235151742749661097178915236198515243921107883239726579080 : Int) * 72379593804149319830425077716943074005131940560257960635784297874865528188986533138231964314095501015275896658153457053041255967645345261131389421021688271732736 - (147254492303029698225344470587776586331763768511498433613108413707637934459285246954100064030144565613311922358736888209724999707181023381929931640625 : Int) * 259041971334217917437038374894920583219451208110389607837211126160988387185827181720500937885954107351906666873967793556969764544269746043) * (796175531845642518134675854886373814056451346162837566993627276623520810078851864520551607455050511168034863239688027583453815644098797872445283631238570989060096 : Int) = (191042466456026898165529423945259278003875279678856100728978605900555840252320651927814570954103465115287303949960462834733089667040723345886838103700746203846885 : Int) * 259041971334217917437038374894920583219451208110389607837211126160988387185827181720500937885954107351906666873967793556969764544269746043 * 72379593804149319830425077716943074005131940560257960635784297874865528188986533138231964314095501015275896658153457053041255967645345261131389421021688271732736 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G012082P06LogY * q11EdgeS005G012082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G012082P06LogY * q11EdgeS005G012082P06LogP6) / ((1 : Rat) - (q11EdgeS005G012082P06LogY ^ 2))))) = N3.frac (191042466456026898165529423945259278003875279678856100728978605900555840252320651927814570954103465115287303949960462834733089667040723345886838103700746203846885) (796175531845642518134675854886373814056451346162837566993627276623520810078851864520551607455050511168034863239688027583453815644098797872445283631238570989060096) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G012082P06LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (796175531845642518134675854886373814056451346162837566993627276623520810078851864520551607455050511168034863239688027583453815644098797872445283631238570989060096 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (796175531845642518134675854886373814056451346162837566993627276623520810078851864520551607455050511168034863239688027583453815644098797872445283631238570989060096 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((191042466456026898165529423945259278003875279678856100728978605900555840252320651927814570954103465115287303949960462834733089667040723345886838103700746203846885 : Int) * 1 + (0 : Int) * 796175531845642518134675854886373814056451346162837566993627276623520810078851864520551607455050511168034863239688027583453815644098797872445283631238570989060096) * (796175531845642518134675854886373814056451346162837566993627276623520810078851864520551607455050511168034863239688027583453815644098797872445283631238570989060096 : Int) = (191042466456026898165529423945259278003875279678856100728978605900555840252320651927814570954103465115287303949960462834733089667040723345886838103700746203846885 : Int) * 796175531845642518134675854886373814056451346162837566993627276623520810078851864520551607455050511168034863239688027583453815644098797872445283631238570989060096 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G012082P06LogY * q11EdgeS005G012082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G012082P06LogY * q11EdgeS005G012082P06LogP6) / ((1 : Rat) - (q11EdgeS005G012082P06LogY ^ 2))))) + ((q11EdgeS005G012082P06LogK : Rat) * L2.lo)) = N3.frac (191042466456026898165529423945259278003875279678856100728978605900555840252320651927814570954103465115287303949960462834733089667040723345886838103700746203846885) (796175531845642518134675854886373814056451346162837566993627276623520810078851864520551607455050511168034863239688027583453815644098797872445283631238570989060096) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (259041971334217917437038374894920583219451208110389607837211126160988387185827181720500937885954107351906666873967793556969764544269746043 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (72379593804149319830425077716943074005131940560257960635784297874865528188986533138231964314095501015275896658153457053041255967645345261131389421021688271732736 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (796175531845642518134675854886373814056451346162837566993627276623520810078851864520551607455050511168034863239688027583453815644098797872445283631238570989060096 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((62157169041630920074093645953097066315865392456848293348995625008337172029370152235151742749661097178915236198515243921107883239726579080 : Int) * 72379593804149319830425077716943074005131940560257960635784297874865528188986533138231964314095501015275896658153457053041255967645345261131389421021688271732736 + (147254492303029698225344470587776586331763768511498433613108413707637934459285246954100064030144565613311922358736888209724999707181023381929931640625 : Int) * 259041971334217917437038374894920583219451208110389607837211126160988387185827181720500937885954107351906666873967793556969764544269746043) * (796175531845642518134675854886373814056451346162837566993627276623520810078851864520551607455050511168034863239688027583453815644098797872445283631238570989060096 : Int) = (191042466459266496996196077306216856356806364578154903636231571440044225353888686485918846387093666523950484393453325126625301207654673339444820618103204699940635 : Int) * 259041971334217917437038374894920583219451208110389607837211126160988387185827181720500937885954107351906666873967793556969764544269746043 * 72379593804149319830425077716943074005131940560257960635784297874865528188986533138231964314095501015275896658153457053041255967645345261131389421021688271732736 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G012082P06LogY * q11EdgeS005G012082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G012082P06LogY * q11EdgeS005G012082P06LogP6) / ((1 : Rat) - (q11EdgeS005G012082P06LogY ^ 2))))) = N3.frac (191042466459266496996196077306216856356806364578154903636231571440044225353888686485918846387093666523950484393453325126625301207654673339444820618103204699940635) (796175531845642518134675854886373814056451346162837566993627276623520810078851864520551607455050511168034863239688027583453815644098797872445283631238570989060096) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (796175531845642518134675854886373814056451346162837566993627276623520810078851864520551607455050511168034863239688027583453815644098797872445283631238570989060096 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1397683595761 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (796175531845642518134675854886373814056451346162837566993627276623520810078851864520551607455050511168034863239688027583453815644098797872445283631238570989060096 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((191042466459266496996196077306216856356806364578154903636231571440044225353888686485918846387093666523950484393453325126625301207654673339444820618103204699940635 : Int) * 1397683595761 + (1 : Int) * 796175531845642518134675854886373814056451346162837566993627276623520810078851864520551607455050511168034863239688027583453815644098797872445283631238570989060096) * (796175531845642518134675854886373814056451346162837566993627276623520810078851864520551607455050511168034863239688027583453815644098797872445283631238570989060096 : Int) = (191042466459836136315324057052075062031952948304974635773141299861665517938187579364766289955834735600920724531095981022928947019921919241052991576673142829721371 : Int) * 796175531845642518134675854886373814056451346162837566993627276623520810078851864520551607455050511168034863239688027583453815644098797872445283631238570989060096 * 1397683595761 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G012082P06LogY * q11EdgeS005G012082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G012082P06LogY * q11EdgeS005G012082P06LogP6) / ((1 : Rat) - (q11EdgeS005G012082P06LogY ^ 2))))) + ((q11EdgeS005G012082P06LogUp - q11EdgeS005G012082P06LogDown) / q11EdgeS005G012082P06LogDown)) = N3.frac (191042466459836136315324057052075062031952948304974635773141299861665517938187579364766289955834735600920724531095981022928947019921919241052991576673142829721371) (796175531845642518134675854886373814056451346162837566993627276623520810078851864520551607455050511168034863239688027583453815644098797872445283631238570989060096) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G012082P06LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (796175531845642518134675854886373814056451346162837566993627276623520810078851864520551607455050511168034863239688027583453815644098797872445283631238570989060096 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (796175531845642518134675854886373814056451346162837566993627276623520810078851864520551607455050511168034863239688027583453815644098797872445283631238570989060096 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((191042466459836136315324057052075062031952948304974635773141299861665517938187579364766289955834735600920724531095981022928947019921919241052991576673142829721371 : Int) * 1 + (0 : Int) * 796175531845642518134675854886373814056451346162837566993627276623520810078851864520551607455050511168034863239688027583453815644098797872445283631238570989060096) * (796175531845642518134675854886373814056451346162837566993627276623520810078851864520551607455050511168034863239688027583453815644098797872445283631238570989060096 : Int) = (191042466459836136315324057052075062031952948304974635773141299861665517938187579364766289955834735600920724531095981022928947019921919241052991576673142829721371 : Int) * 796175531845642518134675854886373814056451346162837566993627276623520810078851864520551607455050511168034863239688027583453815644098797872445283631238570989060096 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G012082P06LogY * q11EdgeS005G012082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G012082P06LogY * q11EdgeS005G012082P06LogP6) / ((1 : Rat) - (q11EdgeS005G012082P06LogY ^ 2))))) + ((q11EdgeS005G012082P06LogUp - q11EdgeS005G012082P06LogDown) / q11EdgeS005G012082P06LogDown)) + ((q11EdgeS005G012082P06LogK : Rat) * L2.hi)) = N3.frac (191042466459836136315324057052075062031952948304974635773141299861665517938187579364766289955834735600920724531095981022928947019921919241052991576673142829721371) (796175531845642518134675854886373814056451346162837566993627276623520810078851864520551607455050511168034863239688027583453815644098797872445283631238570989060096) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (796175531845642518134675854886373814056451346162837566993627276623520810078851864520551607455050511168034863239688027583453815644098797872445283631238570989060096 : Nat) := by decide +kernel
  have hInt113 : (263828018904 : Int) * 796175531845642518134675854886373814056451346162837566993627276623520810078851864520551607455050511168034863239688027583453815644098797872445283631238570989060096 ≤ (191042466456026898165529423945259278003875279678856100728978605900555840252320651927814570954103465115287303949960462834733089667040723345886838103700746203846885 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (191042466456026898165529423945259278003875279678856100728978605900555840252320651927814570954103465115287303949960462834733089667040723345886838103700746203846885 : Int) * 1099511627776 < ((263828018904 : Int)+1) * 796175531845642518134675854886373814056451346162837566993627276623520810078851864520551607455050511168034863239688027583453815644098797872445283631238570989060096 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G012082P06LogY * q11EdgeS005G012082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G012082P06LogY * q11EdgeS005G012082P06LogP6) / ((1 : Rat) - (q11EdgeS005G012082P06LogY ^ 2))))) + ((q11EdgeS005G012082P06LogK : Rat) * L2.lo))) = N3.frac (263828018904) 1099511627776 := root129_rdn_cert (263828018904 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (796175531845642518134675854886373814056451346162837566993627276623520810078851864520551607455050511168034863239688027583453815644098797872445283631238570989060096 : Nat) := by decide +kernel
  have hInt117 : ((263828018911 : Int)-1) * 796175531845642518134675854886373814056451346162837566993627276623520810078851864520551607455050511168034863239688027583453815644098797872445283631238570989060096 < (191042466459836136315324057052075062031952948304974635773141299861665517938187579364766289955834735600920724531095981022928947019921919241052991576673142829721371 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (191042466459836136315324057052075062031952948304974635773141299861665517938187579364766289955834735600920724531095981022928947019921919241052991576673142829721371 : Int) * 1099511627776 ≤ (263828018911 : Int) * 796175531845642518134675854886373814056451346162837566993627276623520810078851864520551607455050511168034863239688027583453815644098797872445283631238570989060096 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G012082P06LogY * q11EdgeS005G012082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G012082P06LogY * q11EdgeS005G012082P06LogP6) / ((1 : Rat) - (q11EdgeS005G012082P06LogY ^ 2))))) + ((q11EdgeS005G012082P06LogUp - q11EdgeS005G012082P06LogDown) / q11EdgeS005G012082P06LogDown)) + ((q11EdgeS005G012082P06LogK : Rat) * L2.hi))) = N3.frac (263828018911) 1099511627776 := root129_rup_cert (263828018911 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G012082P06LogPositive.lo = N3.frac (32978502363) (137438953472) := by simp only [q11EdgeS005G012082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G012082P06LogPositive.hi = N3.frac (263828018911) (1099511627776) := by simp only [q11EdgeS005G012082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (263828018904 : Int) * 137438953472 = (32978502363 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G012082P06LogY * q11EdgeS005G012082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G012082P06LogY * q11EdgeS005G012082P06LogP6) / ((1 : Rat) - (q11EdgeS005G012082P06LogY ^ 2))))) + ((q11EdgeS005G012082P06LogK : Rat) * L2.lo))) = q11EdgeS005G012082P06LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (263828018911 : Int) * 1099511627776 = (263828018911 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G012082P06LogY * q11EdgeS005G012082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G012082P06LogY * q11EdgeS005G012082P06LogP6) / ((1 : Rat) - (q11EdgeS005G012082P06LogY ^ 2))))) + ((q11EdgeS005G012082P06LogUp - q11EdgeS005G012082P06LogDown) / q11EdgeS005G012082P06LogDown)) + ((q11EdgeS005G012082P06LogK : Rat) * L2.hi))) = q11EdgeS005G012082P06LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G012082P06LogValue : QI := ⟨((32978502363 : Rat) / 137438953472), ((263828018911 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G012082P06LogValue_exact : logI q11EdgeS005G012082P06LogArgument = q11EdgeS005G012082P06LogValue := by
  refine q11LogI082_exact q11EdgeS005G012082P06LogArgument q11EdgeS005G012082P06LogK q11EdgeS005G012082P06LogPositive q11EdgeS005G012082P06LogValue q11EdgeS005G012082P06LogK_exact q11EdgeS005G012082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G012082P06LogArgument = N3.frac (814290953166594193930537368173972794722721) (640575860026164198494969842909218025000000) := by simp only [q11EdgeS005G012082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (640575860026164198494969842909218025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 640575860026164198494969842909218025000000 < (814290953166594193930537368173972794722721 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G012082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G012082P06LogPositive.lo = N3.frac (32978502363) (137438953472) := by simp only [q11EdgeS005G012082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G012082P06LogPositive.hi = N3.frac (263828018911) (1099511627776) := by simp only [q11EdgeS005G012082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G012082P06LogValue.lo = N3.frac (32978502363) (137438953472) := by simp only [q11EdgeS005G012082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G012082P06LogValue.hi = N3.frac (263828018911) (1099511627776) := by simp only [q11EdgeS005G012082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (32978502363 : Int) * 137438953472 = (32978502363 : Int) * 137438953472 := by decide +kernel
  have hBridge16 : q11EdgeS005G012082P06LogPositive.lo = q11EdgeS005G012082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (263828018911 : Int) * 1099511627776 = (263828018911 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G012082P06LogPositive.hi = q11EdgeS005G012082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G012082P06AtanMagnitude : Rat := ((121636378297254635439 : Rat) / 894145147412500000000)
def q11EdgeS005G012082P06AtanReduced : Rat := ((121636378297254635439 : Rat) / 894145147412500000000)
def q11EdgeS005G012082P06AtanRatio : Rat := ((-407599634223481458244 : Rat) / 3698216967947254635439)
def q11EdgeS005G012082P06AtanDown : Rat := ((-60591433817 : Rat) / 549755813888)
def q11EdgeS005G012082P06AtanUp : Rat := ((-121182867633 : Rat) / 1099511627776)
def q11EdgeS005G012082P06AtanIndex : Nat := 1
theorem q11EdgeS005G012082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G012082P06AtanArgument = q11EdgeS005G012082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS005G012082P06AtanArgument = N3.frac (-121636378297254635439) (894145147412500000000) := by simp only [q11EdgeS005G012082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (894145147412500000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-121636378297254635439 : Int) * 1 < (0 : Int) * 894145147412500000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G012082P06AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G012082P06AtanArgument) = N3.frac (121636378297254635439) (894145147412500000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-121636378297254635439) (894145147412500000000))
  have hBridge8 : q11EdgeS005G012082P06AtanMagnitude = N3.frac (121636378297254635439) (894145147412500000000) := by simp only [q11EdgeS005G012082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (121636378297254635439 : Int) * 894145147412500000000 = (121636378297254635439 : Int) * 894145147412500000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G012082P06AtanArgument) = q11EdgeS005G012082P06AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G012082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS005G012082P06AtanMagnitude = q11EdgeS005G012082P06AtanReduced := by
  have hBridge1 : q11EdgeS005G012082P06AtanMagnitude = N3.frac (121636378297254635439) (894145147412500000000) := by simp only [q11EdgeS005G012082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (894145147412500000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (121636378297254635439 : Int) * 1 ≤ (1 : Int) * 894145147412500000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G012082P06AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G012082P06AtanReduced = N3.frac (121636378297254635439) (894145147412500000000) := by simp only [q11EdgeS005G012082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (121636378297254635439 : Int) * 894145147412500000000 = (121636378297254635439 : Int) * 894145147412500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G012082P06AtanMagnitude = q11EdgeS005G012082P06AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G012082P06AtanIndex_exact : atIdx q11EdgeS005G012082P06AtanReduced = q11EdgeS005G012082P06AtanIndex := by
  have hBridge1 : q11EdgeS005G012082P06AtanReduced = N3.frac (121636378297254635439) (894145147412500000000) := by simp only [q11EdgeS005G012082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt12 : (1 : Int) * 894145147412500000000 ≤ (121636378297254635439 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G012082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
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
  have hInt24 : (121636378297254635439 : Int) * 8 < (3 : Int) * 894145147412500000000 := by decide +kernel
  have hBridge25 : q11EdgeS005G012082P06AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G012082P06AtanIndex]
theorem q11EdgeS005G012082P06AtanRatio_exact : (q11EdgeS005G012082P06AtanReduced - (q11EdgeS005G012082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS005G012082P06AtanReduced * ((q11EdgeS005G012082P06AtanIndex : Rat) / 4)) = q11EdgeS005G012082P06AtanRatio := by
  have hBridge1 : q11EdgeS005G012082P06AtanReduced = N3.frac (121636378297254635439) (894145147412500000000) := by simp only [q11EdgeS005G012082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G012082P06AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G012082P06AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G012082P06AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G012082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((121636378297254635439 : Int) * 4 - (1 : Int) * 894145147412500000000) * (894145147412500000000 : Int) = (-101899908555870364561 : Int) * 894145147412500000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G012082P06AtanReduced - ((q11EdgeS005G012082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (-101899908555870364561) (894145147412500000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3576580589650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (121636378297254635439 : Int) * (1 : Int) * (3576580589650000000000 : Int) = (121636378297254635439 : Int) * 894145147412500000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G012082P06AtanReduced * ((q11EdgeS005G012082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (121636378297254635439) (3576580589650000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (3576580589650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3576580589650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 3576580589650000000000 + (121636378297254635439 : Int) * 1) * (3576580589650000000000 : Int) = (3698216967947254635439 : Int) * 1 * 3576580589650000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G012082P06AtanReduced * ((q11EdgeS005G012082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (3698216967947254635439) (3576580589650000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (3576580589650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3698216967947254635439 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3698216967947254635439 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-101899908555870364561 : Int) * 3576580589650000000000 * (3698216967947254635439 : Int) = (-407599634223481458244 : Int) * 894145147412500000000 * (3698216967947254635439 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G012082P06AtanReduced - ((q11EdgeS005G012082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G012082P06AtanReduced * ((q11EdgeS005G012082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-407599634223481458244) (3698216967947254635439) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G012082P06AtanRatio = N3.frac (-407599634223481458244) (3698216967947254635439) := by simp only [q11EdgeS005G012082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (3698216967947254635439 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (3698216967947254635439 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-407599634223481458244 : Int) * 3698216967947254635439 = (-407599634223481458244 : Int) * 3698216967947254635439 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G012082P06AtanReduced - ((q11EdgeS005G012082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G012082P06AtanReduced * ((q11EdgeS005G012082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G012082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G012082P06AtanDown_exact : rdn q11EdgeS005G012082P06AtanRatio = q11EdgeS005G012082P06AtanDown := by
  have hBridge1 : q11EdgeS005G012082P06AtanRatio = N3.frac (-407599634223481458244) (3698216967947254635439) := by simp only [q11EdgeS005G012082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (3698216967947254635439 : Nat) := by decide +kernel
  have hInt3 : (-121182867634 : Int) * 3698216967947254635439 ≤ (-407599634223481458244 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-407599634223481458244 : Int) * 1099511627776 < ((-121182867634 : Int)+1) * 3698216967947254635439 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G012082P06AtanRatio) = N3.frac (-121182867634) 1099511627776 := root129_rdn_cert (-121182867634 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G012082P06AtanDown = N3.frac (-60591433817) (549755813888) := by simp only [q11EdgeS005G012082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-121182867634 : Int) * 549755813888 = (-60591433817 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G012082P06AtanRatio) = q11EdgeS005G012082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G012082P06AtanUp_exact : rup q11EdgeS005G012082P06AtanRatio = q11EdgeS005G012082P06AtanUp := by
  have hBridge1 : q11EdgeS005G012082P06AtanRatio = N3.frac (-407599634223481458244) (3698216967947254635439) := by simp only [q11EdgeS005G012082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (3698216967947254635439 : Nat) := by decide +kernel
  have hInt3 : ((-121182867633 : Int)-1) * 3698216967947254635439 < (-407599634223481458244 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-407599634223481458244 : Int) * 1099511627776 ≤ (-121182867633 : Int) * 3698216967947254635439 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G012082P06AtanRatio) = N3.frac (-121182867633) 1099511627776 := root129_rup_cert (-121182867633 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G012082P06AtanUp = N3.frac (-121182867633) (1099511627776) := by simp only [q11EdgeS005G012082P06AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-121182867633 : Int) * 1099511627776 = (-121182867633 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G012082P06AtanRatio) = q11EdgeS005G012082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G012082P06AtanH0 : Rat := ((8702664116733041067845726532432850755939955051309859157753134243642786028566927167513101886695550316941407976349081291317 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS005G012082P06AtanH1 : Rat := ((9567338085672060357463699675019110784938481245402281362916360791290519681182726869221860594673787 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS005G012082P06AtanH2 : Rat := ((18967194066981856695042853417228233249634681041384939963948105756705774037 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS005G012082P06AtanH3 : Rat := ((8958452184300130251565290812342077463221483977055 : Rat) / (693 * 2 ^ 156))
def q11EdgeS005G012082P06AtanH4 : Rat := ((3291504107272231209736583 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G012082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G012082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G012082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G012082P06AtanP1 : Rat := ((3671321851999891189489 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G012082P06AtanP2 : Rat := ((13478604140971910947186476839095727304081121 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G012082P06AtanP3 : Rat := ((49484293917206398564799584468597221716748916637090218280838537169 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G012082P06AtanP4 : Rat := ((181672769589025145433862547040160482365790636319927492323014416204059677405262148616641 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G012082P06AtanP5 : Rat := ((666979208905529307901923822626852592595940618978726437452988082251064568994322055590972712410652065349686449 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G012082P06AtanP6 : Rat := ((2448695344484470177378221816454617680511307099758082253835989637542118233240109578250650626069971100939411422468909643223794534561 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G012082P06AtanH6_exact : hsum (-q11EdgeS005G012082P06AtanDown ^ 2) 6 0 = q11EdgeS005G012082P06AtanH6 := by
  have hBridge1 : q11EdgeS005G012082P06AtanDown = N3.frac (-60591433817) (549755813888) := by simp only [q11EdgeS005G012082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-60591433817 : Int) * (-60591433817 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3671321851999891189489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G012082P06AtanDown * q11EdgeS005G012082P06AtanDown) = N3.frac (3671321851999891189489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P06AtanDown ^ 2) = (q11EdgeS005G012082P06AtanDown * q11EdgeS005G012082P06AtanDown) := pow_two q11EdgeS005G012082P06AtanDown
  have hBridge8 : (q11EdgeS005G012082P06AtanDown ^ 2) = N3.frac (3671321851999891189489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082P06AtanDown ^ 2)) = N3.frac (-3671321851999891189489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3671321851999891189489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082P06AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G012082P06AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G012082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G012082P06AtanH5_exact : hsum (-q11EdgeS005G012082P06AtanDown ^ 2) 5 1 = q11EdgeS005G012082P06AtanH5 := by
  have hBridge1 : q11EdgeS005G012082P06AtanDown = N3.frac (-60591433817) (549755813888) := by simp only [q11EdgeS005G012082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-60591433817 : Int) * (-60591433817 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3671321851999891189489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G012082P06AtanDown * q11EdgeS005G012082P06AtanDown) = N3.frac (3671321851999891189489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P06AtanDown ^ 2) = (q11EdgeS005G012082P06AtanDown * q11EdgeS005G012082P06AtanDown) := pow_two q11EdgeS005G012082P06AtanDown
  have hBridge8 : (q11EdgeS005G012082P06AtanDown ^ 2) = N3.frac (3671321851999891189489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082P06AtanDown ^ 2)) = N3.frac (-3671321851999891189489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3671321851999891189489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082P06AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G012082P06AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G012082P06AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G012082P06AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-3671321851999891189489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G012082P06AtanDown ^ 2)) * q11EdgeS005G012082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G012082P06AtanDown ^ 2)) * q11EdgeS005G012082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G012082P06AtanDown ^ 2)) * q11EdgeS005G012082P06AtanH6)) = q11EdgeS005G012082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G012082P06AtanDown ^ 2) 5 0 q11EdgeS005G012082P06AtanH6 q11EdgeS005G012082P06AtanH5 q11EdgeS005G012082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2bb084376bebeeff : q11EdgeS005G012082P06AtanH4 = N3.frac (3291504107272231209736583) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G012082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P06AtanH4_exact : hsum (-q11EdgeS005G012082P06AtanDown ^ 2) 4 2 = q11EdgeS005G012082P06AtanH4 := by
  have hBridge1 : q11EdgeS005G012082P06AtanDown = N3.frac (-60591433817) (549755813888) := by simp only [q11EdgeS005G012082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-60591433817 : Int) * (-60591433817 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3671321851999891189489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G012082P06AtanDown * q11EdgeS005G012082P06AtanDown) = N3.frac (3671321851999891189489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P06AtanDown ^ 2) = (q11EdgeS005G012082P06AtanDown * q11EdgeS005G012082P06AtanDown) := pow_two q11EdgeS005G012082P06AtanDown
  have hBridge8 : (q11EdgeS005G012082P06AtanDown ^ 2) = N3.frac (3671321851999891189489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082P06AtanDown ^ 2)) = N3.frac (-3671321851999891189489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3671321851999891189489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082P06AtanH4 = N3.frac (3291504107272231209736583) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2bb084376bebeeff
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G012082P06AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G012082P06AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3671321851999891189489 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-3671321851999891189489 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G012082P06AtanDown ^ 2)) * q11EdgeS005G012082P06AtanH5) = N3.frac (-3671321851999891189489) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-3671321851999891189489 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3291504107272231209736583 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G012082P06AtanDown ^ 2)) * q11EdgeS005G012082P06AtanH5)) = N3.frac (3291504107272231209736583) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3291504107272231209736583 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3291504107272231209736583 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G012082P06AtanDown ^ 2)) * q11EdgeS005G012082P06AtanH5)) = q11EdgeS005G012082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G012082P06AtanDown ^ 2) 4 1 q11EdgeS005G012082P06AtanH5 q11EdgeS005G012082P06AtanH4 q11EdgeS005G012082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_df090c573ec5e1c7 : q11EdgeS005G012082P06AtanH3 = N3.frac (8958452184300130251565290812342077463221483977055) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G012082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P06AtanH3_exact : hsum (-q11EdgeS005G012082P06AtanDown ^ 2) 3 3 = q11EdgeS005G012082P06AtanH3 := by
  have hBridge1 : q11EdgeS005G012082P06AtanDown = N3.frac (-60591433817) (549755813888) := by simp only [q11EdgeS005G012082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-60591433817 : Int) * (-60591433817 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3671321851999891189489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G012082P06AtanDown * q11EdgeS005G012082P06AtanDown) = N3.frac (3671321851999891189489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P06AtanDown ^ 2) = (q11EdgeS005G012082P06AtanDown * q11EdgeS005G012082P06AtanDown) := pow_two q11EdgeS005G012082P06AtanDown
  have hBridge8 : (q11EdgeS005G012082P06AtanDown ^ 2) = N3.frac (3671321851999891189489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082P06AtanDown ^ 2)) = N3.frac (-3671321851999891189489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3671321851999891189489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082P06AtanH3 = N3.frac (8958452184300130251565290812342077463221483977055) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_df090c573ec5e1c7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G012082P06AtanH4 = N3.frac (3291504107272231209736583) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2bb084376bebeeff
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3671321851999891189489 : Int) * (3291504107272231209736583 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-12084170954975936402858441441417674414228376087 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G012082P06AtanDown ^ 2)) * q11EdgeS005G012082P06AtanH4) = N3.frac (-12084170954975936402858441441417674414228376087) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-12084170954975936402858441441417674414228376087 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8958452184300130251565290812342077463221483977055 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G012082P06AtanDown ^ 2)) * q11EdgeS005G012082P06AtanH4)) = N3.frac (8958452184300130251565290812342077463221483977055) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8958452184300130251565290812342077463221483977055 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8958452184300130251565290812342077463221483977055 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G012082P06AtanDown ^ 2)) * q11EdgeS005G012082P06AtanH4)) = q11EdgeS005G012082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G012082P06AtanDown ^ 2) 3 2 q11EdgeS005G012082P06AtanH4 q11EdgeS005G012082P06AtanH3 q11EdgeS005G012082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5de2cb2f02907d92 : q11EdgeS005G012082P06AtanH2 = N3.frac (18967194066981856695042853417228233249634681041384939963948105756705774037) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G012082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P06AtanH2_exact : hsum (-q11EdgeS005G012082P06AtanDown ^ 2) 2 4 = q11EdgeS005G012082P06AtanH2 := by
  have hBridge1 : q11EdgeS005G012082P06AtanDown = N3.frac (-60591433817) (549755813888) := by simp only [q11EdgeS005G012082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-60591433817 : Int) * (-60591433817 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3671321851999891189489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G012082P06AtanDown * q11EdgeS005G012082P06AtanDown) = N3.frac (3671321851999891189489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P06AtanDown ^ 2) = (q11EdgeS005G012082P06AtanDown * q11EdgeS005G012082P06AtanDown) := pow_two q11EdgeS005G012082P06AtanDown
  have hBridge8 : (q11EdgeS005G012082P06AtanDown ^ 2) = N3.frac (3671321851999891189489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082P06AtanDown ^ 2)) = N3.frac (-3671321851999891189489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3671321851999891189489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082P06AtanH2 = N3.frac (18967194066981856695042853417228233249634681041384939963948105756705774037) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5de2cb2f02907d92
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G012082P06AtanH3 = N3.frac (8958452184300130251565290812342077463221483977055) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_df090c573ec5e1c7
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3671321851999891189489 : Int) * (8958452184300130251565290812342077463221483977055 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-32889361264317224745257966600736260911958605894274313392482278333174895 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G012082P06AtanDown ^ 2)) * q11EdgeS005G012082P06AtanH3) = N3.frac (-32889361264317224745257966600736260911958605894274313392482278333174895) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-32889361264317224745257966600736260911958605894274313392482278333174895 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (18967194066981856695042853417228233249634681041384939963948105756705774037 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G012082P06AtanDown ^ 2)) * q11EdgeS005G012082P06AtanH3)) = N3.frac (18967194066981856695042853417228233249634681041384939963948105756705774037) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (18967194066981856695042853417228233249634681041384939963948105756705774037 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (18967194066981856695042853417228233249634681041384939963948105756705774037 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G012082P06AtanDown ^ 2)) * q11EdgeS005G012082P06AtanH3)) = q11EdgeS005G012082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G012082P06AtanDown ^ 2) 2 3 q11EdgeS005G012082P06AtanH3 q11EdgeS005G012082P06AtanH2 q11EdgeS005G012082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_18d0e0f54d1235cd : q11EdgeS005G012082P06AtanH1 = N3.frac (9567338085672060357463699675019110784938481245402281362916360791290519681182726869221860594673787) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G012082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P06AtanH1_exact : hsum (-q11EdgeS005G012082P06AtanDown ^ 2) 1 5 = q11EdgeS005G012082P06AtanH1 := by
  have hBridge1 : q11EdgeS005G012082P06AtanDown = N3.frac (-60591433817) (549755813888) := by simp only [q11EdgeS005G012082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-60591433817 : Int) * (-60591433817 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3671321851999891189489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G012082P06AtanDown * q11EdgeS005G012082P06AtanDown) = N3.frac (3671321851999891189489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P06AtanDown ^ 2) = (q11EdgeS005G012082P06AtanDown * q11EdgeS005G012082P06AtanDown) := pow_two q11EdgeS005G012082P06AtanDown
  have hBridge8 : (q11EdgeS005G012082P06AtanDown ^ 2) = N3.frac (3671321851999891189489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082P06AtanDown ^ 2)) = N3.frac (-3671321851999891189489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3671321851999891189489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082P06AtanH1 = N3.frac (9567338085672060357463699675019110784938481245402281362916360791290519681182726869221860594673787) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_18d0e0f54d1235cd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G012082P06AtanH2 = N3.frac (18967194066981856695042853417228233249634681041384939963948105756705774037) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5de2cb2f02907d92
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3671321851999891189489 : Int) * (18967194066981856695042853417228233249634681041384939963948105756705774037 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-69634674049233178341964663363048169616689548824023126493143337751135722241647487327050383497093 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G012082P06AtanDown ^ 2)) * q11EdgeS005G012082P06AtanH2) = N3.frac (-69634674049233178341964663363048169616689548824023126493143337751135722241647487327050383497093) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-69634674049233178341964663363048169616689548824023126493143337751135722241647487327050383497093 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9567338085672060357463699675019110784938481245402281362916360791290519681182726869221860594673787 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G012082P06AtanDown ^ 2)) * q11EdgeS005G012082P06AtanH2)) = N3.frac (9567338085672060357463699675019110784938481245402281362916360791290519681182726869221860594673787) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9567338085672060357463699675019110784938481245402281362916360791290519681182726869221860594673787 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9567338085672060357463699675019110784938481245402281362916360791290519681182726869221860594673787 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G012082P06AtanDown ^ 2)) * q11EdgeS005G012082P06AtanH2)) = q11EdgeS005G012082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G012082P06AtanDown ^ 2) 1 4 q11EdgeS005G012082P06AtanH2 q11EdgeS005G012082P06AtanH1 q11EdgeS005G012082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_378b78cba1b9a012 : q11EdgeS005G012082P06AtanH0 = N3.frac (8702664116733041067845726532432850755939955051309859157753134243642786028566927167513101886695550316941407976349081291317) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G012082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P06AtanH0_exact : hsum (-q11EdgeS005G012082P06AtanDown ^ 2) 0 6 = q11EdgeS005G012082P06AtanH0 := by
  have hBridge1 : q11EdgeS005G012082P06AtanDown = N3.frac (-60591433817) (549755813888) := by simp only [q11EdgeS005G012082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-60591433817 : Int) * (-60591433817 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3671321851999891189489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G012082P06AtanDown * q11EdgeS005G012082P06AtanDown) = N3.frac (3671321851999891189489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P06AtanDown ^ 2) = (q11EdgeS005G012082P06AtanDown * q11EdgeS005G012082P06AtanDown) := pow_two q11EdgeS005G012082P06AtanDown
  have hBridge8 : (q11EdgeS005G012082P06AtanDown ^ 2) = N3.frac (3671321851999891189489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082P06AtanDown ^ 2)) = N3.frac (-3671321851999891189489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3671321851999891189489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082P06AtanH0 = N3.frac (8702664116733041067845726532432850755939955051309859157753134243642786028566927167513101886695550316941407976349081291317) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_378b78cba1b9a012
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G012082P06AtanH1 = N3.frac (9567338085672060357463699675019110784938481245402281362916360791290519681182726869221860594673787) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_18d0e0f54d1235cd
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3671321851999891189489 : Int) * (9567338085672060357463699675019110784938481245402281362916360791290519681182726869221860594673787 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-35124777379398642269273400174997041474527929308558295331079301682745231480294257674125797987728575563869846781358224843 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G012082P06AtanDown ^ 2)) * q11EdgeS005G012082P06AtanH1) = N3.frac (-35124777379398642269273400174997041474527929308558295331079301682745231480294257674125797987728575563869846781358224843) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-35124777379398642269273400174997041474527929308558295331079301682745231480294257674125797987728575563869846781358224843 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8702664116733041067845726532432850755939955051309859157753134243642786028566927167513101886695550316941407976349081291317 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G012082P06AtanDown ^ 2)) * q11EdgeS005G012082P06AtanH1)) = N3.frac (8702664116733041067845726532432850755939955051309859157753134243642786028566927167513101886695550316941407976349081291317) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8702664116733041067845726532432850755939955051309859157753134243642786028566927167513101886695550316941407976349081291317 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8702664116733041067845726532432850755939955051309859157753134243642786028566927167513101886695550316941407976349081291317 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G012082P06AtanDown ^ 2)) * q11EdgeS005G012082P06AtanH1)) = q11EdgeS005G012082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G012082P06AtanDown ^ 2) 0 5 q11EdgeS005G012082P06AtanH1 q11EdgeS005G012082P06AtanH0 q11EdgeS005G012082P06AtanH1_exact hBridge33
theorem q11EdgeS005G012082P06AtanP0_exact : (q11EdgeS005G012082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G012082P06AtanP0 := by
  have hBridge1 : q11EdgeS005G012082P06AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G012082P06AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G012082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f16372ede81c70cb : q11EdgeS005G012082P06AtanP1 = N3.frac (3671321851999891189489) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G012082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P06AtanP1_exact : (q11EdgeS005G012082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G012082P06AtanP1 := by
  have hBridge1 : q11EdgeS005G012082P06AtanP1 = N3.frac (3671321851999891189489) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f16372ede81c70cb
  have hBridge2 : q11EdgeS005G012082P06AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G012082P06AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082P06AtanDown = N3.frac (-60591433817) (549755813888) := by simp only [q11EdgeS005G012082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-60591433817 : Int) * (-60591433817 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3671321851999891189489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G012082P06AtanDown * q11EdgeS005G012082P06AtanDown) = N3.frac (3671321851999891189489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P06AtanDown ^ 2) = (q11EdgeS005G012082P06AtanDown * q11EdgeS005G012082P06AtanDown) := pow_two q11EdgeS005G012082P06AtanDown
  have hBridge10 : (q11EdgeS005G012082P06AtanDown ^ 2) = N3.frac (3671321851999891189489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3671321851999891189489 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3671321851999891189489 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G012082P06AtanP0 * (q11EdgeS005G012082P06AtanDown ^ 2)) = N3.frac (3671321851999891189489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3671321851999891189489 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (3671321851999891189489 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G012082P06AtanP0 * (q11EdgeS005G012082P06AtanDown ^ 2)) = q11EdgeS005G012082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P06AtanDown ^ 2) 0 q11EdgeS005G012082P06AtanP0 q11EdgeS005G012082P06AtanP1 q11EdgeS005G012082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2eee2147df160bec : q11EdgeS005G012082P06AtanP2 = N3.frac (13478604140971910947186476839095727304081121) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G012082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P06AtanP2_exact : (q11EdgeS005G012082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G012082P06AtanP2 := by
  have hBridge1 : q11EdgeS005G012082P06AtanP2 = N3.frac (13478604140971910947186476839095727304081121) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2eee2147df160bec
  have hBridge2 : q11EdgeS005G012082P06AtanP1 = N3.frac (3671321851999891189489) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f16372ede81c70cb
  have hBridge3 : q11EdgeS005G012082P06AtanDown = N3.frac (-60591433817) (549755813888) := by simp only [q11EdgeS005G012082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-60591433817 : Int) * (-60591433817 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3671321851999891189489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G012082P06AtanDown * q11EdgeS005G012082P06AtanDown) = N3.frac (3671321851999891189489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P06AtanDown ^ 2) = (q11EdgeS005G012082P06AtanDown * q11EdgeS005G012082P06AtanDown) := pow_two q11EdgeS005G012082P06AtanDown
  have hBridge10 : (q11EdgeS005G012082P06AtanDown ^ 2) = N3.frac (3671321851999891189489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3671321851999891189489 : Int) * (3671321851999891189489 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (13478604140971910947186476839095727304081121 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G012082P06AtanP1 * (q11EdgeS005G012082P06AtanDown ^ 2)) = N3.frac (13478604140971910947186476839095727304081121) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13478604140971910947186476839095727304081121 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (13478604140971910947186476839095727304081121 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G012082P06AtanP1 * (q11EdgeS005G012082P06AtanDown ^ 2)) = q11EdgeS005G012082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P06AtanDown ^ 2) 1 q11EdgeS005G012082P06AtanP1 q11EdgeS005G012082P06AtanP2 q11EdgeS005G012082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_3cd311f519104fd9 : q11EdgeS005G012082P06AtanP3 = N3.frac (49484293917206398564799584468597221716748916637090218280838537169) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G012082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P06AtanP3_exact : (q11EdgeS005G012082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G012082P06AtanP3 := by
  have hBridge1 : q11EdgeS005G012082P06AtanP3 = N3.frac (49484293917206398564799584468597221716748916637090218280838537169) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3cd311f519104fd9
  have hBridge2 : q11EdgeS005G012082P06AtanP2 = N3.frac (13478604140971910947186476839095727304081121) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2eee2147df160bec
  have hBridge3 : q11EdgeS005G012082P06AtanDown = N3.frac (-60591433817) (549755813888) := by simp only [q11EdgeS005G012082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-60591433817 : Int) * (-60591433817 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3671321851999891189489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G012082P06AtanDown * q11EdgeS005G012082P06AtanDown) = N3.frac (3671321851999891189489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P06AtanDown ^ 2) = (q11EdgeS005G012082P06AtanDown * q11EdgeS005G012082P06AtanDown) := pow_two q11EdgeS005G012082P06AtanDown
  have hBridge10 : (q11EdgeS005G012082P06AtanDown ^ 2) = N3.frac (3671321851999891189489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13478604140971910947186476839095727304081121 : Int) * (3671321851999891189489 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (49484293917206398564799584468597221716748916637090218280838537169 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G012082P06AtanP2 * (q11EdgeS005G012082P06AtanDown ^ 2)) = N3.frac (49484293917206398564799584468597221716748916637090218280838537169) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (49484293917206398564799584468597221716748916637090218280838537169 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (49484293917206398564799584468597221716748916637090218280838537169 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G012082P06AtanP2 * (q11EdgeS005G012082P06AtanDown ^ 2)) = q11EdgeS005G012082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P06AtanDown ^ 2) 2 q11EdgeS005G012082P06AtanP2 q11EdgeS005G012082P06AtanP3 q11EdgeS005G012082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_082127bc11c5f1c0 : q11EdgeS005G012082P06AtanP4 = N3.frac (181672769589025145433862547040160482365790636319927492323014416204059677405262148616641) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G012082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P06AtanP4_exact : (q11EdgeS005G012082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G012082P06AtanP4 := by
  have hBridge1 : q11EdgeS005G012082P06AtanP4 = N3.frac (181672769589025145433862547040160482365790636319927492323014416204059677405262148616641) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_082127bc11c5f1c0
  have hBridge2 : q11EdgeS005G012082P06AtanP3 = N3.frac (49484293917206398564799584468597221716748916637090218280838537169) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3cd311f519104fd9
  have hBridge3 : q11EdgeS005G012082P06AtanDown = N3.frac (-60591433817) (549755813888) := by simp only [q11EdgeS005G012082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-60591433817 : Int) * (-60591433817 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3671321851999891189489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G012082P06AtanDown * q11EdgeS005G012082P06AtanDown) = N3.frac (3671321851999891189489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P06AtanDown ^ 2) = (q11EdgeS005G012082P06AtanDown * q11EdgeS005G012082P06AtanDown) := pow_two q11EdgeS005G012082P06AtanDown
  have hBridge10 : (q11EdgeS005G012082P06AtanDown ^ 2) = N3.frac (3671321851999891189489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (49484293917206398564799584468597221716748916637090218280838537169 : Int) * (3671321851999891189489 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (181672769589025145433862547040160482365790636319927492323014416204059677405262148616641 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G012082P06AtanP3 * (q11EdgeS005G012082P06AtanDown ^ 2)) = N3.frac (181672769589025145433862547040160482365790636319927492323014416204059677405262148616641) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (181672769589025145433862547040160482365790636319927492323014416204059677405262148616641 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (181672769589025145433862547040160482365790636319927492323014416204059677405262148616641 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G012082P06AtanP3 * (q11EdgeS005G012082P06AtanDown ^ 2)) = q11EdgeS005G012082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P06AtanDown ^ 2) 3 q11EdgeS005G012082P06AtanP3 q11EdgeS005G012082P06AtanP4 q11EdgeS005G012082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7001d10fad499c1e : q11EdgeS005G012082P06AtanP5 = N3.frac (666979208905529307901923822626852592595940618978726437452988082251064568994322055590972712410652065349686449) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G012082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P06AtanP5_exact : (q11EdgeS005G012082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G012082P06AtanP5 := by
  have hBridge1 : q11EdgeS005G012082P06AtanP5 = N3.frac (666979208905529307901923822626852592595940618978726437452988082251064568994322055590972712410652065349686449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7001d10fad499c1e
  have hBridge2 : q11EdgeS005G012082P06AtanP4 = N3.frac (181672769589025145433862547040160482365790636319927492323014416204059677405262148616641) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_082127bc11c5f1c0
  have hBridge3 : q11EdgeS005G012082P06AtanDown = N3.frac (-60591433817) (549755813888) := by simp only [q11EdgeS005G012082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-60591433817 : Int) * (-60591433817 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3671321851999891189489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G012082P06AtanDown * q11EdgeS005G012082P06AtanDown) = N3.frac (3671321851999891189489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P06AtanDown ^ 2) = (q11EdgeS005G012082P06AtanDown * q11EdgeS005G012082P06AtanDown) := pow_two q11EdgeS005G012082P06AtanDown
  have hBridge10 : (q11EdgeS005G012082P06AtanDown ^ 2) = N3.frac (3671321851999891189489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (181672769589025145433862547040160482365790636319927492323014416204059677405262148616641 : Int) * (3671321851999891189489 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (666979208905529307901923822626852592595940618978726437452988082251064568994322055590972712410652065349686449 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G012082P06AtanP4 * (q11EdgeS005G012082P06AtanDown ^ 2)) = N3.frac (666979208905529307901923822626852592595940618978726437452988082251064568994322055590972712410652065349686449) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (666979208905529307901923822626852592595940618978726437452988082251064568994322055590972712410652065349686449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (666979208905529307901923822626852592595940618978726437452988082251064568994322055590972712410652065349686449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G012082P06AtanP4 * (q11EdgeS005G012082P06AtanDown ^ 2)) = q11EdgeS005G012082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P06AtanDown ^ 2) 4 q11EdgeS005G012082P06AtanP4 q11EdgeS005G012082P06AtanP5 q11EdgeS005G012082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0d6a8cfaf65ea76a : q11EdgeS005G012082P06AtanP6 = N3.frac (2448695344484470177378221816454617680511307099758082253835989637542118233240109578250650626069971100939411422468909643223794534561) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G012082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P06AtanP6_exact : (q11EdgeS005G012082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G012082P06AtanP6 := by
  have hBridge1 : q11EdgeS005G012082P06AtanP6 = N3.frac (2448695344484470177378221816454617680511307099758082253835989637542118233240109578250650626069971100939411422468909643223794534561) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0d6a8cfaf65ea76a
  have hBridge2 : q11EdgeS005G012082P06AtanP5 = N3.frac (666979208905529307901923822626852592595940618978726437452988082251064568994322055590972712410652065349686449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7001d10fad499c1e
  have hBridge3 : q11EdgeS005G012082P06AtanDown = N3.frac (-60591433817) (549755813888) := by simp only [q11EdgeS005G012082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-60591433817 : Int) * (-60591433817 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3671321851999891189489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G012082P06AtanDown * q11EdgeS005G012082P06AtanDown) = N3.frac (3671321851999891189489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P06AtanDown ^ 2) = (q11EdgeS005G012082P06AtanDown * q11EdgeS005G012082P06AtanDown) := pow_two q11EdgeS005G012082P06AtanDown
  have hBridge10 : (q11EdgeS005G012082P06AtanDown ^ 2) = N3.frac (3671321851999891189489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (666979208905529307901923822626852592595940618978726437452988082251064568994322055590972712410652065349686449 : Int) * (3671321851999891189489 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (2448695344484470177378221816454617680511307099758082253835989637542118233240109578250650626069971100939411422468909643223794534561 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G012082P06AtanP5 * (q11EdgeS005G012082P06AtanDown ^ 2)) = N3.frac (2448695344484470177378221816454617680511307099758082253835989637542118233240109578250650626069971100939411422468909643223794534561) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2448695344484470177378221816454617680511307099758082253835989637542118233240109578250650626069971100939411422468909643223794534561 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (2448695344484470177378221816454617680511307099758082253835989637542118233240109578250650626069971100939411422468909643223794534561 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G012082P06AtanP5 * (q11EdgeS005G012082P06AtanDown ^ 2)) = q11EdgeS005G012082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P06AtanDown ^ 2) 5 q11EdgeS005G012082P06AtanP5 q11EdgeS005G012082P06AtanP6 q11EdgeS005G012082P06AtanP5_exact hBridge19
def q11EdgeS005G012082P06AtanSeries : QI := ⟨((-2071793498046411270927568543985086741075681040782657074468936913321434623154355655187007967838634298249000750071152551031994691452505311792681569662232430913 : Rat) / (45045 * 2 ^ 507)), ((-2071793498028217641865872450499280837024566947411179083225472186731304908623449029479549262808813101530017418721566817134538152749345503443937907473376343743 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS005G012082P06AtanShifted : QI := ⟨((243361666999968404512397756899819713139279103676718220823604662072954165222953886040792245263534275889651780300603680299655102629955048185476147039123926235134524080252047 : Rat) / (4295825958251953125 * 2 ^ 507)), ((243361667001703484191833798040239904136212906340925620899444084172727213338887207973059113266019325084189024914694003195060407683562078086865066027071399331762934322568049 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G012082P06AtanPositive : QI := ⟨((243361666999968404512397756899819713139279103676718220823604662072954165222953886040792245263534275889651780300603680299655102629955048185476147039123926235134524080252047 : Rat) / (4295825958251953125 * 2 ^ 507)), ((243361667001703484191833798040239904136212906340925620899444084172727213338887207973059113266019325084189024914694003195060407683562078086865066027071399331762934322568049 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G012082P06AtanValue : QI := ⟨((-74330580217 : Rat) / 549755813888), ((-148661160431 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_e3f8e370874ee88c : q11EdgeS005G012082P06AtanSeries.lo = N3.frac (-2071793498046411270927568543985086741075681040782657074468936913321434623154355655187007967838634298249000750071152551031994691452505311792681569662232430913) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G012082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_33d3211c5cdd6151 : q11EdgeS005G012082P06AtanSeries.hi = N3.frac (-2071793498028217641865872450499280837024566947411179083225472186731304908623449029479549262808813101530017418721566817134538152749345503443937907473376343743) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G012082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P06AtanSeries_exact : atser q11EdgeS005G012082P06AtanRatio = q11EdgeS005G012082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G012082P06AtanRatio q11EdgeS005G012082P06AtanDown q11EdgeS005G012082P06AtanUp q11EdgeS005G012082P06AtanH0 q11EdgeS005G012082P06AtanP6 q11EdgeS005G012082P06AtanSeries
    q11EdgeS005G012082P06AtanDown_exact q11EdgeS005G012082P06AtanUp_exact q11EdgeS005G012082P06AtanH0_exact q11EdgeS005G012082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G012082P06AtanDown = N3.frac (-60591433817) (549755813888) := by simp only [q11EdgeS005G012082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G012082P06AtanUp = N3.frac (-121182867633) (1099511627776) := by simp only [q11EdgeS005G012082P06AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G012082P06AtanH0 = N3.frac (8702664116733041067845726532432850755939955051309859157753134243642786028566927167513101886695550316941407976349081291317) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_378b78cba1b9a012
  have hBridge7 : q11EdgeS005G012082P06AtanP6 = N3.frac (2448695344484470177378221816454617680511307099758082253835989637542118233240109578250650626069971100939411422468909643223794534561) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0d6a8cfaf65ea76a
  have hInt8 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-60591433817 : Int) * 1 < (0 : Int) * 549755813888 := by decide +kernel
  have hBridge11 : q11EdgeS005G012082P06AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-60591433817 : Int) * (8702664116733041067845726532432850755939955051309859157753134243642786028566927167513101886695550316941407976349081291317 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (-527306896860610820119517345956185980575174206117396170316590395947998222639405238825429385448091269857348695265751260351586902266989 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G012082P06AtanDown * q11EdgeS005G012082P06AtanH0) = N3.frac (-527306896860610820119517345956185980575174206117396170316590395947998222639405238825429385448091269857348695265751260351586902266989) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G012082P06AtanDown) = N3.frac (60591433817) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-60591433817) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (60591433817 : Int) * (2448695344484470177378221816454617680511307099758082253835989637542118233240109578250650626069971100939411422468909643223794534561 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (148369961903326790736922777768855488772738914855154057594145560495831075479357068980402080046708268773672973731458765387547629060459150649337 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G012082P06AtanDown) * q11EdgeS005G012082P06AtanP6) = N3.frac (148369961903326790736922777768855488772738914855154057594145560495831075479357068980402080046708268773672973731458765387547629060459150649337) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (148369961903326790736922777768855488772738914855154057594145560495831075479357068980402080046708268773672973731458765387547629060459150649337 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (148369961903326790736922777768855488772738914855154057594145560495831075479357068980402080046708268773672973731458765387547629060459150649337 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G012082P06AtanDown) * q11EdgeS005G012082P06AtanP6) / (13 : Rat)) = N3.frac (148369961903326790736922777768855488772738914855154057594145560495831075479357068980402080046708268773672973731458765387547629060459150649337) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-527306896860610820119517345956185980575174206117396170316590395947998222639405238825429385448091269857348695265751260351586902266989 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (148369961903326790736922777768855488772738914855154057594145560495831075479357068980402080046708268773672973731458765387547629060459150649337 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-2071793498046411270927568543985086741075681040782657074468936913321434623154355655187007967838634298249000750071152551031994691452505311792681569662232430913 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G012082P06AtanDown * q11EdgeS005G012082P06AtanH0) - (((-q11EdgeS005G012082P06AtanDown) * q11EdgeS005G012082P06AtanP6) / (13 : Rat))) = N3.frac (-2071793498046411270927568543985086741075681040782657074468936913321434623154355655187007967838634298249000750071152551031994691452505311792681569662232430913) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-527306896860610820119517345956185980575174206117396170316590395947998222639405238825429385448091269857348695265751260351586902266989 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (148369961903326790736922777768855488772738914855154057594145560495831075479357068980402080046708268773672973731458765387547629060459150649337 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-2071793498045383067091578489325279866225742872245461993788990695702307194420119545833936023350600111834277061768550997324035682208369606723292587748232525503 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G012082P06AtanDown * q11EdgeS005G012082P06AtanH0) + (((-q11EdgeS005G012082P06AtanDown) * q11EdgeS005G012082P06AtanP6) / (13 : Rat))) = N3.frac (-2071793498045383067091578489325279866225742872245461993788990695702307194420119545833936023350600111834277061768550997324035682208369606723292587748232525503) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-121182867633 : Int) * 549755813888 - (-60591433817 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge44 : (q11EdgeS005G012082P06AtanUp - q11EdgeS005G012082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-2071793498045383067091578489325279866225742872245461993788990695702307194420119545833936023350600111834277061768550997324035682208369606723292587748232525503 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-2071793498028217641865872450499280837024566947411179083225472186731304908623449029479549262808813101530017418721566817134538152749345503443937907473376343743 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G012082P06AtanDown * q11EdgeS005G012082P06AtanH0) + (((-q11EdgeS005G012082P06AtanDown) * q11EdgeS005G012082P06AtanP6) / (13 : Rat))) + (q11EdgeS005G012082P06AtanUp - q11EdgeS005G012082P06AtanDown)) = N3.frac (-2071793498028217641865872450499280837024566947411179083225472186731304908623449029479549262808813101530017418721566817134538152749345503443937907473376343743) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G012082P06AtanSeries.lo = N3.frac (-2071793498046411270927568543985086741075681040782657074468936913321434623154355655187007967838634298249000750071152551031994691452505311792681569662232430913) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e3f8e370874ee88c
  have hBridge53 : q11EdgeS005G012082P06AtanSeries.hi = N3.frac (-2071793498028217641865872450499280837024566947411179083225472186731304908623449029479549262808813101530017418721566817134538152749345503443937907473376343743) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_33d3211c5cdd6151
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-2071793498046411270927568543985086741075681040782657074468936913321434623154355655187007967838634298249000750071152551031994691452505311792681569662232430913 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-2071793498046411270927568543985086741075681040782657074468936913321434623154355655187007967838634298249000750071152551031994691452505311792681569662232430913 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G012082P06AtanDown * q11EdgeS005G012082P06AtanH0) - (((-q11EdgeS005G012082P06AtanDown) * q11EdgeS005G012082P06AtanP6) / (13 : Rat))) = q11EdgeS005G012082P06AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-2071793498028217641865872450499280837024566947411179083225472186731304908623449029479549262808813101530017418721566817134538152749345503443937907473376343743 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-2071793498028217641865872450499280837024566947411179083225472186731304908623449029479549262808813101530017418721566817134538152749345503443937907473376343743 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G012082P06AtanDown * q11EdgeS005G012082P06AtanH0) + (((-q11EdgeS005G012082P06AtanDown) * q11EdgeS005G012082P06AtanP6) / (13 : Rat))) + (q11EdgeS005G012082P06AtanUp - q11EdgeS005G012082P06AtanDown)) = q11EdgeS005G012082P06AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_591a56add3da3c58 : q11EdgeS005G012082P06AtanShifted.lo = N3.frac (243361666999968404512397756899819713139279103676718220823604662072954165222953886040792245263534275889651780300603680299655102629955048185476147039123926235134524080252047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G012082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1f092f39571a69fa : q11EdgeS005G012082P06AtanShifted.hi = N3.frac (243361667001703484191833798040239904136212906340925620899444084172727213338887207973059113266019325084189024914694003195060407683562078086865066027071399331762934322568049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G012082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P06AtanShifted_exact : atanS q11EdgeS005G012082P06AtanReduced = q11EdgeS005G012082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G012082P06AtanReduced q11EdgeS005G012082P06AtanRatio q11EdgeS005G012082P06AtanIndex q11EdgeS005G012082P06AtanSeries q11EdgeS005G012082P06AtanShifted
    q11EdgeS005G012082P06AtanIndex_exact q11EdgeS005G012082P06AtanRatio_exact q11EdgeS005G012082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G012082P06AtanSeries.lo = N3.frac (-2071793498046411270927568543985086741075681040782657074468936913321434623154355655187007967838634298249000750071152551031994691452505311792681569662232430913) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e3f8e370874ee88c
  have hBridge9 : q11EdgeS005G012082P06AtanSeries.hi = N3.frac (-2071793498028217641865872450499280837024566947411179083225472186731304908623449029479549262808813101530017418721566817134538152749345503443937907473376343743) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_33d3211c5cdd6151
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-2071793498046411270927568543985086741075681040782657074468936913321434623154355655187007967838634298249000750071152551031994691452505311792681569662232430913 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (243361666999968404512397756899819713139279103676718220823604662072954165222953886040792245263534275889651780300603680299655102629955048185476147039123926235134524080252047 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G012082P06AtanSeries.lo) = N3.frac (243361666999968404512397756899819713139279103676718220823604662072954165222953886040792245263534275889651780300603680299655102629955048185476147039123926235134524080252047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-2071793498028217641865872450499280837024566947411179083225472186731304908623449029479549262808813101530017418721566817134538152749345503443937907473376343743 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (243361667001703484191833798040239904136212906340925620899444084172727213338887207973059113266019325084189024914694003195060407683562078086865066027071399331762934322568049 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G012082P06AtanSeries.hi) = N3.frac (243361667001703484191833798040239904136212906340925620899444084172727213338887207973059113266019325084189024914694003195060407683562078086865066027071399331762934322568049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G012082P06AtanShifted.lo = N3.frac (243361666999968404512397756899819713139279103676718220823604662072954165222953886040792245263534275889651780300603680299655102629955048185476147039123926235134524080252047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_591a56add3da3c58
  have hBridge21 : q11EdgeS005G012082P06AtanShifted.hi = N3.frac (243361667001703484191833798040239904136212906340925620899444084172727213338887207973059113266019325084189024914694003195060407683562078086865066027071399331762934322568049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1f092f39571a69fa
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (243361666999968404512397756899819713139279103676718220823604662072954165222953886040792245263534275889651780300603680299655102629955048185476147039123926235134524080252047 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (243361666999968404512397756899819713139279103676718220823604662072954165222953886040792245263534275889651780300603680299655102629955048185476147039123926235134524080252047 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G012082P06AtanSeries.lo) = q11EdgeS005G012082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (243361667001703484191833798040239904136212906340925620899444084172727213338887207973059113266019325084189024914694003195060407683562078086865066027071399331762934322568049 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (243361667001703484191833798040239904136212906340925620899444084172727213338887207973059113266019325084189024914694003195060407683562078086865066027071399331762934322568049 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G012082P06AtanSeries.hi) = q11EdgeS005G012082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G012082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_eeb2c334f0e59a89 : q11EdgeS005G012082P06AtanPositive.lo = N3.frac (243361666999968404512397756899819713139279103676718220823604662072954165222953886040792245263534275889651780300603680299655102629955048185476147039123926235134524080252047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G012082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_234e888edcfb70cd : q11EdgeS005G012082P06AtanPositive.hi = N3.frac (243361667001703484191833798040239904136212906340925620899444084172727213338887207973059113266019325084189024914694003195060407683562078086865066027071399331762934322568049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G012082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P06AtanPositive_exact : atanP q11EdgeS005G012082P06AtanMagnitude = q11EdgeS005G012082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G012082P06AtanMagnitude q11EdgeS005G012082P06AtanReduced q11EdgeS005G012082P06AtanShifted q11EdgeS005G012082P06AtanPositive
    q11EdgeS005G012082P06AtanReduced_exact q11EdgeS005G012082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G012082P06AtanMagnitude = N3.frac (121636378297254635439) (894145147412500000000) := by simp only [q11EdgeS005G012082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (894145147412500000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (121636378297254635439 : Int) * 1 ≤ (1 : Int) * 894145147412500000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G012082P06AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G012082P06AtanShifted.lo = N3.frac (243361666999968404512397756899819713139279103676718220823604662072954165222953886040792245263534275889651780300603680299655102629955048185476147039123926235134524080252047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_591a56add3da3c58
  have hBridge10 : q11EdgeS005G012082P06AtanShifted.hi = N3.frac (243361667001703484191833798040239904136212906340925620899444084172727213338887207973059113266019325084189024914694003195060407683562078086865066027071399331762934322568049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1f092f39571a69fa
  have hBridge11 : q11EdgeS005G012082P06AtanPositive.lo = N3.frac (243361666999968404512397756899819713139279103676718220823604662072954165222953886040792245263534275889651780300603680299655102629955048185476147039123926235134524080252047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_eeb2c334f0e59a89
  have hBridge12 : q11EdgeS005G012082P06AtanPositive.hi = N3.frac (243361667001703484191833798040239904136212906340925620899444084172727213338887207973059113266019325084189024914694003195060407683562078086865066027071399331762934322568049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_234e888edcfb70cd
  have hInt13 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (243361666999968404512397756899819713139279103676718220823604662072954165222953886040792245263534275889651780300603680299655102629955048185476147039123926235134524080252047 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (243361666999968404512397756899819713139279103676718220823604662072954165222953886040792245263534275889651780300603680299655102629955048185476147039123926235134524080252047 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G012082P06AtanShifted.lo = q11EdgeS005G012082P06AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (243361667001703484191833798040239904136212906340925620899444084172727213338887207973059113266019325084189024914694003195060407683562078086865066027071399331762934322568049 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (243361667001703484191833798040239904136212906340925620899444084172727213338887207973059113266019325084189024914694003195060407683562078086865066027071399331762934322568049 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G012082P06AtanShifted.hi = q11EdgeS005G012082P06AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G012082P06AtanValue_exact : atanI q11EdgeS005G012082P06AtanArgument = q11EdgeS005G012082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G012082P06AtanArgument q11EdgeS005G012082P06AtanMagnitude q11EdgeS005G012082P06AtanPositive q11EdgeS005G012082P06AtanValue
    q11EdgeS005G012082P06AtanMagnitude_exact q11EdgeS005G012082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G012082P06AtanArgument = N3.frac (-121636378297254635439) (894145147412500000000) := by simp only [q11EdgeS005G012082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (894145147412500000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-121636378297254635439 : Int) * 1 < (0 : Int) * 894145147412500000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G012082P06AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G012082P06AtanPositive.lo = N3.frac (243361666999968404512397756899819713139279103676718220823604662072954165222953886040792245263534275889651780300603680299655102629955048185476147039123926235134524080252047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_eeb2c334f0e59a89
  have hBridge10 : q11EdgeS005G012082P06AtanPositive.hi = N3.frac (243361667001703484191833798040239904136212906340925620899444084172727213338887207973059113266019325084189024914694003195060407683562078086865066027071399331762934322568049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_234e888edcfb70cd
  have hBridge11 : (-q11EdgeS005G012082P06AtanPositive.hi) = N3.frac (-243361667001703484191833798040239904136212906340925620899444084172727213338887207973059113266019325084189024914694003195060407683562078086865066027071399331762934322568049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (243361667001703484191833798040239904136212906340925620899444084172727213338887207973059113266019325084189024914694003195060407683562078086865066027071399331762934322568049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-148661160434 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (-243361667001703484191833798040239904136212906340925620899444084172727213338887207973059113266019325084189024914694003195060407683562078086865066027071399331762934322568049 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1754663216491950166857644355335832032695987319769321968190255819049253335209625243191518209455098547022589624266189828327341913176153066674615755260401423251024591481470976 rfl
  have hInt14 : (-243361667001703484191833798040239904136212906340925620899444084172727213338887207973059113266019325084189024914694003195060407683562078086865066027071399331762934322568049 : Int) * 1099511627776 < ((-148661160434 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 45262075655043369943431449029392623207316402935876438087513464103705000472119938994967402224837399740858748372066316675223898849108255714143809256974576748975408518529023 rfl
  have hBridge15 : (rdn (-q11EdgeS005G012082P06AtanPositive.hi)) = N3.frac (-148661160434) 1099511627776 := root129_rdn_cert (-148661160434 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G012082P06AtanPositive.lo) = N3.frac (-243361666999968404512397756899819713139279103676718220823604662072954165222953886040792245263534275889651780300603680299655102629955048185476147039123926235134524080252047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (243361666999968404512397756899819713139279103676718220823604662072954165222953886040792245263534275889651780300603680299655102629955048185476147039123926235134524080252047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-148661160431 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (-243361666999968404512397756899819713139279103676718220823604662072954165222953886040792245263534275889651780300603680299655102629955048185476147039123926235134524080252047 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 62552914855744961240200338260888313129623864609993998147329266866353423071920533864213039084310166192032751206205889079514676238465501584217295885520106187002546673942527 rfl
  have hInt19 : (-243361666999968404512397756899819713139279103676718220823604662072954165222953886040792245263534275889651780300603680299655102629955048185476147039123926235134524080252047 : Int) * 1099511627776 ≤ (-148661160431 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1737372377291248575560875466104336342773679858095204408130440016286604912609824648322272572595625780571415621432050255923051135786795820804542268631855893812997453326057472 rfl
  have hBridge20 : (rup (-q11EdgeS005G012082P06AtanPositive.lo)) = N3.frac (-148661160431) 1099511627776 := root129_rup_cert (-148661160431 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G012082P06AtanValue.lo = N3.frac (-74330580217) (549755813888) := by simp only [q11EdgeS005G012082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G012082P06AtanValue.hi = N3.frac (-148661160431) (1099511627776) := by simp only [q11EdgeS005G012082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-148661160434 : Int) * 549755813888 = (-74330580217 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G012082P06AtanPositive.hi)) = q11EdgeS005G012082P06AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-148661160431 : Int) * 1099511627776 = (-148661160431 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G012082P06AtanPositive.lo)) = q11EdgeS005G012082P06AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G012082P06 : EV := ⟨⟨((-9514211401 : Rat) / 549755813888), ((-9514211399 : Rat) / 549755813888)⟩, ⟨((32978502363 : Rat) / 274877906944), ((263828018911 : Rat) / 2199023255552)⟩, ⟨((-74330580217 : Rat) / 549755813888), ((-148661160431 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G012082P06AtU_exact : edge q11EdgeS005G012082P06U q11EdgeS005G012082Y = q11EdgeS005G012082P06 := by
  refine q11Edge082_exact q11EdgeS005G012082P06U q11EdgeS005G012082Y q11EdgeS005G012082P06LogArgument q11EdgeS005G012082P06AtanArgument q11EdgeS005G012082P06LogValue q11EdgeS005G012082P06AtanValue q11EdgeS005G012082P06
    q11EdgeS005G012082P06LogArgument_exact q11EdgeS005G012082P06AtanArgument_exact q11EdgeS005G012082P06LogValue_exact q11EdgeS005G012082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G012082P06U = N3.frac (-121636378297254635439) (800359831592118445000) := by simp only [q11EdgeS005G012082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (800359831592118445000 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-121636378297254635439 : Int) * 1 < (0 : Int) * 800359831592118445000 := by decide +kernel
  have hBridge19 : q11EdgeS005G012082P06U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (160071966318423689 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 160071966318423689 ≤ (178829029482500000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G012082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G012082P06LogValue.lo = N3.frac (32978502363) (137438953472) := by simp only [q11EdgeS005G012082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G012082P06LogValue.hi = N3.frac (263828018911) (1099511627776) := by simp only [q11EdgeS005G012082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (32978502363 : Int) * (274877906944 : Int) = (32978502363 : Int) * 2 * 137438953472 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P06LogValue.lo) = N3.frac (32978502363) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (263828018911 : Int) * (2199023255552 : Int) = (263828018911 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P06LogValue.hi) = N3.frac (263828018911) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G012082P06AtanValue.lo = N3.frac (-74330580217) (549755813888) := by simp only [q11EdgeS005G012082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G012082P06AtanValue.hi = N3.frac (-148661160431) (1099511627776) := by simp only [q11EdgeS005G012082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((263828018911 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1935195236641 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1935195236641) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1760009882480750762308287856640000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-121636378297254635439 : Int) * (-1935195236641 : Int) * (1760009882480750762308287856640000 : Int) = (235390139883109880869009789920399 : Int) * 800359831592118445000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G012082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P06LogValue.hi) - (1 : Rat))) = N3.frac (235390139883109880869009789920399) (1760009882480750762308287856640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (160071966318423689 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (2750015441376173066106699776 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (178829029482500000 : Int) * (-74330580217 : Int) * (2750015441376173066106699776 : Int) = (-415389547533663257740703125 : Int) * 160071966318423689 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G012082Y * q11EdgeS005G012082P06AtanValue.lo) = N3.frac (-415389547533663257740703125) (2750015441376173066106699776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1760009882480750762308287856640000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2750015441376173066106699776 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (1760009882480750762308287856640000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((235390139883109880869009789920399 : Int) * 2750015441376173066106699776 + (-415389547533663257740703125 : Int) * 1760009882480750762308287856640000) * (1760009882480750762308287856640000 : Int) = (-30459170538434604085040210079601 : Int) * 1760009882480750762308287856640000 * 2750015441376173066106699776 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G012082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G012082Y * q11EdgeS005G012082P06AtanValue.lo)) = N3.frac (-30459170538434604085040210079601) (1760009882480750762308287856640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((32978502363 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-241899404581 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P06LogValue.lo) - (1 : Rat)) = N3.frac (-241899404581) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (220001235310093845288535982080000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-121636378297254635439 : Int) * (-241899404581 : Int) * (220001235310093845288535982080000 : Int) = (29423767485495166939636321546059 : Int) * 800359831592118445000 * 274877906944 := by decide +kernel
  have hBridge67 : (q11EdgeS005G012082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P06LogValue.lo) - (1 : Rat))) = N3.frac (29423767485495166939636321546059) (220001235310093845288535982080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (160071966318423689 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (5500030882752346132213399552 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (178829029482500000 : Int) * (-148661160431 : Int) * (5500030882752346132213399552 : Int) = (-830779095050561293967421875 : Int) * 160071966318423689 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G012082Y * q11EdgeS005G012082P06AtanValue.hi) = N3.frac (-830779095050561293967421875) (5500030882752346132213399552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (220001235310093845288535982080000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (5500030882752346132213399552 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (220001235310093845288535982080000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((29423767485495166939636321546059 : Int) * 5500030882752346132213399552 + (-830779095050561293967421875 : Int) * 220001235310093845288535982080000) * (220001235310093845288535982080000 : Int) = (-3807396316527284819060553453941 : Int) * 220001235310093845288535982080000 * 5500030882752346132213399552 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G012082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G012082Y * q11EdgeS005G012082P06AtanValue.hi)) = N3.frac (-3807396316527284819060553453941) (220001235310093845288535982080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1760009882480750762308287856640000 : Nat) := by decide +kernel
  have hInt79 : (-19028422802 : Int) * 1760009882480750762308287856640000 ≤ (-30459170538434604085040210079601 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-30459170538434604085040210079601 : Int) * 1099511627776 < ((-19028422802 : Int)+1) * 1760009882480750762308287856640000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G012082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G012082Y * q11EdgeS005G012082P06AtanValue.lo))) = N3.frac (-19028422802) 1099511627776 := root129_rdn_cert (-19028422802 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (220001235310093845288535982080000 : Nat) := by decide +kernel
  have hInt83 : ((-19028422798 : Int)-1) * 220001235310093845288535982080000 < (-3807396316527284819060553453941 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-3807396316527284819060553453941 : Int) * 1099511627776 ≤ (-19028422798 : Int) * 220001235310093845288535982080000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G012082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G012082Y * q11EdgeS005G012082P06AtanValue.hi))) = N3.frac (-19028422798) 1099511627776 := root129_rup_cert (-19028422798 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G012082P06.g.lo = N3.frac (-9514211401) (549755813888) := by simp only [q11EdgeS005G012082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-19028422802 : Int) * 549755813888 = (-9514211401 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G012082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G012082Y * q11EdgeS005G012082P06AtanValue.lo))) = q11EdgeS005G012082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G012082P06.g.hi = N3.frac (-9514211399) (549755813888) := by simp only [q11EdgeS005G012082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-19028422798 : Int) * 549755813888 = (-9514211399 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G012082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G012082Y * q11EdgeS005G012082P06AtanValue.hi))) = q11EdgeS005G012082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G012082P06.l.lo = N3.frac (32978502363) (274877906944) := by simp only [q11EdgeS005G012082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (32978502363 : Int) * 274877906944 = (32978502363 : Int) * 274877906944 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P06LogValue.lo) = q11EdgeS005G012082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G012082P06.l.hi = N3.frac (263828018911) (2199023255552) := by simp only [q11EdgeS005G012082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (263828018911 : Int) * 2199023255552 = (263828018911 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P06LogValue.hi) = q11EdgeS005G012082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G012082P06.a.lo = N3.frac (-74330580217) (549755813888) := by simp only [q11EdgeS005G012082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-74330580217 : Int) * 549755813888 = (-74330580217 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G012082P06AtanValue.lo = q11EdgeS005G012082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G012082P06.a.hi = N3.frac (-148661160431) (1099511627776) := by simp only [q11EdgeS005G012082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-148661160431 : Int) * 1099511627776 = (-148661160431 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G012082P06AtanValue.hi = q11EdgeS005G012082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G012082P06_exact : edge (q11EdgeS005G012082X - pinnedEdge 6) q11EdgeS005G012082Y = q11EdgeS005G012082P06 := by
  rw [q11EdgeS005G012082P06U_exact]
  exact q11EdgeS005G012082P06AtU_exact

end Li2Lean.P0.Q11Data
end
