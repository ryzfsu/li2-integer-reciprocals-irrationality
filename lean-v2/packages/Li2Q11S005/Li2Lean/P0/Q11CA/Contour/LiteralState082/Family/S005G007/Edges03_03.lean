/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G007.Coordinates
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

def q11EdgeS005G007082P03U : Rat := ((521668662508568079 : Rat) / 976046616991011250)
def q11EdgeS005G007082P03LogArgument : Rat := ((1520356225524759350936822086977750241 : Rat) / 952666998539597810942963297626562500)
def q11EdgeS005G007082P03AtanArgument : Rat := ((521668662508568079 : Rat) / 1117236784250000000)
theorem q11EdgeS005G007082P03U_exact : q11EdgeS005G007082X - pinnedEdge 3 = q11EdgeS005G007082P03U := by
  have hBridge1 : q11EdgeS005G007082X = N3.frac (4526791192511800441) (3904186467964045000) := by simp only [q11EdgeS005G007082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (976046616991011250 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((4526791192511800441 : Int) * 32 - (20 : Int) * 3904186467964045000) * (976046616991011250 : Int) = (521668662508568079 : Int) * 3904186467964045000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G007082X - pinnedEdge 3) = N3.frac (521668662508568079) (976046616991011250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G007082P03U = N3.frac (521668662508568079) (976046616991011250) := by simp only [q11EdgeS005G007082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (976046616991011250 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (976046616991011250 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (521668662508568079 : Int) * 976046616991011250 = (521668662508568079 : Int) * 976046616991011250 := by decide +kernel
  have hBridge12 : (q11EdgeS005G007082X - pinnedEdge 3) = q11EdgeS005G007082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G007082P03LogArgument_exact : q11EdgeS005G007082P03U ^ 2 + q11EdgeS005G007082Y ^ 2 = q11EdgeS005G007082P03LogArgument := by
  have hBridge1 : q11EdgeS005G007082P03U = N3.frac (521668662508568079) (976046616991011250) := by simp only [q11EdgeS005G007082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (976046616991011250 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (976046616991011250 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (952666998539597810942963297626562500 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (521668662508568079 : Int) * (521668662508568079 : Int) * (952666998539597810942963297626562500 : Int) = (272138193443478302874322086977750241 : Int) * 976046616991011250 * 976046616991011250 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082P03U * q11EdgeS005G007082P03U) = N3.frac (272138193443478302874322086977750241) (952666998539597810942963297626562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P03U ^ 2) = (q11EdgeS005G007082P03U * q11EdgeS005G007082P03U) := pow_two q11EdgeS005G007082P03U
  have hBridge8 : (q11EdgeS005G007082P03U ^ 2) = N3.frac (272138193443478302874322086977750241) (952666998539597810942963297626562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082Y = N3.frac (893789427400000) (780837293592809) := by simp only [q11EdgeS005G007082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (780837293592809 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (780837293592809 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (609706879065342599003496510481 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (893789427400000 : Int) * (893789427400000 : Int) * (609706879065342599003496510481 : Int) = (798859540532019870760000000000 : Int) * 780837293592809 * 780837293592809 := by decide +kernel
  have hBridge14 : (q11EdgeS005G007082Y * q11EdgeS005G007082Y) = N3.frac (798859540532019870760000000000) (609706879065342599003496510481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G007082Y ^ 2) = (q11EdgeS005G007082Y * q11EdgeS005G007082Y) := pow_two q11EdgeS005G007082Y
  have hBridge16 : (q11EdgeS005G007082Y ^ 2) = N3.frac (798859540532019870760000000000) (609706879065342599003496510481) := hBridge15.trans hBridge14
  have hInt17 : (952666998539597810942963297626562500 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (609706879065342599003496510481 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (952666998539597810942963297626562500 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((272138193443478302874322086977750241 : Int) * 609706879065342599003496510481 + (798859540532019870760000000000 : Int) * 952666998539597810942963297626562500) * (952666998539597810942963297626562500 : Int) = (1520356225524759350936822086977750241 : Int) * 952666998539597810942963297626562500 * 609706879065342599003496510481 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G007082P03U ^ 2) + (q11EdgeS005G007082Y ^ 2)) = N3.frac (1520356225524759350936822086977750241) (952666998539597810942963297626562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G007082P03LogArgument = N3.frac (1520356225524759350936822086977750241) (952666998539597810942963297626562500) := by simp only [q11EdgeS005G007082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (952666998539597810942963297626562500 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (952666998539597810942963297626562500 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1520356225524759350936822086977750241 : Int) * 952666998539597810942963297626562500 = (1520356225524759350936822086977750241 : Int) * 952666998539597810942963297626562500 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G007082P03U ^ 2) + (q11EdgeS005G007082Y ^ 2)) = q11EdgeS005G007082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G007082P03AtanArgument_exact : q11EdgeS005G007082P03U / q11EdgeS005G007082Y = q11EdgeS005G007082P03AtanArgument := by
  have hBridge1 : q11EdgeS005G007082P03U = N3.frac (521668662508568079) (976046616991011250) := by simp only [q11EdgeS005G007082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082Y = N3.frac (893789427400000) (780837293592809) := by simp only [q11EdgeS005G007082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (976046616991011250 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (780837293592809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1117236784250000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (893789427400000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (521668662508568079 : Int) * 780837293592809 * (1117236784250000000 : Int) = (521668662508568079 : Int) * 976046616991011250 * (893789427400000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082P03U / q11EdgeS005G007082Y) = N3.frac (521668662508568079) (1117236784250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G007082P03AtanArgument = N3.frac (521668662508568079) (1117236784250000000) := by simp only [q11EdgeS005G007082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1117236784250000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1117236784250000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (521668662508568079 : Int) * 1117236784250000000 = (521668662508568079 : Int) * 1117236784250000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G007082P03U / q11EdgeS005G007082Y) = q11EdgeS005G007082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G007082P03LogK : Int := 1
def q11EdgeS005G007082P03LogDown : Rat := ((109669049553 : Rat) / 137438953472)
def q11EdgeS005G007082P03LogUp : Rat := ((877352396425 : Rat) / 1099511627776)
def q11EdgeS005G007082P03LogY : Rat := ((-27769903919 : Rat) / 247108003025)
theorem q11EdgeS005G007082P03LogK_exact : logRed q11EdgeS005G007082P03LogArgument = q11EdgeS005G007082P03LogK := by
  have hBridge1 : q11EdgeS005G007082P03LogArgument = N3.frac (1520356225524759350936822086977750241) (952666998539597810942963297626562500) := by simp only [q11EdgeS005G007082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (952666998539597810942963297626562500 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-339633433477329261923743991828594139 : Int) * 1520356225524759350936822086977750241 + (542019200597032107663305313633832783 : Int) * 952666998539597810942963297626562500 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G007082P03LogArgument.num = (1520356225524759350936822086977750241 : Int) ∧ q11EdgeS005G007082P03LogArgument.den = (952666998539597810942963297626562500 : Nat) := N3.canonical hInt2 (-339633433477329261923743991828594139) (542019200597032107663305313633832783) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 120 ≤ 1520356225524759350936822086977750241 := by decide +kernel
  have hInt6 : (1520356225524759350936822086977750241 : Nat) < 2 ^ (120 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 1520356225524759350936822086977750241 = 120 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 119 ≤ 952666998539597810942963297626562500 := by decide +kernel
  have hInt9 : (952666998539597810942963297626562500 : Nat) < 2 ^ (119 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 952666998539597810942963297626562500 = 119 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (952666998539597810942963297626562500 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1905333997079195621885926595253125000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1520356225524759350936822086977750241 : Int) * 1 * (1905333997079195621885926595253125000 : Int) = (1520356225524759350936822086977750241 : Int) * 952666998539597810942963297626562500 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G007082P03LogArgument / pow2z (1 : Int)) = N3.frac (1520356225524759350936822086977750241) (1905333997079195621885926595253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1905333997079195621885926595253125000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (1520356225524759350936822086977750241 : Int) * 3 ≤ (4 : Int) * 1905333997079195621885926595253125000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G007082P03LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (1905333997079195621885926595253125000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 1905333997079195621885926595253125000 ≤ (1520356225524759350936822086977750241 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G007082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (120 : Int) - 119 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G007082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G007082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1520356225524759350936822086977750241 : Int) - (Nat.log2 952666998539597810942963297626562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G007082P03LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G007082P03LogDown_exact : rdn (q11EdgeS005G007082P03LogArgument / pow2z q11EdgeS005G007082P03LogK) = q11EdgeS005G007082P03LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G007082P03LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G007082P03LogK]
  have hBridge8 : pow2z q11EdgeS005G007082P03LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082P03LogArgument = N3.frac (1520356225524759350936822086977750241) (952666998539597810942963297626562500) := by simp only [q11EdgeS005G007082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (952666998539597810942963297626562500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1905333997079195621885926595253125000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1520356225524759350936822086977750241 : Int) * 1 * (1905333997079195621885926595253125000 : Int) = (1520356225524759350936822086977750241 : Int) * 952666998539597810942963297626562500 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082P03LogArgument / pow2z q11EdgeS005G007082P03LogK) = N3.frac (1520356225524759350936822086977750241) (1905333997079195621885926595253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1905333997079195621885926595253125000 : Nat) := by decide +kernel
  have hInt17 : (877352396424 : Int) * 1905333997079195621885926595253125000 ≤ (1520356225524759350936822086977750241 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1520356225524759350936822086977750241 : Int) * 1099511627776 < ((877352396424 : Int)+1) * 1905333997079195621885926595253125000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G007082P03LogArgument / pow2z q11EdgeS005G007082P03LogK)) = N3.frac (877352396424) 1099511627776 := root129_rdn_cert (877352396424 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G007082P03LogDown = N3.frac (109669049553) (137438953472) := by simp only [q11EdgeS005G007082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (877352396424 : Int) * 137438953472 = (109669049553 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G007082P03LogArgument / pow2z q11EdgeS005G007082P03LogK)) = q11EdgeS005G007082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G007082P03LogUp_exact : rup (q11EdgeS005G007082P03LogArgument / pow2z q11EdgeS005G007082P03LogK) = q11EdgeS005G007082P03LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G007082P03LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G007082P03LogK]
  have hBridge8 : pow2z q11EdgeS005G007082P03LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082P03LogArgument = N3.frac (1520356225524759350936822086977750241) (952666998539597810942963297626562500) := by simp only [q11EdgeS005G007082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (952666998539597810942963297626562500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1905333997079195621885926595253125000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1520356225524759350936822086977750241 : Int) * 1 * (1905333997079195621885926595253125000 : Int) = (1520356225524759350936822086977750241 : Int) * 952666998539597810942963297626562500 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082P03LogArgument / pow2z q11EdgeS005G007082P03LogK) = N3.frac (1520356225524759350936822086977750241) (1905333997079195621885926595253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1905333997079195621885926595253125000 : Nat) := by decide +kernel
  have hInt17 : ((877352396425 : Int)-1) * 1905333997079195621885926595253125000 < (1520356225524759350936822086977750241 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1520356225524759350936822086977750241 : Int) * 1099511627776 ≤ (877352396425 : Int) * 1905333997079195621885926595253125000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G007082P03LogArgument / pow2z q11EdgeS005G007082P03LogK)) = N3.frac (877352396425) 1099511627776 := root129_rup_cert (877352396425 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G007082P03LogUp = N3.frac (877352396425) (1099511627776) := by simp only [q11EdgeS005G007082P03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (877352396425 : Int) * 1099511627776 = (877352396425 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G007082P03LogArgument / pow2z q11EdgeS005G007082P03LogK)) = q11EdgeS005G007082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G007082P03LogY_exact : logCoordinate q11EdgeS005G007082P03LogDown = q11EdgeS005G007082P03LogY := by
  have hBridge1 : q11EdgeS005G007082P03LogDown = N3.frac (109669049553) (137438953472) := by simp only [q11EdgeS005G007082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((109669049553 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-27769903919 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G007082P03LogDown - (1 : Rat)) = N3.frac (-27769903919) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((109669049553 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (247108003025 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G007082P03LogDown + (1 : Rat)) = N3.frac (247108003025) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (247108003025 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (247108003025 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-27769903919 : Int) * 137438953472 * (247108003025 : Int) = (-27769903919 : Int) * 137438953472 * (247108003025 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G007082P03LogDown - (1 : Rat)) / (q11EdgeS005G007082P03LogDown + (1 : Rat))) = N3.frac (-27769903919) (247108003025) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G007082P03LogDown = ((q11EdgeS005G007082P03LogDown - (1 : Rat)) / (q11EdgeS005G007082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G007082P03LogDown = N3.frac (-27769903919) (247108003025) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G007082P03LogY = N3.frac (-27769903919) (247108003025) := by simp only [q11EdgeS005G007082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (247108003025 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (247108003025 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-27769903919 : Int) * 247108003025 = (-27769903919 : Int) * 247108003025 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G007082P03LogDown = q11EdgeS005G007082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G007082P03LogH0 : Rat := ((590798915356168976043011156556166655515492638213422489644497007344960738255414786383423179860141303828696009409742588 : Rat) / 588303381645145026822523338811127224419295921385632141067525726082642644964716601450798560059935758237171173095703125)
def q11EdgeS005G007082P03LogH1 : Rat := ((3236046001657628970140308802555522056263454670939334260648864506267999652282626016268056934983 : Rat) / 9634467648169733114859397820944674592545248845102216028495331237234629683408323299102783203125)
def q11EdgeS005G007082P03LogH2 : Rat := ((31843644310154122085914081137850781389670483155574662182579733981096928 : Rat) / 157780780732650153329645449194490224281472775943961212120026282470703125)
def q11EdgeS005G007082P03LogH3 : Rat := ((372795974788860337248833517819797180880280085423 : Rat) / 2583928420096351091759012263395343182868958203125)
def q11EdgeS005G007082P03LogH4 : Rat := ((678626524822071924683924 : Rat) / 6045174150741337505911875)
def q11EdgeS005G007082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G007082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G007082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G007082P03LogP1 : Rat := ((771167563670491558561 : Rat) / 61062365159003409150625)
def q11EdgeS005G007082P03LogP2 : Rat := ((594699411257481651904675243787558892390721 : Rat) / 3728612438811473436881691577771057983937890625)
def q11EdgeS005G007082P03LogP3 : Rat := ((458612896095707826145880697715509259173604551923552406664512481 : Rat) / 227677894275108446363124746312395706033871249558385587474785400390625)
def q11EdgeS005G007082P03LogP4 : Rat := ((353667389749995294528331592321045717462081931597729474641763752224105259834926899841 : Rat) / 13902550718859643744385855441478606915649709733192230921349684325013895647053857574462890625)
def q11EdgeS005G007082P03LogP5 : Rat := ((272736819303206049908555689676847624253173070679039503029598279165802988453078125453967068140896033088801 : Rat) / 848922628636572910277811455715912300749344763904231083791523414260667597351683407576909899076386375522613525390625)
def q11EdgeS005G007082P03LogP6 : Rat := ((210325788465292502646413718485190695817552993955601764541329828794088195055080218515919891373996399651615099730735409404775361 : Rat) / 51837223541547459454821060259713326345024205365747345760266533537322765140025102465675128374077884648452331498969516267836093902587890625)
theorem q11EdgeS005G007082P03LogH6_exact : hsum (q11EdgeS005G007082P03LogY ^ 2) 6 0 = q11EdgeS005G007082P03LogH6 := by
  have hBridge1 : q11EdgeS005G007082P03LogY = N3.frac (-27769903919) (247108003025) := by simp only [q11EdgeS005G007082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (247108003025 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (247108003025 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (61062365159003409150625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-27769903919 : Int) * (-27769903919 : Int) * (61062365159003409150625 : Int) = (771167563670491558561 : Int) * 247108003025 * 247108003025 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082P03LogY * q11EdgeS005G007082P03LogY) = N3.frac (771167563670491558561) (61062365159003409150625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P03LogY ^ 2) = (q11EdgeS005G007082P03LogY * q11EdgeS005G007082P03LogY) := pow_two q11EdgeS005G007082P03LogY
  have hBridge8 : (q11EdgeS005G007082P03LogY ^ 2) = N3.frac (771167563670491558561) (61062365159003409150625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082P03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G007082P03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G007082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G007082P03LogH5_exact : hsum (q11EdgeS005G007082P03LogY ^ 2) 5 1 = q11EdgeS005G007082P03LogH5 := by
  have hBridge1 : q11EdgeS005G007082P03LogY = N3.frac (-27769903919) (247108003025) := by simp only [q11EdgeS005G007082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (247108003025 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (247108003025 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (61062365159003409150625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-27769903919 : Int) * (-27769903919 : Int) * (61062365159003409150625 : Int) = (771167563670491558561 : Int) * 247108003025 * 247108003025 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082P03LogY * q11EdgeS005G007082P03LogY) = N3.frac (771167563670491558561) (61062365159003409150625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P03LogY ^ 2) = (q11EdgeS005G007082P03LogY * q11EdgeS005G007082P03LogY) := pow_two q11EdgeS005G007082P03LogY
  have hBridge8 : (q11EdgeS005G007082P03LogY ^ 2) = N3.frac (771167563670491558561) (61062365159003409150625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082P03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G007082P03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G007082P03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G007082P03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (61062365159003409150625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (771167563670491558561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 61062365159003409150625 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G007082P03LogY ^ 2) * q11EdgeS005G007082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G007082P03LogY ^ 2) * q11EdgeS005G007082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G007082P03LogY ^ 2) * q11EdgeS005G007082P03LogH6)) = q11EdgeS005G007082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G007082P03LogY ^ 2) 5 0 q11EdgeS005G007082P03LogH6 q11EdgeS005G007082P03LogH5 q11EdgeS005G007082P03LogH6_exact hBridge32
theorem q11EdgeS005G007082P03LogH4_exact : hsum (q11EdgeS005G007082P03LogY ^ 2) 4 2 = q11EdgeS005G007082P03LogH4 := by
  have hBridge1 : q11EdgeS005G007082P03LogY = N3.frac (-27769903919) (247108003025) := by simp only [q11EdgeS005G007082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (247108003025 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (247108003025 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (61062365159003409150625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-27769903919 : Int) * (-27769903919 : Int) * (61062365159003409150625 : Int) = (771167563670491558561 : Int) * 247108003025 * 247108003025 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082P03LogY * q11EdgeS005G007082P03LogY) = N3.frac (771167563670491558561) (61062365159003409150625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P03LogY ^ 2) = (q11EdgeS005G007082P03LogY * q11EdgeS005G007082P03LogY) := pow_two q11EdgeS005G007082P03LogY
  have hBridge8 : (q11EdgeS005G007082P03LogY ^ 2) = N3.frac (771167563670491558561) (61062365159003409150625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082P03LogH4 = N3.frac (678626524822071924683924) (6045174150741337505911875) := by simp only [q11EdgeS005G007082P03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G007082P03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G007082P03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (61062365159003409150625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (671686016749037500656875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (771167563670491558561 : Int) * (1 : Int) * (671686016749037500656875 : Int) = (771167563670491558561 : Int) * 61062365159003409150625 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G007082P03LogY ^ 2) * q11EdgeS005G007082P03LogH5) = N3.frac (771167563670491558561) (671686016749037500656875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (671686016749037500656875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (6045174150741337505911875 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 671686016749037500656875 + (771167563670491558561 : Int) * 9) * (6045174150741337505911875 : Int) = (678626524822071924683924 : Int) * 9 * 671686016749037500656875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G007082P03LogY ^ 2) * q11EdgeS005G007082P03LogH5)) = N3.frac (678626524822071924683924) (6045174150741337505911875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6045174150741337505911875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (6045174150741337505911875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (678626524822071924683924 : Int) * 6045174150741337505911875 = (678626524822071924683924 : Int) * 6045174150741337505911875 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G007082P03LogY ^ 2) * q11EdgeS005G007082P03LogH5)) = q11EdgeS005G007082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G007082P03LogY ^ 2) 4 1 q11EdgeS005G007082P03LogH5 q11EdgeS005G007082P03LogH4 q11EdgeS005G007082P03LogH5_exact hBridge32
theorem q11EdgeS005G007082P03LogH3_exact : hsum (q11EdgeS005G007082P03LogY ^ 2) 3 3 = q11EdgeS005G007082P03LogH3 := by
  have hBridge1 : q11EdgeS005G007082P03LogY = N3.frac (-27769903919) (247108003025) := by simp only [q11EdgeS005G007082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (247108003025 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (247108003025 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (61062365159003409150625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-27769903919 : Int) * (-27769903919 : Int) * (61062365159003409150625 : Int) = (771167563670491558561 : Int) * 247108003025 * 247108003025 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082P03LogY * q11EdgeS005G007082P03LogY) = N3.frac (771167563670491558561) (61062365159003409150625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P03LogY ^ 2) = (q11EdgeS005G007082P03LogY * q11EdgeS005G007082P03LogY) := pow_two q11EdgeS005G007082P03LogY
  have hBridge8 : (q11EdgeS005G007082P03LogY ^ 2) = N3.frac (771167563670491558561) (61062365159003409150625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082P03LogH3 = N3.frac (372795974788860337248833517819797180880280085423) (2583928420096351091759012263395343182868958203125) := by simp only [q11EdgeS005G007082P03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G007082P03LogH4 = N3.frac (678626524822071924683924) (6045174150741337505911875) := by simp only [q11EdgeS005G007082P03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (61062365159003409150625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (6045174150741337505911875 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (369132631442335870251287466199334740409851171875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (771167563670491558561 : Int) * (678626524822071924683924 : Int) * (369132631442335870251287466199334740409851171875 : Int) = (523334763789209571078007374351777210061273364 : Int) * 61062365159003409150625 * 6045174150741337505911875 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G007082P03LogY ^ 2) * q11EdgeS005G007082P03LogH4) = N3.frac (523334763789209571078007374351777210061273364) (369132631442335870251287466199334740409851171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (369132631442335870251287466199334740409851171875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2583928420096351091759012263395343182868958203125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 369132631442335870251287466199334740409851171875 + (523334763789209571078007374351777210061273364 : Int) * 7) * (2583928420096351091759012263395343182868958203125 : Int) = (372795974788860337248833517819797180880280085423 : Int) * 7 * 369132631442335870251287466199334740409851171875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G007082P03LogY ^ 2) * q11EdgeS005G007082P03LogH4)) = N3.frac (372795974788860337248833517819797180880280085423) (2583928420096351091759012263395343182868958203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2583928420096351091759012263395343182868958203125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2583928420096351091759012263395343182868958203125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (372795974788860337248833517819797180880280085423 : Int) * 2583928420096351091759012263395343182868958203125 = (372795974788860337248833517819797180880280085423 : Int) * 2583928420096351091759012263395343182868958203125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G007082P03LogY ^ 2) * q11EdgeS005G007082P03LogH4)) = q11EdgeS005G007082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G007082P03LogY ^ 2) 3 2 q11EdgeS005G007082P03LogH4 q11EdgeS005G007082P03LogH3 q11EdgeS005G007082P03LogH4_exact hBridge32
theorem q11EdgeS005G007082P03LogH2_exact : hsum (q11EdgeS005G007082P03LogY ^ 2) 2 4 = q11EdgeS005G007082P03LogH2 := by
  have hBridge1 : q11EdgeS005G007082P03LogY = N3.frac (-27769903919) (247108003025) := by simp only [q11EdgeS005G007082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (247108003025 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (247108003025 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (61062365159003409150625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-27769903919 : Int) * (-27769903919 : Int) * (61062365159003409150625 : Int) = (771167563670491558561 : Int) * 247108003025 * 247108003025 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082P03LogY * q11EdgeS005G007082P03LogY) = N3.frac (771167563670491558561) (61062365159003409150625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P03LogY ^ 2) = (q11EdgeS005G007082P03LogY * q11EdgeS005G007082P03LogY) := pow_two q11EdgeS005G007082P03LogY
  have hBridge8 : (q11EdgeS005G007082P03LogY ^ 2) = N3.frac (771167563670491558561) (61062365159003409150625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082P03LogH2 = N3.frac (31843644310154122085914081137850781389670483155574662182579733981096928) (157780780732650153329645449194490224281472775943961212120026282470703125) := by simp only [q11EdgeS005G007082P03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G007082P03LogH3 = N3.frac (372795974788860337248833517819797180880280085423) (2583928420096351091759012263395343182868958203125) := by simp only [q11EdgeS005G007082P03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (61062365159003409150625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2583928420096351091759012263395343182868958203125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (157780780732650153329645449194490224281472775943961212120026282470703125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (771167563670491558561 : Int) * (372795974788860337248833517819797180880280085423 : Int) * (157780780732650153329645449194490224281472775943961212120026282470703125 : Int) = (287488163624091419984991298952736533375927966782419758574477486956303 : Int) * 61062365159003409150625 * 2583928420096351091759012263395343182868958203125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G007082P03LogY ^ 2) * q11EdgeS005G007082P03LogH3) = N3.frac (287488163624091419984991298952736533375927966782419758574477486956303) (157780780732650153329645449194490224281472775943961212120026282470703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (157780780732650153329645449194490224281472775943961212120026282470703125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (157780780732650153329645449194490224281472775943961212120026282470703125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 157780780732650153329645449194490224281472775943961212120026282470703125 + (287488163624091419984991298952736533375927966782419758574477486956303 : Int) * 5) * (157780780732650153329645449194490224281472775943961212120026282470703125 : Int) = (31843644310154122085914081137850781389670483155574662182579733981096928 : Int) * 5 * 157780780732650153329645449194490224281472775943961212120026282470703125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G007082P03LogY ^ 2) * q11EdgeS005G007082P03LogH3)) = N3.frac (31843644310154122085914081137850781389670483155574662182579733981096928) (157780780732650153329645449194490224281472775943961212120026282470703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (157780780732650153329645449194490224281472775943961212120026282470703125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (157780780732650153329645449194490224281472775943961212120026282470703125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (31843644310154122085914081137850781389670483155574662182579733981096928 : Int) * 157780780732650153329645449194490224281472775943961212120026282470703125 = (31843644310154122085914081137850781389670483155574662182579733981096928 : Int) * 157780780732650153329645449194490224281472775943961212120026282470703125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G007082P03LogY ^ 2) * q11EdgeS005G007082P03LogH3)) = q11EdgeS005G007082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G007082P03LogY ^ 2) 2 3 q11EdgeS005G007082P03LogH3 q11EdgeS005G007082P03LogH2 q11EdgeS005G007082P03LogH3_exact hBridge32
theorem q11EdgeS005G007082P03LogH1_exact : hsum (q11EdgeS005G007082P03LogY ^ 2) 1 5 = q11EdgeS005G007082P03LogH1 := by
  have hBridge1 : q11EdgeS005G007082P03LogY = N3.frac (-27769903919) (247108003025) := by simp only [q11EdgeS005G007082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (247108003025 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (247108003025 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (61062365159003409150625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-27769903919 : Int) * (-27769903919 : Int) * (61062365159003409150625 : Int) = (771167563670491558561 : Int) * 247108003025 * 247108003025 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082P03LogY * q11EdgeS005G007082P03LogY) = N3.frac (771167563670491558561) (61062365159003409150625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P03LogY ^ 2) = (q11EdgeS005G007082P03LogY * q11EdgeS005G007082P03LogY) := pow_two q11EdgeS005G007082P03LogY
  have hBridge8 : (q11EdgeS005G007082P03LogY ^ 2) = N3.frac (771167563670491558561) (61062365159003409150625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082P03LogH1 = N3.frac (3236046001657628970140308802555522056263454670939334260648864506267999652282626016268056934983) (9634467648169733114859397820944674592545248845102216028495331237234629683408323299102783203125) := by simp only [q11EdgeS005G007082P03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G007082P03LogH2 = N3.frac (31843644310154122085914081137850781389670483155574662182579733981096928) (157780780732650153329645449194490224281472775943961212120026282470703125) := by simp only [q11EdgeS005G007082P03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (61062365159003409150625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (157780780732650153329645449194490224281472775943961212120026282470703125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9634467648169733114859397820944674592545248845102216028495331237234629683408323299102783203125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (771167563670491558561 : Int) * (31843644310154122085914081137850781389670483155574662182579733981096928 : Int) * (9634467648169733114859397820944674592545248845102216028495331237234629683408323299102783203125 : Int) = (24556785601051265187176195573963858748371722571928917817087427189789757813184916567129200608 : Int) * 61062365159003409150625 * 157780780732650153329645449194490224281472775943961212120026282470703125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G007082P03LogY ^ 2) * q11EdgeS005G007082P03LogH2) = N3.frac (24556785601051265187176195573963858748371722571928917817087427189789757813184916567129200608) (9634467648169733114859397820944674592545248845102216028495331237234629683408323299102783203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (9634467648169733114859397820944674592545248845102216028495331237234629683408323299102783203125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (9634467648169733114859397820944674592545248845102216028495331237234629683408323299102783203125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 9634467648169733114859397820944674592545248845102216028495331237234629683408323299102783203125 + (24556785601051265187176195573963858748371722571928917817087427189789757813184916567129200608 : Int) * 3) * (9634467648169733114859397820944674592545248845102216028495331237234629683408323299102783203125 : Int) = (3236046001657628970140308802555522056263454670939334260648864506267999652282626016268056934983 : Int) * 3 * 9634467648169733114859397820944674592545248845102216028495331237234629683408323299102783203125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G007082P03LogY ^ 2) * q11EdgeS005G007082P03LogH2)) = N3.frac (3236046001657628970140308802555522056263454670939334260648864506267999652282626016268056934983) (9634467648169733114859397820944674592545248845102216028495331237234629683408323299102783203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9634467648169733114859397820944674592545248845102216028495331237234629683408323299102783203125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (9634467648169733114859397820944674592545248845102216028495331237234629683408323299102783203125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3236046001657628970140308802555522056263454670939334260648864506267999652282626016268056934983 : Int) * 9634467648169733114859397820944674592545248845102216028495331237234629683408323299102783203125 = (3236046001657628970140308802555522056263454670939334260648864506267999652282626016268056934983 : Int) * 9634467648169733114859397820944674592545248845102216028495331237234629683408323299102783203125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G007082P03LogY ^ 2) * q11EdgeS005G007082P03LogH2)) = q11EdgeS005G007082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G007082P03LogY ^ 2) 1 4 q11EdgeS005G007082P03LogH2 q11EdgeS005G007082P03LogH1 q11EdgeS005G007082P03LogH2_exact hBridge32
theorem q11EdgeS005G007082P03LogH0_exact : hsum (q11EdgeS005G007082P03LogY ^ 2) 0 6 = q11EdgeS005G007082P03LogH0 := by
  have hBridge1 : q11EdgeS005G007082P03LogY = N3.frac (-27769903919) (247108003025) := by simp only [q11EdgeS005G007082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (247108003025 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (247108003025 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (61062365159003409150625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-27769903919 : Int) * (-27769903919 : Int) * (61062365159003409150625 : Int) = (771167563670491558561 : Int) * 247108003025 * 247108003025 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082P03LogY * q11EdgeS005G007082P03LogY) = N3.frac (771167563670491558561) (61062365159003409150625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P03LogY ^ 2) = (q11EdgeS005G007082P03LogY * q11EdgeS005G007082P03LogY) := pow_two q11EdgeS005G007082P03LogY
  have hBridge8 : (q11EdgeS005G007082P03LogY ^ 2) = N3.frac (771167563670491558561) (61062365159003409150625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082P03LogH0 = N3.frac (590798915356168976043011156556166655515492638213422489644497007344960738255414786383423179860141303828696009409742588) (588303381645145026822523338811127224419295921385632141067525726082642644964716601450798560059935758237171173095703125) := by simp only [q11EdgeS005G007082P03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G007082P03LogH1 = N3.frac (3236046001657628970140308802555522056263454670939334260648864506267999652282626016268056934983) (9634467648169733114859397820944674592545248845102216028495331237234629683408323299102783203125) := by simp only [q11EdgeS005G007082P03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (61062365159003409150625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (9634467648169733114859397820944674592545248845102216028495331237234629683408323299102783203125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (588303381645145026822523338811127224419295921385632141067525726082642644964716601450798560059935758237171173095703125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (771167563670491558561 : Int) * (3236046001657628970140308802555522056263454670939334260648864506267999652282626016268056934983 : Int) * (588303381645145026822523338811127224419295921385632141067525726082642644964716601450798560059935758237171173095703125 : Int) = (2495533711023949220487817745039431096196716827790348576971281262318093290698184932624619800205545591524836314039463 : Int) * 61062365159003409150625 * 9634467648169733114859397820944674592545248845102216028495331237234629683408323299102783203125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G007082P03LogY ^ 2) * q11EdgeS005G007082P03LogH1) = N3.frac (2495533711023949220487817745039431096196716827790348576971281262318093290698184932624619800205545591524836314039463) (588303381645145026822523338811127224419295921385632141067525726082642644964716601450798560059935758237171173095703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (588303381645145026822523338811127224419295921385632141067525726082642644964716601450798560059935758237171173095703125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (588303381645145026822523338811127224419295921385632141067525726082642644964716601450798560059935758237171173095703125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 588303381645145026822523338811127224419295921385632141067525726082642644964716601450798560059935758237171173095703125 + (2495533711023949220487817745039431096196716827790348576971281262318093290698184932624619800205545591524836314039463 : Int) * 1) * (588303381645145026822523338811127224419295921385632141067525726082642644964716601450798560059935758237171173095703125 : Int) = (590798915356168976043011156556166655515492638213422489644497007344960738255414786383423179860141303828696009409742588 : Int) * 1 * 588303381645145026822523338811127224419295921385632141067525726082642644964716601450798560059935758237171173095703125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G007082P03LogY ^ 2) * q11EdgeS005G007082P03LogH1)) = N3.frac (590798915356168976043011156556166655515492638213422489644497007344960738255414786383423179860141303828696009409742588) (588303381645145026822523338811127224419295921385632141067525726082642644964716601450798560059935758237171173095703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (588303381645145026822523338811127224419295921385632141067525726082642644964716601450798560059935758237171173095703125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (588303381645145026822523338811127224419295921385632141067525726082642644964716601450798560059935758237171173095703125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (590798915356168976043011156556166655515492638213422489644497007344960738255414786383423179860141303828696009409742588 : Int) * 588303381645145026822523338811127224419295921385632141067525726082642644964716601450798560059935758237171173095703125 = (590798915356168976043011156556166655515492638213422489644497007344960738255414786383423179860141303828696009409742588 : Int) * 588303381645145026822523338811127224419295921385632141067525726082642644964716601450798560059935758237171173095703125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G007082P03LogY ^ 2) * q11EdgeS005G007082P03LogH1)) = q11EdgeS005G007082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G007082P03LogY ^ 2) 0 5 q11EdgeS005G007082P03LogH1 q11EdgeS005G007082P03LogH0 q11EdgeS005G007082P03LogH1_exact hBridge32
theorem q11EdgeS005G007082P03LogP0_exact : (q11EdgeS005G007082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G007082P03LogP0 := by
  have hBridge1 : q11EdgeS005G007082P03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G007082P03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G007082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G007082P03LogP1_exact : (q11EdgeS005G007082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G007082P03LogP1 := by
  have hBridge1 : q11EdgeS005G007082P03LogP1 = N3.frac (771167563670491558561) (61062365159003409150625) := by simp only [q11EdgeS005G007082P03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082P03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G007082P03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082P03LogY = N3.frac (-27769903919) (247108003025) := by simp only [q11EdgeS005G007082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (247108003025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (247108003025 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (61062365159003409150625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-27769903919 : Int) * (-27769903919 : Int) * (61062365159003409150625 : Int) = (771167563670491558561 : Int) * 247108003025 * 247108003025 := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082P03LogY * q11EdgeS005G007082P03LogY) = N3.frac (771167563670491558561) (61062365159003409150625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P03LogY ^ 2) = (q11EdgeS005G007082P03LogY * q11EdgeS005G007082P03LogY) := pow_two q11EdgeS005G007082P03LogY
  have hBridge10 : (q11EdgeS005G007082P03LogY ^ 2) = N3.frac (771167563670491558561) (61062365159003409150625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (61062365159003409150625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (61062365159003409150625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (771167563670491558561 : Int) * (61062365159003409150625 : Int) = (771167563670491558561 : Int) * 1 * 61062365159003409150625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082P03LogP0 * (q11EdgeS005G007082P03LogY ^ 2)) = N3.frac (771167563670491558561) (61062365159003409150625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (61062365159003409150625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (61062365159003409150625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (771167563670491558561 : Int) * 61062365159003409150625 = (771167563670491558561 : Int) * 61062365159003409150625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G007082P03LogP0 * (q11EdgeS005G007082P03LogY ^ 2)) = q11EdgeS005G007082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P03LogY ^ 2) 0 q11EdgeS005G007082P03LogP0 q11EdgeS005G007082P03LogP1 q11EdgeS005G007082P03LogP0_exact hBridge19
theorem q11EdgeS005G007082P03LogP2_exact : (q11EdgeS005G007082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G007082P03LogP2 := by
  have hBridge1 : q11EdgeS005G007082P03LogP2 = N3.frac (594699411257481651904675243787558892390721) (3728612438811473436881691577771057983937890625) := by simp only [q11EdgeS005G007082P03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082P03LogP1 = N3.frac (771167563670491558561) (61062365159003409150625) := by simp only [q11EdgeS005G007082P03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082P03LogY = N3.frac (-27769903919) (247108003025) := by simp only [q11EdgeS005G007082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (247108003025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (247108003025 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (61062365159003409150625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-27769903919 : Int) * (-27769903919 : Int) * (61062365159003409150625 : Int) = (771167563670491558561 : Int) * 247108003025 * 247108003025 := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082P03LogY * q11EdgeS005G007082P03LogY) = N3.frac (771167563670491558561) (61062365159003409150625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P03LogY ^ 2) = (q11EdgeS005G007082P03LogY * q11EdgeS005G007082P03LogY) := pow_two q11EdgeS005G007082P03LogY
  have hBridge10 : (q11EdgeS005G007082P03LogY ^ 2) = N3.frac (771167563670491558561) (61062365159003409150625) := hBridge9.trans hBridge8
  have hInt11 : (61062365159003409150625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (61062365159003409150625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3728612438811473436881691577771057983937890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (771167563670491558561 : Int) * (771167563670491558561 : Int) * (3728612438811473436881691577771057983937890625 : Int) = (594699411257481651904675243787558892390721 : Int) * 61062365159003409150625 * 61062365159003409150625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082P03LogP1 * (q11EdgeS005G007082P03LogY ^ 2)) = N3.frac (594699411257481651904675243787558892390721) (3728612438811473436881691577771057983937890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3728612438811473436881691577771057983937890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3728612438811473436881691577771057983937890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (594699411257481651904675243787558892390721 : Int) * 3728612438811473436881691577771057983937890625 = (594699411257481651904675243787558892390721 : Int) * 3728612438811473436881691577771057983937890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G007082P03LogP1 * (q11EdgeS005G007082P03LogY ^ 2)) = q11EdgeS005G007082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P03LogY ^ 2) 1 q11EdgeS005G007082P03LogP1 q11EdgeS005G007082P03LogP2 q11EdgeS005G007082P03LogP1_exact hBridge19
theorem q11EdgeS005G007082P03LogP3_exact : (q11EdgeS005G007082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G007082P03LogP3 := by
  have hBridge1 : q11EdgeS005G007082P03LogP3 = N3.frac (458612896095707826145880697715509259173604551923552406664512481) (227677894275108446363124746312395706033871249558385587474785400390625) := by simp only [q11EdgeS005G007082P03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082P03LogP2 = N3.frac (594699411257481651904675243787558892390721) (3728612438811473436881691577771057983937890625) := by simp only [q11EdgeS005G007082P03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082P03LogY = N3.frac (-27769903919) (247108003025) := by simp only [q11EdgeS005G007082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (247108003025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (247108003025 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (61062365159003409150625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-27769903919 : Int) * (-27769903919 : Int) * (61062365159003409150625 : Int) = (771167563670491558561 : Int) * 247108003025 * 247108003025 := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082P03LogY * q11EdgeS005G007082P03LogY) = N3.frac (771167563670491558561) (61062365159003409150625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P03LogY ^ 2) = (q11EdgeS005G007082P03LogY * q11EdgeS005G007082P03LogY) := pow_two q11EdgeS005G007082P03LogY
  have hBridge10 : (q11EdgeS005G007082P03LogY ^ 2) = N3.frac (771167563670491558561) (61062365159003409150625) := hBridge9.trans hBridge8
  have hInt11 : (3728612438811473436881691577771057983937890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (61062365159003409150625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (227677894275108446363124746312395706033871249558385587474785400390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (594699411257481651904675243787558892390721 : Int) * (771167563670491558561 : Int) * (227677894275108446363124746312395706033871249558385587474785400390625 : Int) = (458612896095707826145880697715509259173604551923552406664512481 : Int) * 3728612438811473436881691577771057983937890625 * 61062365159003409150625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082P03LogP2 * (q11EdgeS005G007082P03LogY ^ 2)) = N3.frac (458612896095707826145880697715509259173604551923552406664512481) (227677894275108446363124746312395706033871249558385587474785400390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (227677894275108446363124746312395706033871249558385587474785400390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (227677894275108446363124746312395706033871249558385587474785400390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (458612896095707826145880697715509259173604551923552406664512481 : Int) * 227677894275108446363124746312395706033871249558385587474785400390625 = (458612896095707826145880697715509259173604551923552406664512481 : Int) * 227677894275108446363124746312395706033871249558385587474785400390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G007082P03LogP2 * (q11EdgeS005G007082P03LogY ^ 2)) = q11EdgeS005G007082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P03LogY ^ 2) 2 q11EdgeS005G007082P03LogP2 q11EdgeS005G007082P03LogP3 q11EdgeS005G007082P03LogP2_exact hBridge19
theorem q11EdgeS005G007082P03LogP4_exact : (q11EdgeS005G007082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G007082P03LogP4 := by
  have hBridge1 : q11EdgeS005G007082P03LogP4 = N3.frac (353667389749995294528331592321045717462081931597729474641763752224105259834926899841) (13902550718859643744385855441478606915649709733192230921349684325013895647053857574462890625) := by simp only [q11EdgeS005G007082P03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082P03LogP3 = N3.frac (458612896095707826145880697715509259173604551923552406664512481) (227677894275108446363124746312395706033871249558385587474785400390625) := by simp only [q11EdgeS005G007082P03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082P03LogY = N3.frac (-27769903919) (247108003025) := by simp only [q11EdgeS005G007082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (247108003025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (247108003025 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (61062365159003409150625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-27769903919 : Int) * (-27769903919 : Int) * (61062365159003409150625 : Int) = (771167563670491558561 : Int) * 247108003025 * 247108003025 := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082P03LogY * q11EdgeS005G007082P03LogY) = N3.frac (771167563670491558561) (61062365159003409150625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P03LogY ^ 2) = (q11EdgeS005G007082P03LogY * q11EdgeS005G007082P03LogY) := pow_two q11EdgeS005G007082P03LogY
  have hBridge10 : (q11EdgeS005G007082P03LogY ^ 2) = N3.frac (771167563670491558561) (61062365159003409150625) := hBridge9.trans hBridge8
  have hInt11 : (227677894275108446363124746312395706033871249558385587474785400390625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (61062365159003409150625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (13902550718859643744385855441478606915649709733192230921349684325013895647053857574462890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (458612896095707826145880697715509259173604551923552406664512481 : Int) * (771167563670491558561 : Int) * (13902550718859643744385855441478606915649709733192230921349684325013895647053857574462890625 : Int) = (353667389749995294528331592321045717462081931597729474641763752224105259834926899841 : Int) * 227677894275108446363124746312395706033871249558385587474785400390625 * 61062365159003409150625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082P03LogP3 * (q11EdgeS005G007082P03LogY ^ 2)) = N3.frac (353667389749995294528331592321045717462081931597729474641763752224105259834926899841) (13902550718859643744385855441478606915649709733192230921349684325013895647053857574462890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13902550718859643744385855441478606915649709733192230921349684325013895647053857574462890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (13902550718859643744385855441478606915649709733192230921349684325013895647053857574462890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (353667389749995294528331592321045717462081931597729474641763752224105259834926899841 : Int) * 13902550718859643744385855441478606915649709733192230921349684325013895647053857574462890625 = (353667389749995294528331592321045717462081931597729474641763752224105259834926899841 : Int) * 13902550718859643744385855441478606915649709733192230921349684325013895647053857574462890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G007082P03LogP3 * (q11EdgeS005G007082P03LogY ^ 2)) = q11EdgeS005G007082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P03LogY ^ 2) 3 q11EdgeS005G007082P03LogP3 q11EdgeS005G007082P03LogP4 q11EdgeS005G007082P03LogP3_exact hBridge19
theorem q11EdgeS005G007082P03LogP5_exact : (q11EdgeS005G007082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G007082P03LogP5 := by
  have hBridge1 : q11EdgeS005G007082P03LogP5 = N3.frac (272736819303206049908555689676847624253173070679039503029598279165802988453078125453967068140896033088801) (848922628636572910277811455715912300749344763904231083791523414260667597351683407576909899076386375522613525390625) := by simp only [q11EdgeS005G007082P03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082P03LogP4 = N3.frac (353667389749995294528331592321045717462081931597729474641763752224105259834926899841) (13902550718859643744385855441478606915649709733192230921349684325013895647053857574462890625) := by simp only [q11EdgeS005G007082P03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082P03LogY = N3.frac (-27769903919) (247108003025) := by simp only [q11EdgeS005G007082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (247108003025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (247108003025 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (61062365159003409150625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-27769903919 : Int) * (-27769903919 : Int) * (61062365159003409150625 : Int) = (771167563670491558561 : Int) * 247108003025 * 247108003025 := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082P03LogY * q11EdgeS005G007082P03LogY) = N3.frac (771167563670491558561) (61062365159003409150625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P03LogY ^ 2) = (q11EdgeS005G007082P03LogY * q11EdgeS005G007082P03LogY) := pow_two q11EdgeS005G007082P03LogY
  have hBridge10 : (q11EdgeS005G007082P03LogY ^ 2) = N3.frac (771167563670491558561) (61062365159003409150625) := hBridge9.trans hBridge8
  have hInt11 : (13902550718859643744385855441478606915649709733192230921349684325013895647053857574462890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (61062365159003409150625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (848922628636572910277811455715912300749344763904231083791523414260667597351683407576909899076386375522613525390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (353667389749995294528331592321045717462081931597729474641763752224105259834926899841 : Int) * (771167563670491558561 : Int) * (848922628636572910277811455715912300749344763904231083791523414260667597351683407576909899076386375522613525390625 : Int) = (272736819303206049908555689676847624253173070679039503029598279165802988453078125453967068140896033088801 : Int) * 13902550718859643744385855441478606915649709733192230921349684325013895647053857574462890625 * 61062365159003409150625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082P03LogP4 * (q11EdgeS005G007082P03LogY ^ 2)) = N3.frac (272736819303206049908555689676847624253173070679039503029598279165802988453078125453967068140896033088801) (848922628636572910277811455715912300749344763904231083791523414260667597351683407576909899076386375522613525390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (848922628636572910277811455715912300749344763904231083791523414260667597351683407576909899076386375522613525390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (848922628636572910277811455715912300749344763904231083791523414260667597351683407576909899076386375522613525390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (272736819303206049908555689676847624253173070679039503029598279165802988453078125453967068140896033088801 : Int) * 848922628636572910277811455715912300749344763904231083791523414260667597351683407576909899076386375522613525390625 = (272736819303206049908555689676847624253173070679039503029598279165802988453078125453967068140896033088801 : Int) * 848922628636572910277811455715912300749344763904231083791523414260667597351683407576909899076386375522613525390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G007082P03LogP4 * (q11EdgeS005G007082P03LogY ^ 2)) = q11EdgeS005G007082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P03LogY ^ 2) 4 q11EdgeS005G007082P03LogP4 q11EdgeS005G007082P03LogP5 q11EdgeS005G007082P03LogP4_exact hBridge19
theorem q11EdgeS005G007082P03LogP6_exact : (q11EdgeS005G007082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G007082P03LogP6 := by
  have hBridge1 : q11EdgeS005G007082P03LogP6 = N3.frac (210325788465292502646413718485190695817552993955601764541329828794088195055080218515919891373996399651615099730735409404775361) (51837223541547459454821060259713326345024205365747345760266533537322765140025102465675128374077884648452331498969516267836093902587890625) := by simp only [q11EdgeS005G007082P03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082P03LogP5 = N3.frac (272736819303206049908555689676847624253173070679039503029598279165802988453078125453967068140896033088801) (848922628636572910277811455715912300749344763904231083791523414260667597351683407576909899076386375522613525390625) := by simp only [q11EdgeS005G007082P03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082P03LogY = N3.frac (-27769903919) (247108003025) := by simp only [q11EdgeS005G007082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (247108003025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (247108003025 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (61062365159003409150625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-27769903919 : Int) * (-27769903919 : Int) * (61062365159003409150625 : Int) = (771167563670491558561 : Int) * 247108003025 * 247108003025 := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082P03LogY * q11EdgeS005G007082P03LogY) = N3.frac (771167563670491558561) (61062365159003409150625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P03LogY ^ 2) = (q11EdgeS005G007082P03LogY * q11EdgeS005G007082P03LogY) := pow_two q11EdgeS005G007082P03LogY
  have hBridge10 : (q11EdgeS005G007082P03LogY ^ 2) = N3.frac (771167563670491558561) (61062365159003409150625) := hBridge9.trans hBridge8
  have hInt11 : (848922628636572910277811455715912300749344763904231083791523414260667597351683407576909899076386375522613525390625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (61062365159003409150625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (51837223541547459454821060259713326345024205365747345760266533537322765140025102465675128374077884648452331498969516267836093902587890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (272736819303206049908555689676847624253173070679039503029598279165802988453078125453967068140896033088801 : Int) * (771167563670491558561 : Int) * (51837223541547459454821060259713326345024205365747345760266533537322765140025102465675128374077884648452331498969516267836093902587890625 : Int) = (210325788465292502646413718485190695817552993955601764541329828794088195055080218515919891373996399651615099730735409404775361 : Int) * 848922628636572910277811455715912300749344763904231083791523414260667597351683407576909899076386375522613525390625 * 61062365159003409150625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082P03LogP5 * (q11EdgeS005G007082P03LogY ^ 2)) = N3.frac (210325788465292502646413718485190695817552993955601764541329828794088195055080218515919891373996399651615099730735409404775361) (51837223541547459454821060259713326345024205365747345760266533537322765140025102465675128374077884648452331498969516267836093902587890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (51837223541547459454821060259713326345024205365747345760266533537322765140025102465675128374077884648452331498969516267836093902587890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (51837223541547459454821060259713326345024205365747345760266533537322765140025102465675128374077884648452331498969516267836093902587890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (210325788465292502646413718485190695817552993955601764541329828794088195055080218515919891373996399651615099730735409404775361 : Int) * 51837223541547459454821060259713326345024205365747345760266533537322765140025102465675128374077884648452331498969516267836093902587890625 = (210325788465292502646413718485190695817552993955601764541329828794088195055080218515919891373996399651615099730735409404775361 : Int) * 51837223541547459454821060259713326345024205365747345760266533537322765140025102465675128374077884648452331498969516267836093902587890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G007082P03LogP5 * (q11EdgeS005G007082P03LogY ^ 2)) = q11EdgeS005G007082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P03LogY ^ 2) 5 q11EdgeS005G007082P03LogP5 q11EdgeS005G007082P03LogP6 q11EdgeS005G007082P03LogP5_exact hBridge19
def q11EdgeS005G007082P03LogPositive : QI := ⟨((513949697765 : Rat) / 1099511627776), ((513949697769 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G007082P03LogPositive_exact : logPos q11EdgeS005G007082P03LogArgument q11EdgeS005G007082P03LogK = q11EdgeS005G007082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G007082P03LogArgument q11EdgeS005G007082P03LogK q11EdgeS005G007082P03LogDown q11EdgeS005G007082P03LogUp q11EdgeS005G007082P03LogY q11EdgeS005G007082P03LogH0 q11EdgeS005G007082P03LogP6 q11EdgeS005G007082P03LogPositive
    q11EdgeS005G007082P03LogDown_exact q11EdgeS005G007082P03LogUp_exact q11EdgeS005G007082P03LogY_exact q11EdgeS005G007082P03LogH0_exact q11EdgeS005G007082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G007082P03LogDown = N3.frac (109669049553) (137438953472) := by simp only [q11EdgeS005G007082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G007082P03LogUp = N3.frac (877352396425) (1099511627776) := by simp only [q11EdgeS005G007082P03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G007082P03LogY = N3.frac (-27769903919) (247108003025) := by simp only [q11EdgeS005G007082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G007082P03LogH0 = N3.frac (590798915356168976043011156556166655515492638213422489644497007344960738255414786383423179860141303828696009409742588) (588303381645145026822523338811127224419295921385632141067525726082642644964716601450798560059935758237171173095703125) := by simp only [q11EdgeS005G007082P03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G007082P03LogP6 = N3.frac (210325788465292502646413718485190695817552993955601764541329828794088195055080218515919891373996399651615099730735409404775361) (51837223541547459454821060259713326345024205365747345760266533537322765140025102465675128374077884648452331498969516267836093902587890625) := by simp only [q11EdgeS005G007082P03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (137438953472 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 137438953472 < (109669049553 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G007082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (247108003025 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-27769903919 : Int) * 1 < (0 : Int) * 247108003025 := by decide +kernel
  have hBridge16 : q11EdgeS005G007082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G007082P03LogY) = N3.frac (27769903919) (247108003025) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-27769903919) (247108003025))
  have hInt18 : (247108003025 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (588303381645145026822523338811127224419295921385632141067525726082642644964716601450798560059935758237171173095703125 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (145374473811186226764623803345073126075463230410130949306451373850094980111935190969571649967956249527776562908775806427001953125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-27769903919 : Int) * (590798915356168976043011156556166655515492638213422489644497007344960738255414786383423179860141303828696009409742588 : Int) * (145374473811186226764623803345073126075463230410130949306451373850094980111935190969571649967956249527776562908775806427001953125 : Int) = (-16406429114890226128643032629009814950616801979138570353581454361052596990180176299359571199033579865086275016367271571282402372 : Int) * 247108003025 * 588303381645145026822523338811127224419295921385632141067525726082642644964716601450798560059935758237171173095703125 := by decide +kernel
  have hBridge22 : (q11EdgeS005G007082P03LogY * q11EdgeS005G007082P03LogH0) = N3.frac (-16406429114890226128643032629009814950616801979138570353581454361052596990180176299359571199033579865086275016367271571282402372) (145374473811186226764623803345073126075463230410130949306451373850094980111935190969571649967956249527776562908775806427001953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (145374473811186226764623803345073126075463230410130949306451373850094980111935190969571649967956249527776562908775806427001953125 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (145374473811186226764623803345073126075463230410130949306451373850094980111935190969571649967956249527776562908775806427001953125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-16406429114890226128643032629009814950616801979138570353581454361052596990180176299359571199033579865086275016367271571282402372 : Int) * (145374473811186226764623803345073126075463230410130949306451373850094980111935190969571649967956249527776562908775806427001953125 : Int) = (-32812858229780452257286065258019629901233603958277140707162908722105193980360352598719142398067159730172550032734543142564804744 : Int) * 1 * 145374473811186226764623803345073126075463230410130949306451373850094980111935190969571649967956249527776562908775806427001953125 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G007082P03LogY * q11EdgeS005G007082P03LogH0)) = N3.frac (-32812858229780452257286065258019629901233603958277140707162908722105193980360352598719142398067159730172550032734543142564804744) (145374473811186226764623803345073126075463230410130949306451373850094980111935190969571649967956249527776562908775806427001953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (247108003025 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (51837223541547459454821060259713326345024205365747345760266533537322765140025102465675128374077884648452331498969516267836093902587890625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (12809392791712310824142987409490947932099053533217316347513663494147017798622687568663984580928901251295359793615662010295228202284872531890869140625 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (27769903919 : Int) * (210325788465292502646413718485190695817552993955601764541329828794088195055080218515919891373996399651615099730735409404775361 : Int) * (12809392791712310824142987409490947932099053533217316347513663494147017798622687568663984580928901251295359793615662010295228202284872531890869140625 : Int) = (5840726937369091264721962192257259847246201795837848753139590450100548811891708581024620155356796913377276392692125090381740754748539759 : Int) * 247108003025 * 51837223541547459454821060259713326345024205365747345760266533537322765140025102465675128374077884648452331498969516267836093902587890625 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G007082P03LogY) * q11EdgeS005G007082P03LogP6) = N3.frac (5840726937369091264721962192257259847246201795837848753139590450100548811891708581024620155356796913377276392692125090381740754748539759) (12809392791712310824142987409490947932099053533217316347513663494147017798622687568663984580928901251295359793615662010295228202284872531890869140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (247108003025 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (247108003025 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (61062365159003409150625 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-27769903919 : Int) * (-27769903919 : Int) * (61062365159003409150625 : Int) = (771167563670491558561 : Int) * 247108003025 * 247108003025 := by decide +kernel
  have hBridge37 : (q11EdgeS005G007082P03LogY * q11EdgeS005G007082P03LogY) = N3.frac (771167563670491558561) (61062365159003409150625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G007082P03LogY ^ 2) = (q11EdgeS005G007082P03LogY * q11EdgeS005G007082P03LogY) := pow_two q11EdgeS005G007082P03LogY
  have hBridge39 : (q11EdgeS005G007082P03LogY ^ 2) = N3.frac (771167563670491558561) (61062365159003409150625) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (61062365159003409150625 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (61062365159003409150625 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 61062365159003409150625 - (771167563670491558561 : Int) * 1) * (61062365159003409150625 : Int) = (60291197595332917592064 : Int) * 1 * 61062365159003409150625 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G007082P03LogY ^ 2)) = N3.frac (60291197595332917592064) (61062365159003409150625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (12809392791712310824142987409490947932099053533217316347513663494147017798622687568663984580928901251295359793615662010295228202284872531890869140625 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (61062365159003409150625 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (12647620672247877689721792829610658354759826434957082631286723815078381814789549919562862068821124747179153899992839560249999360000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (60291197595332917592064 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (5840726937369091264721962192257259847246201795837848753139590450100548811891708581024620155356796913377276392692125090381740754748539759 : Int) * 61062365159003409150625 * (12647620672247877689721792829610658354759826434957082631286723815078381814789549919562862068821124747179153899992839560249999360000000000000000000000 : Int) = (5840726937369091264721962192257259847246201795837848753139590450100548811891708581024620155356796913377276392692125090381740754748539759 : Int) * 12809392791712310824142987409490947932099053533217316347513663494147017798622687568663984580928901251295359793615662010295228202284872531890869140625 * (60291197595332917592064 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G007082P03LogY) * q11EdgeS005G007082P03LogP6) / ((1 : Rat) - (q11EdgeS005G007082P03LogY ^ 2))) = N3.frac (5840726937369091264721962192257259847246201795837848753139590450100548811891708581024620155356796913377276392692125090381740754748539759) (12647620672247877689721792829610658354759826434957082631286723815078381814789549919562862068821124747179153899992839560249999360000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (12647620672247877689721792829610658354759826434957082631286723815078381814789549919562862068821124747179153899992839560249999360000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (6323810336123938844860896414805329177379913217478541315643361907539190907394774959781431034410562373589576949996419780124999680000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (5840726937369091264721962192257259847246201795837848753139590450100548811891708581024620155356796913377276392692125090381740754748539759 : Int) * (6323810336123938844860896414805329177379913217478541315643361907539190907394774959781431034410562373589576949996419780124999680000000000000000000000 : Int) = (5840726937369091264721962192257259847246201795837848753139590450100548811891708581024620155356796913377276392692125090381740754748539759 : Int) * 1 * 12647620672247877689721792829610658354759826434957082631286723815078381814789549919562862068821124747179153899992839560249999360000000000000000000000 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G007082P03LogY) * q11EdgeS005G007082P03LogP6) / ((1 : Rat) - (q11EdgeS005G007082P03LogY ^ 2)))) = N3.frac (5840726937369091264721962192257259847246201795837848753139590450100548811891708581024620155356796913377276392692125090381740754748539759) (6323810336123938844860896414805329177379913217478541315643361907539190907394774959781431034410562373589576949996419780124999680000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G007082P03LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G007082P03LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G007082P03LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G007082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((877352396425 : Int) * 137438953472 - (109669049553 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := by decide +kernel
  have hBridge71 : (q11EdgeS005G007082P03LogUp - q11EdgeS005G007082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (877352396424 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (109669049553 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 137438953472 * (877352396424 : Int) = (1 : Int) * 1099511627776 * (109669049553 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G007082P03LogUp - q11EdgeS005G007082P03LogDown) / q11EdgeS005G007082P03LogDown) = N3.frac (1) (877352396424) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (145374473811186226764623803345073126075463230410130949306451373850094980111935190969571649967956249527776562908775806427001953125 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (6323810336123938844860896414805329177379913217478541315643361907539190907394774959781431034410562373589576949996419780124999680000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (5962449745488285196583130905387881795815346747908338954749455512822665712686502104936777832444244523670172552853767221260713984000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-32812858229780452257286065258019629901233603958277140707162908722105193980360352598719142398067159730172550032734543142564804744 : Int) * 6323810336123938844860896414805329177379913217478541315643361907539190907394774959781431034410562373589576949996419780124999680000000000000000000000 - (5840726937369091264721962192257259847246201795837848753139590450100548811891708581024620155356796913377276392692125090381740754748539759 : Int) * 145374473811186226764623803345073126075463230410130949306451373850094980111935190969571649967956249527776562908775806427001953125) * (5962449745488285196583130905387881795815346747908338954749455512822665712686502104936777832444244523670172552853767221260713984000000000000000000000 : Int) = (-1345800353202336316869583274275580540549547737892998372387182629113910378733528852377808614026046924248552562840603862037297096441295429677910394597 : Int) * 145374473811186226764623803345073126075463230410130949306451373850094980111935190969571649967956249527776562908775806427001953125 * 6323810336123938844860896414805329177379913217478541315643361907539190907394774959781431034410562373589576949996419780124999680000000000000000000000 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G007082P03LogY * q11EdgeS005G007082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G007082P03LogY) * q11EdgeS005G007082P03LogP6) / ((1 : Rat) - (q11EdgeS005G007082P03LogY ^ 2))))) = N3.frac (-1345800353202336316869583274275580540549547737892998372387182629113910378733528852377808614026046924248552562840603862037297096441295429677910394597) (5962449745488285196583130905387881795815346747908338954749455512822665712686502104936777832444244523670172552853767221260713984000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G007082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (5962449745488285196583130905387881795815346747908338954749455512822665712686502104936777832444244523670172552853767221260713984000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (5962449745488285196583130905387881795815346747908338954749455512822665712686502104936777832444244523670172552853767221260713984000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-1345800353202336316869583274275580540549547737892998372387182629113910378733528852377808614026046924248552562840603862037297096441295429677910394597 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 5962449745488285196583130905387881795815346747908338954749455512822665712686502104936777832444244523670172552853767221260713984000000000000000000000) * (5962449745488285196583130905387881795815346747908338954749455512822665712686502104936777832444244523670172552853767221260713984000000000000000000000 : Int) = (2787054877113232057798510302514358438373228485701883623136229619706272428937574269264183262287439541174849873490688390317486319417792482919308392731 : Int) * 5962449745488285196583130905387881795815346747908338954749455512822665712686502104936777832444244523670172552853767221260713984000000000000000000000 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G007082P03LogY * q11EdgeS005G007082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G007082P03LogY) * q11EdgeS005G007082P03LogP6) / ((1 : Rat) - (q11EdgeS005G007082P03LogY ^ 2))))) + ((q11EdgeS005G007082P03LogK : Rat) * L2.lo)) = N3.frac (2787054877113232057798510302514358438373228485701883623136229619706272428937574269264183262287439541174849873490688390317486319417792482919308392731) (5962449745488285196583130905387881795815346747908338954749455512822665712686502104936777832444244523670172552853767221260713984000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (145374473811186226764623803345073126075463230410130949306451373850094980111935190969571649967956249527776562908775806427001953125 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (6323810336123938844860896414805329177379913217478541315643361907539190907394774959781431034410562373589576949996419780124999680000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (208685741092089981880409581688575862853537136176791863416230942948793299944027573672787224135548558328456039349881852744124989440000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-32812858229780452257286065258019629901233603958277140707162908722105193980360352598719142398067159730172550032734543142564804744 : Int) * 6323810336123938844860896414805329177379913217478541315643361907539190907394774959781431034410562373589576949996419780124999680000000000000000000000 + (5840726937369091264721962192257259847246201795837848753139590450100548811891708581024620155356796913377276392692125090381740754748539759 : Int) * 145374473811186226764623803345073126075463230410130949306451373850094980111935190969571649967956249527776562908775806427001953125) * (208685741092089981880409581688575862853537136176791863416230942948793299944027573672787224135548558328456039349881852744124989440000000000000000000000 : Int) = (-47103012361696283112569054576173669414545191676336693715026094001279650285966873611638448724564017418445791103138234929387718119480145148913460186801 : Int) * 145374473811186226764623803345073126075463230410130949306451373850094980111935190969571649967956249527776562908775806427001953125 * 6323810336123938844860896414805329177379913217478541315643361907539190907394774959781431034410562373589576949996419780124999680000000000000000000000 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G007082P03LogY * q11EdgeS005G007082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G007082P03LogY) * q11EdgeS005G007082P03LogP6) / ((1 : Rat) - (q11EdgeS005G007082P03LogY ^ 2))))) = N3.frac (-47103012361696283112569054576173669414545191676336693715026094001279650285966873611638448724564017418445791103138234929387718119480145148913460186801) (208685741092089981880409581688575862853537136176791863416230942948793299944027573672787224135548558328456039349881852744124989440000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (208685741092089981880409581688575862853537136176791863416230942948793299944027573672787224135548558328456039349881852744124989440000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (877352396424 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (208685741092089981880409581688575862853537136176791863416230942948793299944027573672787224135548558328456039349881852744124989440000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-47103012361696283112569054576173669414545191676336693715026094001279650285966873611638448724564017418445791103138234929387718119480145148913460186801 : Int) * 877352396424 + (1 : Int) * 208685741092089981880409581688575862853537136176791863416230942948793299944027573672787224135548558328456039349881852744124989440000000000000000000000) * (208685741092089981880409581688575862853537136176791863416230942948793299944027573672787224135548558328456039349881852744124989440000000000000000000000 : Int) = (-47103012361458424594210100929347117366884153779489989180678655870099215035490520260752912699997988935496788611831333679373059559480145148913460186801 : Int) * 208685741092089981880409581688575862853537136176791863416230942948793299944027573672787224135548558328456039349881852744124989440000000000000000000000 * 877352396424 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G007082P03LogY * q11EdgeS005G007082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G007082P03LogY) * q11EdgeS005G007082P03LogP6) / ((1 : Rat) - (q11EdgeS005G007082P03LogY ^ 2))))) + ((q11EdgeS005G007082P03LogUp - q11EdgeS005G007082P03LogDown) / q11EdgeS005G007082P03LogDown)) = N3.frac (-47103012361458424594210100929347117366884153779489989180678655870099215035490520260752912699997988935496788611831333679373059559480145148913460186801) (208685741092089981880409581688575862853537136176791863416230942948793299944027573672787224135548558328456039349881852744124989440000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G007082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (208685741092089981880409581688575862853537136176791863416230942948793299944027573672787224135548558328456039349881852744124989440000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (208685741092089981880409581688575862853537136176791863416230942948793299944027573672787224135548558328456039349881852744124989440000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-47103012361458424594210100929347117366884153779489989180678655870099215035490520260752912699997988935496788611831333679373059559480145148913460186801 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 208685741092089981880409581688575862853537136176791863416230942948793299944027573672787224135548558328456039349881852744124989440000000000000000000000) * (208685741092089981880409581688575862853537136176791863416230942948793299944027573672787224135548558328456039349881852744124989440000000000000000000000 : Int) = (97546920699586468519381859999392836877293423628019456525494309974783975096414319939665596270918064927995083883899443711372816034937813644733322359119 : Int) * 208685741092089981880409581688575862853537136176791863416230942948793299944027573672787224135548558328456039349881852744124989440000000000000000000000 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G007082P03LogY * q11EdgeS005G007082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G007082P03LogY) * q11EdgeS005G007082P03LogP6) / ((1 : Rat) - (q11EdgeS005G007082P03LogY ^ 2))))) + ((q11EdgeS005G007082P03LogUp - q11EdgeS005G007082P03LogDown) / q11EdgeS005G007082P03LogDown)) + ((q11EdgeS005G007082P03LogK : Rat) * L2.hi)) = N3.frac (97546920699586468519381859999392836877293423628019456525494309974783975096414319939665596270918064927995083883899443711372816034937813644733322359119) (208685741092089981880409581688575862853537136176791863416230942948793299944027573672787224135548558328456039349881852744124989440000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (5962449745488285196583130905387881795815346747908338954749455512822665712686502104936777832444244523670172552853767221260713984000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (513949697765 : Int) * 5962449745488285196583130905387881795815346747908338954749455512822665712686502104936777832444244523670172552853767221260713984000000000000000000000 ≤ (2787054877113232057798510302514358438373228485701883623136229619706272428937574269264183262287439541174849873490688390317486319417792482919308392731 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (2787054877113232057798510302514358438373228485701883623136229619706272428937574269264183262287439541174849873490688390317486319417792482919308392731 : Int) * 1099511627776 < ((513949697765 : Int)+1) * 5962449745488285196583130905387881795815346747908338954749455512822665712686502104936777832444244523670172552853767221260713984000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G007082P03LogY * q11EdgeS005G007082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G007082P03LogY) * q11EdgeS005G007082P03LogP6) / ((1 : Rat) - (q11EdgeS005G007082P03LogY ^ 2))))) + ((q11EdgeS005G007082P03LogK : Rat) * L2.lo))) = N3.frac (513949697765) 1099511627776 := root129_rdn_cert (513949697765 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (208685741092089981880409581688575862853537136176791863416230942948793299944027573672787224135548558328456039349881852744124989440000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((513949697769 : Int)-1) * 208685741092089981880409581688575862853537136176791863416230942948793299944027573672787224135548558328456039349881852744124989440000000000000000000000 < (97546920699586468519381859999392836877293423628019456525494309974783975096414319939665596270918064927995083883899443711372816034937813644733322359119 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (97546920699586468519381859999392836877293423628019456525494309974783975096414319939665596270918064927995083883899443711372816034937813644733322359119 : Int) * 1099511627776 ≤ (513949697769 : Int) * 208685741092089981880409581688575862853537136176791863416230942948793299944027573672787224135548558328456039349881852744124989440000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G007082P03LogY * q11EdgeS005G007082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G007082P03LogY) * q11EdgeS005G007082P03LogP6) / ((1 : Rat) - (q11EdgeS005G007082P03LogY ^ 2))))) + ((q11EdgeS005G007082P03LogUp - q11EdgeS005G007082P03LogDown) / q11EdgeS005G007082P03LogDown)) + ((q11EdgeS005G007082P03LogK : Rat) * L2.hi))) = N3.frac (513949697769) 1099511627776 := root129_rup_cert (513949697769 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G007082P03LogPositive.lo = N3.frac (513949697765) (1099511627776) := by simp only [q11EdgeS005G007082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G007082P03LogPositive.hi = N3.frac (513949697769) (1099511627776) := by simp only [q11EdgeS005G007082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (513949697765 : Int) * 1099511627776 = (513949697765 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G007082P03LogY * q11EdgeS005G007082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G007082P03LogY) * q11EdgeS005G007082P03LogP6) / ((1 : Rat) - (q11EdgeS005G007082P03LogY ^ 2))))) + ((q11EdgeS005G007082P03LogK : Rat) * L2.lo))) = q11EdgeS005G007082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (513949697769 : Int) * 1099511627776 = (513949697769 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G007082P03LogY * q11EdgeS005G007082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G007082P03LogY) * q11EdgeS005G007082P03LogP6) / ((1 : Rat) - (q11EdgeS005G007082P03LogY ^ 2))))) + ((q11EdgeS005G007082P03LogUp - q11EdgeS005G007082P03LogDown) / q11EdgeS005G007082P03LogDown)) + ((q11EdgeS005G007082P03LogK : Rat) * L2.hi))) = q11EdgeS005G007082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G007082P03LogValue : QI := ⟨((513949697765 : Rat) / 1099511627776), ((513949697769 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G007082P03LogValue_exact : logI q11EdgeS005G007082P03LogArgument = q11EdgeS005G007082P03LogValue := by
  refine q11LogI082_exact q11EdgeS005G007082P03LogArgument q11EdgeS005G007082P03LogK q11EdgeS005G007082P03LogPositive q11EdgeS005G007082P03LogValue q11EdgeS005G007082P03LogK_exact q11EdgeS005G007082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G007082P03LogArgument = N3.frac (1520356225524759350936822086977750241) (952666998539597810942963297626562500) := by simp only [q11EdgeS005G007082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (952666998539597810942963297626562500 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 952666998539597810942963297626562500 < (1520356225524759350936822086977750241 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G007082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G007082P03LogPositive.lo = N3.frac (513949697765) (1099511627776) := by simp only [q11EdgeS005G007082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G007082P03LogPositive.hi = N3.frac (513949697769) (1099511627776) := by simp only [q11EdgeS005G007082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G007082P03LogValue.lo = N3.frac (513949697765) (1099511627776) := by simp only [q11EdgeS005G007082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G007082P03LogValue.hi = N3.frac (513949697769) (1099511627776) := by simp only [q11EdgeS005G007082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (513949697765 : Int) * 1099511627776 = (513949697765 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G007082P03LogPositive.lo = q11EdgeS005G007082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (513949697769 : Int) * 1099511627776 = (513949697769 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G007082P03LogPositive.hi = q11EdgeS005G007082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G007082P03AtanMagnitude : Rat := ((521668662508568079 : Rat) / 1117236784250000000)
def q11EdgeS005G007082P03AtanReduced : Rat := ((521668662508568079 : Rat) / 1117236784250000000)
def q11EdgeS005G007082P03AtanRatio : Rat := ((-73899459232863842 : Rat) / 2756142231008568079)
def q11EdgeS005G007082P03AtanDown : Rat := ((-29480813363 : Rat) / 1099511627776)
def q11EdgeS005G007082P03AtanUp : Rat := ((-14740406681 : Rat) / 549755813888)
def q11EdgeS005G007082P03AtanIndex : Nat := 2
theorem q11EdgeS005G007082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G007082P03AtanArgument = q11EdgeS005G007082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS005G007082P03AtanArgument = N3.frac (521668662508568079) (1117236784250000000) := by simp only [q11EdgeS005G007082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1117236784250000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 1117236784250000000 ≤ (521668662508568079 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G007082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G007082P03AtanMagnitude = N3.frac (521668662508568079) (1117236784250000000) := by simp only [q11EdgeS005G007082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1117236784250000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1117236784250000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (521668662508568079 : Int) * 1117236784250000000 = (521668662508568079 : Int) * 1117236784250000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G007082P03AtanArgument = q11EdgeS005G007082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G007082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS005G007082P03AtanMagnitude = q11EdgeS005G007082P03AtanReduced := by
  have hBridge1 : q11EdgeS005G007082P03AtanMagnitude = N3.frac (521668662508568079) (1117236784250000000) := by simp only [q11EdgeS005G007082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1117236784250000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (521668662508568079 : Int) * 1 ≤ (1 : Int) * 1117236784250000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G007082P03AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G007082P03AtanReduced = N3.frac (521668662508568079) (1117236784250000000) := by simp only [q11EdgeS005G007082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1117236784250000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1117236784250000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (521668662508568079 : Int) * 1117236784250000000 = (521668662508568079 : Int) * 1117236784250000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G007082P03AtanMagnitude = q11EdgeS005G007082P03AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G007082P03AtanIndex_exact : atIdx q11EdgeS005G007082P03AtanReduced = q11EdgeS005G007082P03AtanIndex := by
  have hBridge1 : q11EdgeS005G007082P03AtanReduced = N3.frac (521668662508568079) (1117236784250000000) := by simp only [q11EdgeS005G007082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (1117236784250000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 1117236784250000000 ≤ (521668662508568079 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G007082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (1117236784250000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 1117236784250000000 ≤ (521668662508568079 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G007082P03AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (1117236784250000000 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (521668662508568079 : Int) * 8 < (5 : Int) * 1117236784250000000 := by decide +kernel
  have hBridge37 : q11EdgeS005G007082P03AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G007082P03AtanIndex]
theorem q11EdgeS005G007082P03AtanRatio_exact : (q11EdgeS005G007082P03AtanReduced - (q11EdgeS005G007082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS005G007082P03AtanReduced * ((q11EdgeS005G007082P03AtanIndex : Rat) / 4)) = q11EdgeS005G007082P03AtanRatio := by
  have hBridge1 : q11EdgeS005G007082P03AtanReduced = N3.frac (521668662508568079) (1117236784250000000) := by simp only [q11EdgeS005G007082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G007082P03AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G007082P03AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G007082P03AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G007082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1117236784250000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1117236784250000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((521668662508568079 : Int) * 2 - (1 : Int) * 1117236784250000000) * (1117236784250000000 : Int) = (-36949729616431921 : Int) * 1117236784250000000 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G007082P03AtanReduced - ((q11EdgeS005G007082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-36949729616431921) (1117236784250000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1117236784250000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2234473568500000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (521668662508568079 : Int) * (1 : Int) * (2234473568500000000 : Int) = (521668662508568079 : Int) * 1117236784250000000 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G007082P03AtanReduced * ((q11EdgeS005G007082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (521668662508568079) (2234473568500000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2234473568500000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2234473568500000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 2234473568500000000 + (521668662508568079 : Int) * 1) * (2234473568500000000 : Int) = (2756142231008568079 : Int) * 1 * 2234473568500000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G007082P03AtanReduced * ((q11EdgeS005G007082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2756142231008568079) (2234473568500000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1117236784250000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (2234473568500000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2756142231008568079 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2756142231008568079 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-36949729616431921 : Int) * 2234473568500000000 * (2756142231008568079 : Int) = (-73899459232863842 : Int) * 1117236784250000000 * (2756142231008568079 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G007082P03AtanReduced - ((q11EdgeS005G007082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G007082P03AtanReduced * ((q11EdgeS005G007082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-73899459232863842) (2756142231008568079) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G007082P03AtanRatio = N3.frac (-73899459232863842) (2756142231008568079) := by simp only [q11EdgeS005G007082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (2756142231008568079 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (2756142231008568079 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-73899459232863842 : Int) * 2756142231008568079 = (-73899459232863842 : Int) * 2756142231008568079 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G007082P03AtanReduced - ((q11EdgeS005G007082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G007082P03AtanReduced * ((q11EdgeS005G007082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G007082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G007082P03AtanDown_exact : rdn q11EdgeS005G007082P03AtanRatio = q11EdgeS005G007082P03AtanDown := by
  have hBridge1 : q11EdgeS005G007082P03AtanRatio = N3.frac (-73899459232863842) (2756142231008568079) := by simp only [q11EdgeS005G007082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (2756142231008568079 : Nat) := by decide +kernel
  have hInt3 : (-29480813363 : Int) * 2756142231008568079 ≤ (-73899459232863842 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-73899459232863842 : Int) * 1099511627776 < ((-29480813363 : Int)+1) * 2756142231008568079 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G007082P03AtanRatio) = N3.frac (-29480813363) 1099511627776 := root129_rdn_cert (-29480813363 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G007082P03AtanDown = N3.frac (-29480813363) (1099511627776) := by simp only [q11EdgeS005G007082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-29480813363 : Int) * 1099511627776 = (-29480813363 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G007082P03AtanRatio) = q11EdgeS005G007082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G007082P03AtanUp_exact : rup q11EdgeS005G007082P03AtanRatio = q11EdgeS005G007082P03AtanUp := by
  have hBridge1 : q11EdgeS005G007082P03AtanRatio = N3.frac (-73899459232863842) (2756142231008568079) := by simp only [q11EdgeS005G007082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (2756142231008568079 : Nat) := by decide +kernel
  have hInt3 : ((-29480813362 : Int)-1) * 2756142231008568079 < (-73899459232863842 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-73899459232863842 : Int) * 1099511627776 ≤ (-29480813362 : Int) * 2756142231008568079 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G007082P03AtanRatio) = N3.frac (-29480813362) 1099511627776 := root129_rup_cert (-29480813362 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G007082P03AtanUp = N3.frac (-14740406681) (549755813888) := by simp only [q11EdgeS005G007082P03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-29480813362 : Int) * 549755813888 = (-14740406681 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G007082P03AtanRatio) = q11EdgeS005G007082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G007082P03AtanH0 : Rat := ((8945352580485057121393075395024371564292831805436425365809822518491268512028967367009439282888659694233177845447786474791213 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G007082P03AtanH1 : Rat := ((2466001402390746325323733198609262609256271397411962786289749874021923780539549234222106332836848283 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G007082P03AtanH2 : Rat := ((1223796609398762147895689359505576362668737462707276764676911301082816610013 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G007082P03AtanH3 : Rat := ((144607805813005014438996061353242892071749138408879 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G007082P03AtanH4 : Rat := ((13290361950552024567440015 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G007082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G007082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G007082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G007082P03AtanP1 : Rat := ((869118356544039369769 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G007082P03AtanP2 : Rat := ((755366717681811941601797595386650711113361 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G007082P03AtanP3 : Rat := ((656503080259681758818213450130219246540728356704364602755383609 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G007082P03AtanP4 : Rat := ((570578878181394185343158665562230441120400106291290830143021616738057743512192716321 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G007082P03AtanP5 : Rat := ((495900576883754957442714072716452754087963831679201279487612667576341137177902995901585462230549040299849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G007082P03AtanP6 : Rat := ((430996294390450149035383196078751451826129598947768316796589505086463336549843064290675815850630419702582962791821632745864881 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G007082P03AtanH6_exact : hsum (-q11EdgeS005G007082P03AtanDown ^ 2) 6 0 = q11EdgeS005G007082P03AtanH6 := by
  have hBridge1 : q11EdgeS005G007082P03AtanDown = N3.frac (-29480813363) (1099511627776) := by simp only [q11EdgeS005G007082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-29480813363 : Int) * (-29480813363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (869118356544039369769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G007082P03AtanDown * q11EdgeS005G007082P03AtanDown) = N3.frac (869118356544039369769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P03AtanDown ^ 2) = (q11EdgeS005G007082P03AtanDown * q11EdgeS005G007082P03AtanDown) := pow_two q11EdgeS005G007082P03AtanDown
  have hBridge8 : (q11EdgeS005G007082P03AtanDown ^ 2) = N3.frac (869118356544039369769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082P03AtanDown ^ 2)) = N3.frac (-869118356544039369769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (869118356544039369769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082P03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G007082P03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G007082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G007082P03AtanH5_exact : hsum (-q11EdgeS005G007082P03AtanDown ^ 2) 5 1 = q11EdgeS005G007082P03AtanH5 := by
  have hBridge1 : q11EdgeS005G007082P03AtanDown = N3.frac (-29480813363) (1099511627776) := by simp only [q11EdgeS005G007082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-29480813363 : Int) * (-29480813363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (869118356544039369769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G007082P03AtanDown * q11EdgeS005G007082P03AtanDown) = N3.frac (869118356544039369769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P03AtanDown ^ 2) = (q11EdgeS005G007082P03AtanDown * q11EdgeS005G007082P03AtanDown) := pow_two q11EdgeS005G007082P03AtanDown
  have hBridge8 : (q11EdgeS005G007082P03AtanDown ^ 2) = N3.frac (869118356544039369769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082P03AtanDown ^ 2)) = N3.frac (-869118356544039369769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (869118356544039369769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082P03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G007082P03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G007082P03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G007082P03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-869118356544039369769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G007082P03AtanDown ^ 2)) * q11EdgeS005G007082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G007082P03AtanDown ^ 2)) * q11EdgeS005G007082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G007082P03AtanDown ^ 2)) * q11EdgeS005G007082P03AtanH6)) = q11EdgeS005G007082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G007082P03AtanDown ^ 2) 5 0 q11EdgeS005G007082P03AtanH6 q11EdgeS005G007082P03AtanH5 q11EdgeS005G007082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_42ec82fcec127522 : q11EdgeS005G007082P03AtanH4 = N3.frac (13290361950552024567440015) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G007082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P03AtanH4_exact : hsum (-q11EdgeS005G007082P03AtanDown ^ 2) 4 2 = q11EdgeS005G007082P03AtanH4 := by
  have hBridge1 : q11EdgeS005G007082P03AtanDown = N3.frac (-29480813363) (1099511627776) := by simp only [q11EdgeS005G007082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-29480813363 : Int) * (-29480813363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (869118356544039369769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G007082P03AtanDown * q11EdgeS005G007082P03AtanDown) = N3.frac (869118356544039369769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P03AtanDown ^ 2) = (q11EdgeS005G007082P03AtanDown * q11EdgeS005G007082P03AtanDown) := pow_two q11EdgeS005G007082P03AtanDown
  have hBridge8 : (q11EdgeS005G007082P03AtanDown ^ 2) = N3.frac (869118356544039369769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082P03AtanDown ^ 2)) = N3.frac (-869118356544039369769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (869118356544039369769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082P03AtanH4 = N3.frac (13290361950552024567440015) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_42ec82fcec127522
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G007082P03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G007082P03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-869118356544039369769 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-869118356544039369769 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G007082P03AtanDown ^ 2)) * q11EdgeS005G007082P03AtanH5) = N3.frac (-869118356544039369769) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-869118356544039369769 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13290361950552024567440015 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G007082P03AtanDown ^ 2)) * q11EdgeS005G007082P03AtanH5)) = N3.frac (13290361950552024567440015) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13290361950552024567440015 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13290361950552024567440015 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G007082P03AtanDown ^ 2)) * q11EdgeS005G007082P03AtanH5)) = q11EdgeS005G007082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G007082P03AtanDown ^ 2) 4 1 q11EdgeS005G007082P03AtanH5 q11EdgeS005G007082P03AtanH4 q11EdgeS005G007082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_cd5e35cd65139ba2 : q11EdgeS005G007082P03AtanH3 = N3.frac (144607805813005014438996061353242892071749138408879) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G007082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P03AtanH3_exact : hsum (-q11EdgeS005G007082P03AtanDown ^ 2) 3 3 = q11EdgeS005G007082P03AtanH3 := by
  have hBridge1 : q11EdgeS005G007082P03AtanDown = N3.frac (-29480813363) (1099511627776) := by simp only [q11EdgeS005G007082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-29480813363 : Int) * (-29480813363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (869118356544039369769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G007082P03AtanDown * q11EdgeS005G007082P03AtanDown) = N3.frac (869118356544039369769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P03AtanDown ^ 2) = (q11EdgeS005G007082P03AtanDown * q11EdgeS005G007082P03AtanDown) := pow_two q11EdgeS005G007082P03AtanDown
  have hBridge8 : (q11EdgeS005G007082P03AtanDown ^ 2) = N3.frac (869118356544039369769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082P03AtanDown ^ 2)) = N3.frac (-869118356544039369769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (869118356544039369769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082P03AtanH3 = N3.frac (144607805813005014438996061353242892071749138408879) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cd5e35cd65139ba2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G007082P03AtanH4 = N3.frac (13290361950552024567440015) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_42ec82fcec127522
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-869118356544039369769 : Int) * (13290361950552024567440015 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-11550897536339209024105297952732410598311906535 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G007082P03AtanDown ^ 2)) * q11EdgeS005G007082P03AtanH4) = N3.frac (-11550897536339209024105297952732410598311906535) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-11550897536339209024105297952732410598311906535 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144607805813005014438996061353242892071749138408879 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G007082P03AtanDown ^ 2)) * q11EdgeS005G007082P03AtanH4)) = N3.frac (144607805813005014438996061353242892071749138408879) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144607805813005014438996061353242892071749138408879 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144607805813005014438996061353242892071749138408879 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G007082P03AtanDown ^ 2)) * q11EdgeS005G007082P03AtanH4)) = q11EdgeS005G007082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G007082P03AtanDown ^ 2) 3 2 q11EdgeS005G007082P03AtanH4 q11EdgeS005G007082P03AtanH3 q11EdgeS005G007082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7386abaeacaa6530 : q11EdgeS005G007082P03AtanH2 = N3.frac (1223796609398762147895689359505576362668737462707276764676911301082816610013) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G007082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P03AtanH2_exact : hsum (-q11EdgeS005G007082P03AtanDown ^ 2) 2 4 = q11EdgeS005G007082P03AtanH2 := by
  have hBridge1 : q11EdgeS005G007082P03AtanDown = N3.frac (-29480813363) (1099511627776) := by simp only [q11EdgeS005G007082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-29480813363 : Int) * (-29480813363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (869118356544039369769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G007082P03AtanDown * q11EdgeS005G007082P03AtanDown) = N3.frac (869118356544039369769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P03AtanDown ^ 2) = (q11EdgeS005G007082P03AtanDown * q11EdgeS005G007082P03AtanDown) := pow_two q11EdgeS005G007082P03AtanDown
  have hBridge8 : (q11EdgeS005G007082P03AtanDown ^ 2) = N3.frac (869118356544039369769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082P03AtanDown ^ 2)) = N3.frac (-869118356544039369769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (869118356544039369769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082P03AtanH2 = N3.frac (1223796609398762147895689359505576362668737462707276764676911301082816610013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7386abaeacaa6530
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G007082P03AtanH3 = N3.frac (144607805813005014438996061353242892071749138408879) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cd5e35cd65139ba2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-869118356544039369769 : Int) * (144607805813005014438996061353242892071749138408879 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-125681298531638501107161701853233759941775565505434660272359282593778951 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G007082P03AtanDown ^ 2)) * q11EdgeS005G007082P03AtanH3) = N3.frac (-125681298531638501107161701853233759941775565505434660272359282593778951) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-125681298531638501107161701853233759941775565505434660272359282593778951 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223796609398762147895689359505576362668737462707276764676911301082816610013 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G007082P03AtanDown ^ 2)) * q11EdgeS005G007082P03AtanH3)) = N3.frac (1223796609398762147895689359505576362668737462707276764676911301082816610013) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223796609398762147895689359505576362668737462707276764676911301082816610013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223796609398762147895689359505576362668737462707276764676911301082816610013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G007082P03AtanDown ^ 2)) * q11EdgeS005G007082P03AtanH3)) = q11EdgeS005G007082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G007082P03AtanDown ^ 2) 2 3 q11EdgeS005G007082P03AtanH3 q11EdgeS005G007082P03AtanH2 q11EdgeS005G007082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ab02a837e350f288 : q11EdgeS005G007082P03AtanH1 = N3.frac (2466001402390746325323733198609262609256271397411962786289749874021923780539549234222106332836848283) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G007082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P03AtanH1_exact : hsum (-q11EdgeS005G007082P03AtanDown ^ 2) 1 5 = q11EdgeS005G007082P03AtanH1 := by
  have hBridge1 : q11EdgeS005G007082P03AtanDown = N3.frac (-29480813363) (1099511627776) := by simp only [q11EdgeS005G007082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-29480813363 : Int) * (-29480813363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (869118356544039369769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G007082P03AtanDown * q11EdgeS005G007082P03AtanDown) = N3.frac (869118356544039369769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P03AtanDown ^ 2) = (q11EdgeS005G007082P03AtanDown * q11EdgeS005G007082P03AtanDown) := pow_two q11EdgeS005G007082P03AtanDown
  have hBridge8 : (q11EdgeS005G007082P03AtanDown ^ 2) = N3.frac (869118356544039369769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082P03AtanDown ^ 2)) = N3.frac (-869118356544039369769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (869118356544039369769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082P03AtanH1 = N3.frac (2466001402390746325323733198609262609256271397411962786289749874021923780539549234222106332836848283) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ab02a837e350f288
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G007082P03AtanH2 = N3.frac (1223796609398762147895689359505576362668737462707276764676911301082816610013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7386abaeacaa6530
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-869118356544039369769 : Int) * (1223796609398762147895689359505576362668737462707276764676911301082816610013 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-1063624097904819842516872016570083109852325909971162999083183012740002737090601054414877574896997 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G007082P03AtanDown ^ 2)) * q11EdgeS005G007082P03AtanH2) = N3.frac (-1063624097904819842516872016570083109852325909971162999083183012740002737090601054414877574896997) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-1063624097904819842516872016570083109852325909971162999083183012740002737090601054414877574896997 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466001402390746325323733198609262609256271397411962786289749874021923780539549234222106332836848283 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G007082P03AtanDown ^ 2)) * q11EdgeS005G007082P03AtanH2)) = N3.frac (2466001402390746325323733198609262609256271397411962786289749874021923780539549234222106332836848283) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466001402390746325323733198609262609256271397411962786289749874021923780539549234222106332836848283 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466001402390746325323733198609262609256271397411962786289749874021923780539549234222106332836848283 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G007082P03AtanDown ^ 2)) * q11EdgeS005G007082P03AtanH2)) = q11EdgeS005G007082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G007082P03AtanDown ^ 2) 1 4 q11EdgeS005G007082P03AtanH2 q11EdgeS005G007082P03AtanH1 q11EdgeS005G007082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_42f159b533eff9df : q11EdgeS005G007082P03AtanH0 = N3.frac (8945352580485057121393075395024371564292831805436425365809822518491268512028967367009439282888659694233177845447786474791213) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G007082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P03AtanH0_exact : hsum (-q11EdgeS005G007082P03AtanDown ^ 2) 0 6 = q11EdgeS005G007082P03AtanH0 := by
  have hBridge1 : q11EdgeS005G007082P03AtanDown = N3.frac (-29480813363) (1099511627776) := by simp only [q11EdgeS005G007082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-29480813363 : Int) * (-29480813363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (869118356544039369769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G007082P03AtanDown * q11EdgeS005G007082P03AtanDown) = N3.frac (869118356544039369769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P03AtanDown ^ 2) = (q11EdgeS005G007082P03AtanDown * q11EdgeS005G007082P03AtanDown) := pow_two q11EdgeS005G007082P03AtanDown
  have hBridge8 : (q11EdgeS005G007082P03AtanDown ^ 2) = N3.frac (869118356544039369769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082P03AtanDown ^ 2)) = N3.frac (-869118356544039369769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (869118356544039369769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082P03AtanH0 = N3.frac (8945352580485057121393075395024371564292831805436425365809822518491268512028967367009439282888659694233177845447786474791213) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_42f159b533eff9df
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G007082P03AtanH1 = N3.frac (2466001402390746325323733198609262609256271397411962786289749874021923780539549234222106332836848283) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ab02a837e350f288
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-869118356544039369769 : Int) * (2466001402390746325323733198609262609256271397411962786289749874021923780539549234222106332836848283 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-2143247086081141764684535966064580259598766716834106148412151922075498259387372382281866227017891692226645437783589756627 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G007082P03AtanDown ^ 2)) * q11EdgeS005G007082P03AtanH1) = N3.frac (-2143247086081141764684535966064580259598766716834106148412151922075498259387372382281866227017891692226645437783589756627) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-2143247086081141764684535966064580259598766716834106148412151922075498259387372382281866227017891692226645437783589756627 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8945352580485057121393075395024371564292831805436425365809822518491268512028967367009439282888659694233177845447786474791213 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G007082P03AtanDown ^ 2)) * q11EdgeS005G007082P03AtanH1)) = N3.frac (8945352580485057121393075395024371564292831805436425365809822518491268512028967367009439282888659694233177845447786474791213) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8945352580485057121393075395024371564292831805436425365809822518491268512028967367009439282888659694233177845447786474791213 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8945352580485057121393075395024371564292831805436425365809822518491268512028967367009439282888659694233177845447786474791213 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G007082P03AtanDown ^ 2)) * q11EdgeS005G007082P03AtanH1)) = q11EdgeS005G007082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G007082P03AtanDown ^ 2) 0 5 q11EdgeS005G007082P03AtanH1 q11EdgeS005G007082P03AtanH0 q11EdgeS005G007082P03AtanH1_exact hBridge33
theorem q11EdgeS005G007082P03AtanP0_exact : (q11EdgeS005G007082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G007082P03AtanP0 := by
  have hBridge1 : q11EdgeS005G007082P03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G007082P03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G007082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d72b13e46a98758c : q11EdgeS005G007082P03AtanP1 = N3.frac (869118356544039369769) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G007082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P03AtanP1_exact : (q11EdgeS005G007082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G007082P03AtanP1 := by
  have hBridge1 : q11EdgeS005G007082P03AtanP1 = N3.frac (869118356544039369769) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d72b13e46a98758c
  have hBridge2 : q11EdgeS005G007082P03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G007082P03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082P03AtanDown = N3.frac (-29480813363) (1099511627776) := by simp only [q11EdgeS005G007082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-29480813363 : Int) * (-29480813363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (869118356544039369769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G007082P03AtanDown * q11EdgeS005G007082P03AtanDown) = N3.frac (869118356544039369769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P03AtanDown ^ 2) = (q11EdgeS005G007082P03AtanDown * q11EdgeS005G007082P03AtanDown) := pow_two q11EdgeS005G007082P03AtanDown
  have hBridge10 : (q11EdgeS005G007082P03AtanDown ^ 2) = N3.frac (869118356544039369769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (869118356544039369769 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (869118356544039369769 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G007082P03AtanP0 * (q11EdgeS005G007082P03AtanDown ^ 2)) = N3.frac (869118356544039369769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (869118356544039369769 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (869118356544039369769 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G007082P03AtanP0 * (q11EdgeS005G007082P03AtanDown ^ 2)) = q11EdgeS005G007082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P03AtanDown ^ 2) 0 q11EdgeS005G007082P03AtanP0 q11EdgeS005G007082P03AtanP1 q11EdgeS005G007082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_571397bbf0c21d2e : q11EdgeS005G007082P03AtanP2 = N3.frac (755366717681811941601797595386650711113361) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G007082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P03AtanP2_exact : (q11EdgeS005G007082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G007082P03AtanP2 := by
  have hBridge1 : q11EdgeS005G007082P03AtanP2 = N3.frac (755366717681811941601797595386650711113361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_571397bbf0c21d2e
  have hBridge2 : q11EdgeS005G007082P03AtanP1 = N3.frac (869118356544039369769) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d72b13e46a98758c
  have hBridge3 : q11EdgeS005G007082P03AtanDown = N3.frac (-29480813363) (1099511627776) := by simp only [q11EdgeS005G007082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-29480813363 : Int) * (-29480813363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (869118356544039369769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G007082P03AtanDown * q11EdgeS005G007082P03AtanDown) = N3.frac (869118356544039369769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P03AtanDown ^ 2) = (q11EdgeS005G007082P03AtanDown * q11EdgeS005G007082P03AtanDown) := pow_two q11EdgeS005G007082P03AtanDown
  have hBridge10 : (q11EdgeS005G007082P03AtanDown ^ 2) = N3.frac (869118356544039369769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (869118356544039369769 : Int) * (869118356544039369769 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (755366717681811941601797595386650711113361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G007082P03AtanP1 * (q11EdgeS005G007082P03AtanDown ^ 2)) = N3.frac (755366717681811941601797595386650711113361) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (755366717681811941601797595386650711113361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (755366717681811941601797595386650711113361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G007082P03AtanP1 * (q11EdgeS005G007082P03AtanDown ^ 2)) = q11EdgeS005G007082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P03AtanDown ^ 2) 1 q11EdgeS005G007082P03AtanP1 q11EdgeS005G007082P03AtanP2 q11EdgeS005G007082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_78043e014b77f669 : q11EdgeS005G007082P03AtanP3 = N3.frac (656503080259681758818213450130219246540728356704364602755383609) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G007082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P03AtanP3_exact : (q11EdgeS005G007082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G007082P03AtanP3 := by
  have hBridge1 : q11EdgeS005G007082P03AtanP3 = N3.frac (656503080259681758818213450130219246540728356704364602755383609) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_78043e014b77f669
  have hBridge2 : q11EdgeS005G007082P03AtanP2 = N3.frac (755366717681811941601797595386650711113361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_571397bbf0c21d2e
  have hBridge3 : q11EdgeS005G007082P03AtanDown = N3.frac (-29480813363) (1099511627776) := by simp only [q11EdgeS005G007082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-29480813363 : Int) * (-29480813363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (869118356544039369769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G007082P03AtanDown * q11EdgeS005G007082P03AtanDown) = N3.frac (869118356544039369769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P03AtanDown ^ 2) = (q11EdgeS005G007082P03AtanDown * q11EdgeS005G007082P03AtanDown) := pow_two q11EdgeS005G007082P03AtanDown
  have hBridge10 : (q11EdgeS005G007082P03AtanDown ^ 2) = N3.frac (869118356544039369769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (755366717681811941601797595386650711113361 : Int) * (869118356544039369769 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (656503080259681758818213450130219246540728356704364602755383609 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G007082P03AtanP2 * (q11EdgeS005G007082P03AtanDown ^ 2)) = N3.frac (656503080259681758818213450130219246540728356704364602755383609) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (656503080259681758818213450130219246540728356704364602755383609 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (656503080259681758818213450130219246540728356704364602755383609 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G007082P03AtanP2 * (q11EdgeS005G007082P03AtanDown ^ 2)) = q11EdgeS005G007082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P03AtanDown ^ 2) 2 q11EdgeS005G007082P03AtanP2 q11EdgeS005G007082P03AtanP3 q11EdgeS005G007082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6c7fc5486cf6b4c9 : q11EdgeS005G007082P03AtanP4 = N3.frac (570578878181394185343158665562230441120400106291290830143021616738057743512192716321) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G007082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P03AtanP4_exact : (q11EdgeS005G007082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G007082P03AtanP4 := by
  have hBridge1 : q11EdgeS005G007082P03AtanP4 = N3.frac (570578878181394185343158665562230441120400106291290830143021616738057743512192716321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6c7fc5486cf6b4c9
  have hBridge2 : q11EdgeS005G007082P03AtanP3 = N3.frac (656503080259681758818213450130219246540728356704364602755383609) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_78043e014b77f669
  have hBridge3 : q11EdgeS005G007082P03AtanDown = N3.frac (-29480813363) (1099511627776) := by simp only [q11EdgeS005G007082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-29480813363 : Int) * (-29480813363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (869118356544039369769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G007082P03AtanDown * q11EdgeS005G007082P03AtanDown) = N3.frac (869118356544039369769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P03AtanDown ^ 2) = (q11EdgeS005G007082P03AtanDown * q11EdgeS005G007082P03AtanDown) := pow_two q11EdgeS005G007082P03AtanDown
  have hBridge10 : (q11EdgeS005G007082P03AtanDown ^ 2) = N3.frac (869118356544039369769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (656503080259681758818213450130219246540728356704364602755383609 : Int) * (869118356544039369769 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (570578878181394185343158665562230441120400106291290830143021616738057743512192716321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G007082P03AtanP3 * (q11EdgeS005G007082P03AtanDown ^ 2)) = N3.frac (570578878181394185343158665562230441120400106291290830143021616738057743512192716321) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (570578878181394185343158665562230441120400106291290830143021616738057743512192716321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (570578878181394185343158665562230441120400106291290830143021616738057743512192716321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G007082P03AtanP3 * (q11EdgeS005G007082P03AtanDown ^ 2)) = q11EdgeS005G007082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P03AtanDown ^ 2) 3 q11EdgeS005G007082P03AtanP3 q11EdgeS005G007082P03AtanP4 q11EdgeS005G007082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_cd9c6537a6fbbea0 : q11EdgeS005G007082P03AtanP5 = N3.frac (495900576883754957442714072716452754087963831679201279487612667576341137177902995901585462230549040299849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G007082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P03AtanP5_exact : (q11EdgeS005G007082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G007082P03AtanP5 := by
  have hBridge1 : q11EdgeS005G007082P03AtanP5 = N3.frac (495900576883754957442714072716452754087963831679201279487612667576341137177902995901585462230549040299849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cd9c6537a6fbbea0
  have hBridge2 : q11EdgeS005G007082P03AtanP4 = N3.frac (570578878181394185343158665562230441120400106291290830143021616738057743512192716321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6c7fc5486cf6b4c9
  have hBridge3 : q11EdgeS005G007082P03AtanDown = N3.frac (-29480813363) (1099511627776) := by simp only [q11EdgeS005G007082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-29480813363 : Int) * (-29480813363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (869118356544039369769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G007082P03AtanDown * q11EdgeS005G007082P03AtanDown) = N3.frac (869118356544039369769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P03AtanDown ^ 2) = (q11EdgeS005G007082P03AtanDown * q11EdgeS005G007082P03AtanDown) := pow_two q11EdgeS005G007082P03AtanDown
  have hBridge10 : (q11EdgeS005G007082P03AtanDown ^ 2) = N3.frac (869118356544039369769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (570578878181394185343158665562230441120400106291290830143021616738057743512192716321 : Int) * (869118356544039369769 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (495900576883754957442714072716452754087963831679201279487612667576341137177902995901585462230549040299849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G007082P03AtanP4 * (q11EdgeS005G007082P03AtanDown ^ 2)) = N3.frac (495900576883754957442714072716452754087963831679201279487612667576341137177902995901585462230549040299849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (495900576883754957442714072716452754087963831679201279487612667576341137177902995901585462230549040299849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (495900576883754957442714072716452754087963831679201279487612667576341137177902995901585462230549040299849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G007082P03AtanP4 * (q11EdgeS005G007082P03AtanDown ^ 2)) = q11EdgeS005G007082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P03AtanDown ^ 2) 4 q11EdgeS005G007082P03AtanP4 q11EdgeS005G007082P03AtanP5 q11EdgeS005G007082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_08a74d86a9e54b3e : q11EdgeS005G007082P03AtanP6 = N3.frac (430996294390450149035383196078751451826129598947768316796589505086463336549843064290675815850630419702582962791821632745864881) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G007082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P03AtanP6_exact : (q11EdgeS005G007082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G007082P03AtanP6 := by
  have hBridge1 : q11EdgeS005G007082P03AtanP6 = N3.frac (430996294390450149035383196078751451826129598947768316796589505086463336549843064290675815850630419702582962791821632745864881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_08a74d86a9e54b3e
  have hBridge2 : q11EdgeS005G007082P03AtanP5 = N3.frac (495900576883754957442714072716452754087963831679201279487612667576341137177902995901585462230549040299849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cd9c6537a6fbbea0
  have hBridge3 : q11EdgeS005G007082P03AtanDown = N3.frac (-29480813363) (1099511627776) := by simp only [q11EdgeS005G007082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-29480813363 : Int) * (-29480813363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (869118356544039369769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G007082P03AtanDown * q11EdgeS005G007082P03AtanDown) = N3.frac (869118356544039369769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P03AtanDown ^ 2) = (q11EdgeS005G007082P03AtanDown * q11EdgeS005G007082P03AtanDown) := pow_two q11EdgeS005G007082P03AtanDown
  have hBridge10 : (q11EdgeS005G007082P03AtanDown ^ 2) = N3.frac (869118356544039369769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (495900576883754957442714072716452754087963831679201279487612667576341137177902995901585462230549040299849 : Int) * (869118356544039369769 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (430996294390450149035383196078751451826129598947768316796589505086463336549843064290675815850630419702582962791821632745864881 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G007082P03AtanP5 * (q11EdgeS005G007082P03AtanDown ^ 2)) = N3.frac (430996294390450149035383196078751451826129598947768316796589505086463336549843064290675815850630419702582962791821632745864881) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (430996294390450149035383196078751451826129598947768316796589505086463336549843064290675815850630419702582962791821632745864881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (430996294390450149035383196078751451826129598947768316796589505086463336549843064290675815850630419702582962791821632745864881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G007082P03AtanP5 * (q11EdgeS005G007082P03AtanDown ^ 2)) = q11EdgeS005G007082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P03AtanDown ^ 2) 5 q11EdgeS005G007082P03AtanP5 q11EdgeS005G007082P03AtanP6 q11EdgeS005G007082P03AtanP5_exact hBridge19
def q11EdgeS005G007082P03AtanSeries : QI := ⟨((-4144574300415990620952743291660811801075080921121789331707717805909872522277360676143118141653993765114407623503175515633165649524760755043416524940943210306267 : Rat) / (45045 * 2 ^ 520)), ((-4144574300275371457415706000884796363534702816125929880712008893643143448426420557453738345213877091205629201364245877571046398571466680823019255785555340043557 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G007082P03AtanShifted : QI := ⟨((6441221021549968610598679629055574194436773810734041984887442933637427695082689490389319942831301427862697203691013568353323887241899848577199871544798399305074630822786632213 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1288244204312675819815880977692453093717639986407962002052021281902927408178792745069381745844477417804112712902466004996741197414631508980987504466623244321253930272074314031 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS005G007082P03AtanPositive : QI := ⟨((6441221021549968610598679629055574194436773810734041984887442933637427695082689490389319942831301427862697203691013568353323887241899848577199871544798399305074630822786632213 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1288244204312675819815880977692453093717639986407962002052021281902927408178792745069381745844477417804112712902466004996741197414631508980987504466623244321253930272074314031 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS005G007082P03AtanValue : QI := ⟨((480312185639 : Rat) / 1099511627776), ((480312185641 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_751bafb331eccd32 : q11EdgeS005G007082P03AtanSeries.lo = N3.frac (-4144574300415990620952743291660811801075080921121789331707717805909872522277360676143118141653993765114407623503175515633165649524760755043416524940943210306267) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G007082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e0e392f6f1bc8ec6 : q11EdgeS005G007082P03AtanSeries.hi = N3.frac (-4144574300275371457415706000884796363534702816125929880712008893643143448426420557453738345213877091205629201364245877571046398571466680823019255785555340043557) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G007082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P03AtanSeries_exact : atser q11EdgeS005G007082P03AtanRatio = q11EdgeS005G007082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G007082P03AtanRatio q11EdgeS005G007082P03AtanDown q11EdgeS005G007082P03AtanUp q11EdgeS005G007082P03AtanH0 q11EdgeS005G007082P03AtanP6 q11EdgeS005G007082P03AtanSeries
    q11EdgeS005G007082P03AtanDown_exact q11EdgeS005G007082P03AtanUp_exact q11EdgeS005G007082P03AtanH0_exact q11EdgeS005G007082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G007082P03AtanDown = N3.frac (-29480813363) (1099511627776) := by simp only [q11EdgeS005G007082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G007082P03AtanUp = N3.frac (-14740406681) (549755813888) := by simp only [q11EdgeS005G007082P03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G007082P03AtanH0 = N3.frac (8945352580485057121393075395024371564292831805436425365809822518491268512028967367009439282888659694233177845447786474791213) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_42f159b533eff9df
  have hBridge7 : q11EdgeS005G007082P03AtanP6 = N3.frac (430996294390450149035383196078751451826129598947768316796589505086463336549843064290675815850630419702582962791821632745864881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_08a74d86a9e54b3e
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-29480813363 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G007082P03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-29480813363 : Int) * (8945352580485057121393075395024371564292831805436425365809822518491268512028967367009439282888659694233177845447786474791213 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-263716269891510405006183290281300996923281329534821584971318379019795703348244707396422802958121135954908963464032652224795454845379319 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G007082P03AtanDown * q11EdgeS005G007082P03AtanH0) = N3.frac (-263716269891510405006183290281300996923281329534821584971318379019795703348244707396422802958121135954908963464032652224795454845379319) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G007082P03AtanDown) = N3.frac (29480813363) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-29480813363) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (29480813363 : Int) * (430996294390450149035383196078751451826129598947768316796589505086463336549843064290675815850630419702582962791821632745864881 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (12706121315069464693267666486784105001351412233229198932844913234378564802568179725293423708230192489142206295089266977766771766777204803 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G007082P03AtanDown) * q11EdgeS005G007082P03AtanP6) = N3.frac (12706121315069464693267666486784105001351412233229198932844913234378564802568179725293423708230192489142206295089266977766771766777204803) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (12706121315069464693267666486784105001351412233229198932844913234378564802568179725293423708230192489142206295089266977766771766777204803 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (12706121315069464693267666486784105001351412233229198932844913234378564802568179725293423708230192489142206295089266977766771766777204803 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G007082P03AtanDown) * q11EdgeS005G007082P03AtanP6) / (13 : Rat)) = N3.frac (12706121315069464693267666486784105001351412233229198932844913234378564802568179725293423708230192489142206295089266977766771766777204803) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-263716269891510405006183290281300996923281329534821584971318379019795703348244707396422802958121135954908963464032652224795454845379319 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (12706121315069464693267666486784105001351412233229198932844913234378564802568179725293423708230192489142206295089266977766771766777204803 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-4144574300415990620952743291660811801075080921121789331707717805909872522277360676143118141653993765114407623503175515633165649524760755043416524940943210306267 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G007082P03AtanDown * q11EdgeS005G007082P03AtanH0) - (((-q11EdgeS005G007082P03AtanDown) * q11EdgeS005G007082P03AtanP6) / (13 : Rat))) = N3.frac (-4144574300415990620952743291660811801075080921121789331707717805909872522277360676143118141653993765114407623503175515633165649524760755043416524940943210306267) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-263716269891510405006183290281300996923281329534821584971318379019795703348244707396422802958121135954908963464032652224795454845379319 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (12706121315069464693267666486784105001351412233229198932844913234378564802568179725293423708230192489142206295089266977766771766777204803 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-4144574300415990620864689870947380410750735992368375484048352519133594173672745427428874687572196279618124197205140281683410159899792134887492796597177181021477 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G007082P03AtanDown * q11EdgeS005G007082P03AtanH0) + (((-q11EdgeS005G007082P03AtanDown) * q11EdgeS005G007082P03AtanP6) / (13 : Rat))) = N3.frac (-4144574300415990620864689870947380410750735992368375484048352519133594173672745427428874687572196279618124197205140281683410159899792134887492796597177181021477) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-14740406681 : Int) * 1099511627776 - (-29480813363 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G007082P03AtanUp - q11EdgeS005G007082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-4144574300415990620864689870947380410750735992368375484048352519133594173672745427428874687572196279618124197205140281683410159899792134887492796597177181021477 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-4144574300275371457415706000884796363534702816125929880712008893643143448426420557453738345213877091205629201364245877571046398571466680823019255785555340043557 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G007082P03AtanDown * q11EdgeS005G007082P03AtanH0) + (((-q11EdgeS005G007082P03AtanDown) * q11EdgeS005G007082P03AtanP6) / (13 : Rat))) + (q11EdgeS005G007082P03AtanUp - q11EdgeS005G007082P03AtanDown)) = N3.frac (-4144574300275371457415706000884796363534702816125929880712008893643143448426420557453738345213877091205629201364245877571046398571466680823019255785555340043557) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G007082P03AtanSeries.lo = N3.frac (-4144574300415990620952743291660811801075080921121789331707717805909872522277360676143118141653993765114407623503175515633165649524760755043416524940943210306267) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_751bafb331eccd32
  have hBridge53 : q11EdgeS005G007082P03AtanSeries.hi = N3.frac (-4144574300275371457415706000884796363534702816125929880712008893643143448426420557453738345213877091205629201364245877571046398571466680823019255785555340043557) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e0e392f6f1bc8ec6
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-4144574300415990620952743291660811801075080921121789331707717805909872522277360676143118141653993765114407623503175515633165649524760755043416524940943210306267 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-4144574300415990620952743291660811801075080921121789331707717805909872522277360676143118141653993765114407623503175515633165649524760755043416524940943210306267 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G007082P03AtanDown * q11EdgeS005G007082P03AtanH0) - (((-q11EdgeS005G007082P03AtanDown) * q11EdgeS005G007082P03AtanP6) / (13 : Rat))) = q11EdgeS005G007082P03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-4144574300275371457415706000884796363534702816125929880712008893643143448426420557453738345213877091205629201364245877571046398571466680823019255785555340043557 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-4144574300275371457415706000884796363534702816125929880712008893643143448426420557453738345213877091205629201364245877571046398571466680823019255785555340043557 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G007082P03AtanDown * q11EdgeS005G007082P03AtanH0) + (((-q11EdgeS005G007082P03AtanDown) * q11EdgeS005G007082P03AtanP6) / (13 : Rat))) + (q11EdgeS005G007082P03AtanUp - q11EdgeS005G007082P03AtanDown)) = q11EdgeS005G007082P03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_a1b0a3c03431cc39 : q11EdgeS005G007082P03AtanShifted.lo = N3.frac (6441221021549968610598679629055574194436773810734041984887442933637427695082689490389319942831301427862697203691013568353323887241899848577199871544798399305074630822786632213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G007082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7e89854af90bfdd0 : q11EdgeS005G007082P03AtanShifted.hi = N3.frac (1288244204312675819815880977692453093717639986407962002052021281902927408178792745069381745844477417804112712902466004996741197414631508980987504466623244321253930272074314031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G007082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P03AtanShifted_exact : atanS q11EdgeS005G007082P03AtanReduced = q11EdgeS005G007082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G007082P03AtanReduced q11EdgeS005G007082P03AtanRatio q11EdgeS005G007082P03AtanIndex q11EdgeS005G007082P03AtanSeries q11EdgeS005G007082P03AtanShifted
    q11EdgeS005G007082P03AtanIndex_exact q11EdgeS005G007082P03AtanRatio_exact q11EdgeS005G007082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G007082P03AtanSeries.lo = N3.frac (-4144574300415990620952743291660811801075080921121789331707717805909872522277360676143118141653993765114407623503175515633165649524760755043416524940943210306267) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_751bafb331eccd32
  have hBridge9 : q11EdgeS005G007082P03AtanSeries.hi = N3.frac (-4144574300275371457415706000884796363534702816125929880712008893643143448426420557453738345213877091205629201364245877571046398571466680823019255785555340043557) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e0e392f6f1bc8ec6
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-4144574300415990620952743291660811801075080921121789331707717805909872522277360676143118141653993765114407623503175515633165649524760755043416524940943210306267 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (6441221021549968610598679629055574194436773810734041984887442933637427695082689490389319942831301427862697203691013568353323887241899848577199871544798399305074630822786632213 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G007082P03AtanSeries.lo) = N3.frac (6441221021549968610598679629055574194436773810734041984887442933637427695082689490389319942831301427862697203691013568353323887241899848577199871544798399305074630822786632213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-4144574300275371457415706000884796363534702816125929880712008893643143448426420557453738345213877091205629201364245877571046398571466680823019255785555340043557 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1288244204312675819815880977692453093717639986407962002052021281902927408178792745069381745844477417804112712902466004996741197414631508980987504466623244321253930272074314031 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G007082P03AtanSeries.hi) = N3.frac (1288244204312675819815880977692453093717639986407962002052021281902927408178792745069381745844477417804112712902466004996741197414631508980987504466623244321253930272074314031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G007082P03AtanShifted.lo = N3.frac (6441221021549968610598679629055574194436773810734041984887442933637427695082689490389319942831301427862697203691013568353323887241899848577199871544798399305074630822786632213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a1b0a3c03431cc39
  have hBridge21 : q11EdgeS005G007082P03AtanShifted.hi = N3.frac (1288244204312675819815880977692453093717639986407962002052021281902927408178792745069381745844477417804112712902466004996741197414631508980987504466623244321253930272074314031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7e89854af90bfdd0
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (6441221021549968610598679629055574194436773810734041984887442933637427695082689490389319942831301427862697203691013568353323887241899848577199871544798399305074630822786632213 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (6441221021549968610598679629055574194436773810734041984887442933637427695082689490389319942831301427862697203691013568353323887241899848577199871544798399305074630822786632213 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G007082P03AtanSeries.lo) = q11EdgeS005G007082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (1288244204312675819815880977692453093717639986407962002052021281902927408178792745069381745844477417804112712902466004996741197414631508980987504466623244321253930272074314031 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1288244204312675819815880977692453093717639986407962002052021281902927408178792745069381745844477417804112712902466004996741197414631508980987504466623244321253930272074314031 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G007082P03AtanSeries.hi) = q11EdgeS005G007082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G007082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_c2dc670bf27a6df5 : q11EdgeS005G007082P03AtanPositive.lo = N3.frac (6441221021549968610598679629055574194436773810734041984887442933637427695082689490389319942831301427862697203691013568353323887241899848577199871544798399305074630822786632213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G007082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a888489f1e6439ba : q11EdgeS005G007082P03AtanPositive.hi = N3.frac (1288244204312675819815880977692453093717639986407962002052021281902927408178792745069381745844477417804112712902466004996741197414631508980987504466623244321253930272074314031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G007082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P03AtanPositive_exact : atanP q11EdgeS005G007082P03AtanMagnitude = q11EdgeS005G007082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G007082P03AtanMagnitude q11EdgeS005G007082P03AtanReduced q11EdgeS005G007082P03AtanShifted q11EdgeS005G007082P03AtanPositive
    q11EdgeS005G007082P03AtanReduced_exact q11EdgeS005G007082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G007082P03AtanMagnitude = N3.frac (521668662508568079) (1117236784250000000) := by simp only [q11EdgeS005G007082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1117236784250000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (521668662508568079 : Int) * 1 ≤ (1 : Int) * 1117236784250000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G007082P03AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G007082P03AtanShifted.lo = N3.frac (6441221021549968610598679629055574194436773810734041984887442933637427695082689490389319942831301427862697203691013568353323887241899848577199871544798399305074630822786632213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a1b0a3c03431cc39
  have hBridge10 : q11EdgeS005G007082P03AtanShifted.hi = N3.frac (1288244204312675819815880977692453093717639986407962002052021281902927408178792745069381745844477417804112712902466004996741197414631508980987504466623244321253930272074314031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7e89854af90bfdd0
  have hBridge11 : q11EdgeS005G007082P03AtanPositive.lo = N3.frac (6441221021549968610598679629055574194436773810734041984887442933637427695082689490389319942831301427862697203691013568353323887241899848577199871544798399305074630822786632213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c2dc670bf27a6df5
  have hBridge12 : q11EdgeS005G007082P03AtanPositive.hi = N3.frac (1288244204312675819815880977692453093717639986407962002052021281902927408178792745069381745844477417804112712902466004996741197414631508980987504466623244321253930272074314031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a888489f1e6439ba
  have hInt13 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (6441221021549968610598679629055574194436773810734041984887442933637427695082689490389319942831301427862697203691013568353323887241899848577199871544798399305074630822786632213 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (6441221021549968610598679629055574194436773810734041984887442933637427695082689490389319942831301427862697203691013568353323887241899848577199871544798399305074630822786632213 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G007082P03AtanShifted.lo = q11EdgeS005G007082P03AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt19 : (1288244204312675819815880977692453093717639986407962002052021281902927408178792745069381745844477417804112712902466004996741197414631508980987504466623244321253930272074314031 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1288244204312675819815880977692453093717639986407962002052021281902927408178792745069381745844477417804112712902466004996741197414631508980987504466623244321253930272074314031 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G007082P03AtanShifted.hi = q11EdgeS005G007082P03AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G007082P03AtanValue_exact : atanI q11EdgeS005G007082P03AtanArgument = q11EdgeS005G007082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G007082P03AtanArgument q11EdgeS005G007082P03AtanMagnitude q11EdgeS005G007082P03AtanPositive q11EdgeS005G007082P03AtanValue
    q11EdgeS005G007082P03AtanMagnitude_exact q11EdgeS005G007082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G007082P03AtanArgument = N3.frac (521668662508568079) (1117236784250000000) := by simp only [q11EdgeS005G007082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1117236784250000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1117236784250000000 ≤ (521668662508568079 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G007082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G007082P03AtanPositive.lo = N3.frac (6441221021549968610598679629055574194436773810734041984887442933637427695082689490389319942831301427862697203691013568353323887241899848577199871544798399305074630822786632213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c2dc670bf27a6df5
  have hBridge10 : q11EdgeS005G007082P03AtanPositive.hi = N3.frac (1288244204312675819815880977692453093717639986407962002052021281902927408178792745069381745844477417804112712902466004996741197414631508980987504466623244321253930272074314031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a888489f1e6439ba
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (480312185639 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (6441221021549968610598679629055574194436773810734041984887442933637427695082689490389319942831301427862697203691013568353323887241899848577199871544798399305074630822786632213 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1947704214650877137231238189600814147551979780407814995104904300728204981724816651807160872243025124905135717178908319284340677830971238219715539768375865124392176848667148288 rfl
  have hInt13 : (6441221021549968610598679629055574194436773810734041984887442933637427695082689490389319942831301427862697203691013568353323887241899848577199871544798399305074630822786632213 : Int) * 1099511627776 < ((480312185639 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12797283778617293916243174799759106233607884315993170349122581666860829704180039880664529258639010150981033351473686020576678454279969514789002812757968326875607823151332851711 rfl
  have hBridge14 : (rdn q11EdgeS005G007082P03AtanPositive.lo) = N3.frac (480312185639) 1099511627776 := root129_rdn_cert (480312185639 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((480312185641 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (1288244204312675819815880977692453093717639986407962002052021281902927408178792745069381745844477417804112712902466004996741197414631508980987504466623244321253930272074314031 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 389540848019246651009560805754180303020630375871463405057995129282678333353497793648484515379961828547595231482848908348481232071750496591315118092096570886031576263406125055 rfl
  have hInt17 : (1288244204312675819815880977692453093717639986407962002052021281902927408178792745069381745844477417804112712902466004996741197414631508980987504466623244321253930272074314031 : Int) * 1099511627776 ≤ (480312185641 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2559456750634387559685321792117803773211342443408733663787502064235128603827473512845853510796445226629638582247669959623722594350437654010428552413172267513968423736593874944 rfl
  have hBridge18 : (rup q11EdgeS005G007082P03AtanPositive.hi) = N3.frac (480312185641) 1099511627776 := root129_rup_cert (480312185641 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G007082P03AtanValue.lo = N3.frac (480312185639) (1099511627776) := by simp only [q11EdgeS005G007082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G007082P03AtanValue.hi = N3.frac (480312185641) (1099511627776) := by simp only [q11EdgeS005G007082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (480312185639 : Int) * 1099511627776 = (480312185639 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G007082P03AtanPositive.lo) = q11EdgeS005G007082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (480312185641 : Int) * 1099511627776 = (480312185641 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G007082P03AtanPositive.hi) = q11EdgeS005G007082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G007082P03 : EV := ⟨⟨((99480296811 : Rat) / 1099511627776), ((99480296815 : Rat) / 1099511627776)⟩, ⟨((513949697765 : Rat) / 2199023255552), ((513949697769 : Rat) / 2199023255552)⟩, ⟨((480312185639 : Rat) / 1099511627776), ((480312185641 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G007082P03AtU_exact : edge q11EdgeS005G007082P03U q11EdgeS005G007082Y = q11EdgeS005G007082P03 := by
  refine q11Edge082_exact q11EdgeS005G007082P03U q11EdgeS005G007082Y q11EdgeS005G007082P03LogArgument q11EdgeS005G007082P03AtanArgument q11EdgeS005G007082P03LogValue q11EdgeS005G007082P03AtanValue q11EdgeS005G007082P03
    q11EdgeS005G007082P03LogArgument_exact q11EdgeS005G007082P03AtanArgument_exact q11EdgeS005G007082P03LogValue_exact q11EdgeS005G007082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G007082P03U = N3.frac (521668662508568079) (976046616991011250) := by simp only [q11EdgeS005G007082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G007082Y = N3.frac (893789427400000) (780837293592809) := by simp only [q11EdgeS005G007082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (976046616991011250 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 976046616991011250 ≤ (521668662508568079 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G007082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (780837293592809 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 780837293592809 ≤ (893789427400000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G007082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G007082P03LogValue.lo = N3.frac (513949697765) (1099511627776) := by simp only [q11EdgeS005G007082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G007082P03LogValue.hi = N3.frac (513949697769) (1099511627776) := by simp only [q11EdgeS005G007082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (513949697765 : Int) * (2199023255552 : Int) = (513949697765 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P03LogValue.lo) = N3.frac (513949697765) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (513949697769 : Int) * (2199023255552 : Int) = (513949697769 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P03LogValue.hi) = N3.frac (513949697769) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G007082P03AtanValue.lo = N3.frac (480312185639) (1099511627776) := by simp only [q11EdgeS005G007082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G007082P03AtanValue.hi = N3.frac (480312185641) (1099511627776) := by simp only [q11EdgeS005G007082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((513949697765 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1685073557787 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P03LogValue.lo) - (1 : Rat)) = N3.frac (-1685073557787) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (976046616991011250 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (2146349209266089597295656960000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (521668662508568079 : Int) * (-1685073557787 : Int) * (2146349209266089597295656960000 : Int) = (-879050069119298593251430081173 : Int) * 976046616991011250 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G007082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P03LogValue.lo) - (1 : Rat))) = N3.frac (-879050069119298593251430081173) (2146349209266089597295656960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (780837293592809 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (13414682557913059983097856 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (893789427400000 : Int) * (480312185639 : Int) * (13414682557913059983097856 : Int) = (6707780521492567392321875 : Int) * 780837293592809 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G007082Y * q11EdgeS005G007082P03AtanValue.lo) = N3.frac (6707780521492567392321875) (13414682557913059983097856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2146349209266089597295656960000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (13414682557913059983097856 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (2146349209266089597295656960000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-879050069119298593251430081173 : Int) * 13414682557913059983097856 + (6707780521492567392321875 : Int) * 2146349209266089597295656960000) * (2146349209266089597295656960000 : Int) = (194194814319512189520069918827 : Int) * 2146349209266089597295656960000 * 13414682557913059983097856 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G007082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G007082Y * q11EdgeS005G007082P03AtanValue.lo)) = N3.frac (194194814319512189520069918827) (2146349209266089597295656960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((513949697769 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1685073557783 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P03LogValue.hi) - (1 : Rat)) = N3.frac (-1685073557783) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (976046616991011250 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (2146349209266089597295656960000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (521668662508568079 : Int) * (-1685073557783 : Int) * (2146349209266089597295656960000 : Int) = (-879050069117211918601395808857 : Int) * 976046616991011250 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G007082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P03LogValue.hi) - (1 : Rat))) = N3.frac (-879050069117211918601395808857) (2146349209266089597295656960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (780837293592809 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (13414682557913059983097856 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (893789427400000 : Int) * (480312185641 : Int) * (13414682557913059983097856 : Int) = (6707780521520498311928125 : Int) * 780837293592809 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G007082Y * q11EdgeS005G007082P03AtanValue.hi) = N3.frac (6707780521520498311928125) (13414682557913059983097856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2146349209266089597295656960000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (13414682557913059983097856 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (2146349209266089597295656960000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-879050069117211918601395808857 : Int) * 13414682557913059983097856 + (6707780521520498311928125 : Int) * 2146349209266089597295656960000) * (2146349209266089597295656960000 : Int) = (194194814326067811307104191143 : Int) * 2146349209266089597295656960000 * 13414682557913059983097856 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G007082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G007082Y * q11EdgeS005G007082P03AtanValue.hi)) = N3.frac (194194814326067811307104191143) (2146349209266089597295656960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2146349209266089597295656960000 : Nat) := by decide +kernel
  have hInt79 : (99480296811 : Int) * 2146349209266089597295656960000 ≤ (194194814319512189520069918827 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (194194814319512189520069918827 : Int) * 1099511627776 < ((99480296811 : Int)+1) * 2146349209266089597295656960000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G007082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G007082Y * q11EdgeS005G007082P03AtanValue.lo))) = N3.frac (99480296811) 1099511627776 := root129_rdn_cert (99480296811 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2146349209266089597295656960000 : Nat) := by decide +kernel
  have hInt83 : ((99480296815 : Int)-1) * 2146349209266089597295656960000 < (194194814326067811307104191143 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (194194814326067811307104191143 : Int) * 1099511627776 ≤ (99480296815 : Int) * 2146349209266089597295656960000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G007082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G007082Y * q11EdgeS005G007082P03AtanValue.hi))) = N3.frac (99480296815) 1099511627776 := root129_rup_cert (99480296815 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G007082P03.g.lo = N3.frac (99480296811) (1099511627776) := by simp only [q11EdgeS005G007082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (99480296811 : Int) * 1099511627776 = (99480296811 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G007082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G007082Y * q11EdgeS005G007082P03AtanValue.lo))) = q11EdgeS005G007082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G007082P03.g.hi = N3.frac (99480296815) (1099511627776) := by simp only [q11EdgeS005G007082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (99480296815 : Int) * 1099511627776 = (99480296815 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G007082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G007082Y * q11EdgeS005G007082P03AtanValue.hi))) = q11EdgeS005G007082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G007082P03.l.lo = N3.frac (513949697765) (2199023255552) := by simp only [q11EdgeS005G007082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (513949697765 : Int) * 2199023255552 = (513949697765 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P03LogValue.lo) = q11EdgeS005G007082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G007082P03.l.hi = N3.frac (513949697769) (2199023255552) := by simp only [q11EdgeS005G007082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (513949697769 : Int) * 2199023255552 = (513949697769 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P03LogValue.hi) = q11EdgeS005G007082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G007082P03.a.lo = N3.frac (480312185639) (1099511627776) := by simp only [q11EdgeS005G007082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (480312185639 : Int) * 1099511627776 = (480312185639 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G007082P03AtanValue.lo = q11EdgeS005G007082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G007082P03.a.hi = N3.frac (480312185641) (1099511627776) := by simp only [q11EdgeS005G007082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (480312185641 : Int) * 1099511627776 = (480312185641 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G007082P03AtanValue.hi = q11EdgeS005G007082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G007082P03_exact : edge (q11EdgeS005G007082X - pinnedEdge 3) q11EdgeS005G007082Y = q11EdgeS005G007082P03 := by
  rw [q11EdgeS005G007082P03U_exact]
  exact q11EdgeS005G007082P03AtU_exact

end Li2Lean.P0.Q11Data
end
