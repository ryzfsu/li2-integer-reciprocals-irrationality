/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G029.Coordinates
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

def q11EdgeS005G029082P03U : Rat := ((-293048116340993841 : Rat) / 481091158850611250)
def q11EdgeS005G029082P03LogArgument : Rat := ((159596324151269988215490161599933281 : Rat) / 231448703124224067264194498626562500)
def q11EdgeS005G029082P03AtanArgument : Rat := ((-97682705446997947 : Rat) / 90504220687500000)
theorem q11EdgeS005G029082P03U_exact : q11EdgeS005G029082X - pinnedEdge 3 = q11EdgeS005G029082P03U := by
  have hBridge1 : q11EdgeS005G029082X = N3.frac (30535431762552761) (1924364635402445000) := by simp only [q11EdgeS005G029082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (481091158850611250 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((30535431762552761 : Int) * 32 - (20 : Int) * 1924364635402445000) * (481091158850611250 : Int) = (-293048116340993841 : Int) * 1924364635402445000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G029082X - pinnedEdge 3) = N3.frac (-293048116340993841) (481091158850611250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G029082P03U = N3.frac (-293048116340993841) (481091158850611250) := by simp only [q11EdgeS005G029082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (481091158850611250 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (481091158850611250 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-293048116340993841 : Int) * 481091158850611250 = (-293048116340993841 : Int) * 481091158850611250 := by decide +kernel
  have hBridge12 : (q11EdgeS005G029082X - pinnedEdge 3) = q11EdgeS005G029082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G029082P03LogArgument_exact : q11EdgeS005G029082P03U ^ 2 + q11EdgeS005G029082Y ^ 2 = q11EdgeS005G029082P03LogArgument := by
  have hBridge1 : q11EdgeS005G029082P03U = N3.frac (-293048116340993841) (481091158850611250) := by simp only [q11EdgeS005G029082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (481091158850611250 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (481091158850611250 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (231448703124224067264194498626562500 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-293048116340993841 : Int) * (-293048116340993841 : Int) * (231448703124224067264194498626562500 : Int) = (85877198491004661461583911599933281 : Int) * 481091158850611250 * 481091158850611250 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082P03U * q11EdgeS005G029082P03U) = N3.frac (85877198491004661461583911599933281) (231448703124224067264194498626562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P03U ^ 2) = (q11EdgeS005G029082P03U * q11EdgeS005G029082P03U) := pow_two q11EdgeS005G029082P03U
  have hBridge8 : (q11EdgeS005G029082P03U ^ 2) = N3.frac (85877198491004661461583911599933281) (231448703124224067264194498626562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082Y = N3.frac (217210129650000) (384872927080489) := by simp only [q11EdgeS005G029082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (148127169999503403049084479121 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (217210129650000 : Int) * (217210129650000 : Int) * (148127169999503403049084479121 : Int) = (47180240422569809122500000000 : Int) * 384872927080489 * 384872927080489 := by decide +kernel
  have hBridge14 : (q11EdgeS005G029082Y * q11EdgeS005G029082Y) = N3.frac (47180240422569809122500000000) (148127169999503403049084479121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G029082Y ^ 2) = (q11EdgeS005G029082Y * q11EdgeS005G029082Y) := pow_two q11EdgeS005G029082Y
  have hBridge16 : (q11EdgeS005G029082Y ^ 2) = N3.frac (47180240422569809122500000000) (148127169999503403049084479121) := hBridge15.trans hBridge14
  have hInt17 : (231448703124224067264194498626562500 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (148127169999503403049084479121 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (231448703124224067264194498626562500 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((85877198491004661461583911599933281 : Int) * 148127169999503403049084479121 + (47180240422569809122500000000 : Int) * 231448703124224067264194498626562500) * (231448703124224067264194498626562500 : Int) = (159596324151269988215490161599933281 : Int) * 231448703124224067264194498626562500 * 148127169999503403049084479121 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G029082P03U ^ 2) + (q11EdgeS005G029082Y ^ 2)) = N3.frac (159596324151269988215490161599933281) (231448703124224067264194498626562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G029082P03LogArgument = N3.frac (159596324151269988215490161599933281) (231448703124224067264194498626562500) := by simp only [q11EdgeS005G029082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (231448703124224067264194498626562500 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (231448703124224067264194498626562500 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (159596324151269988215490161599933281 : Int) * 231448703124224067264194498626562500 = (159596324151269988215490161599933281 : Int) * 231448703124224067264194498626562500 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G029082P03U ^ 2) + (q11EdgeS005G029082Y ^ 2)) = q11EdgeS005G029082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G029082P03AtanArgument_exact : q11EdgeS005G029082P03U / q11EdgeS005G029082Y = q11EdgeS005G029082P03AtanArgument := by
  have hBridge1 : q11EdgeS005G029082P03U = N3.frac (-293048116340993841) (481091158850611250) := by simp only [q11EdgeS005G029082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082Y = N3.frac (217210129650000) (384872927080489) := by simp only [q11EdgeS005G029082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (481091158850611250 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (90504220687500000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (217210129650000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-293048116340993841 : Int) * 384872927080489 * (90504220687500000 : Int) = (-97682705446997947 : Int) * 481091158850611250 * (217210129650000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082P03U / q11EdgeS005G029082Y) = N3.frac (-97682705446997947) (90504220687500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G029082P03AtanArgument = N3.frac (-97682705446997947) (90504220687500000) := by simp only [q11EdgeS005G029082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (90504220687500000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (90504220687500000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-97682705446997947 : Int) * 90504220687500000 = (-97682705446997947 : Int) * 90504220687500000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G029082P03U / q11EdgeS005G029082Y) = q11EdgeS005G029082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G029082P03LogK : Int := 0
def q11EdgeS005G029082P03LogDown : Rat := ((758172380255 : Rat) / 1099511627776)
def q11EdgeS005G029082P03LogUp : Rat := ((23692886883 : Rat) / 34359738368)
def q11EdgeS005G029082P03LogY : Rat := ((-341339247521 : Rat) / 1857684008031)
theorem q11EdgeS005G029082P03LogK_exact : logRed q11EdgeS005G029082P03LogArgument = q11EdgeS005G029082P03LogK := by
  have hBridge1 : q11EdgeS005G029082P03LogArgument = N3.frac (159596324151269988215490161599933281) (231448703124224067264194498626562500) := by simp only [q11EdgeS005G029082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (231448703124224067264194498626562500 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-79335124731018998529639864904791879 : Int) * 159596324151269988215490161599933281 + (54705833786233674191825898965122138 : Int) * 231448703124224067264194498626562500 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G029082P03LogArgument.num = (159596324151269988215490161599933281 : Int) ∧ q11EdgeS005G029082P03LogArgument.den = (231448703124224067264194498626562500 : Nat) := N3.canonical hInt2 (-79335124731018998529639864904791879) (54705833786233674191825898965122138) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 116 ≤ 159596324151269988215490161599933281 := by decide +kernel
  have hInt6 : (159596324151269988215490161599933281 : Nat) < 2 ^ (116 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 159596324151269988215490161599933281 = 116 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 117 ≤ 231448703124224067264194498626562500 := by decide +kernel
  have hInt9 : (231448703124224067264194498626562500 : Nat) < 2 ^ (117 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 231448703124224067264194498626562500 = 117 := N3.log2 hInt8 hInt9
  have hInt11 : (-1 : Int) < 0 := by decide +kernel
  have hInt12 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge13 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge13]
  have hBridge16 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge15
  have hBridge17 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge16.trans hBridge14
  have hInt18 : (231448703124224067264194498626562500 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (115724351562112033632097249313281250 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (159596324151269988215490161599933281 : Int) * 2 * (115724351562112033632097249313281250 : Int) = (159596324151269988215490161599933281 : Int) * 231448703124224067264194498626562500 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G029082P03LogArgument / pow2z (-1 : Int)) = N3.frac (159596324151269988215490161599933281) (115724351562112033632097249313281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : 0 < (115724351562112033632097249313281250 : Int) := by decide +kernel
  have hInt42 : (4 : Int) * 115724351562112033632097249313281250 < (159596324151269988215490161599933281 : Int) * 3 := by decide +kernel
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS005G029082P03LogArgument / pow2z (-1 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (116 : Int) - 117 = -1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G029082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G029082P03LogArgument.den : Int) = -1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 159596324151269988215490161599933281 : Int) - (Nat.log2 231448703124224067264194498626562500 : Int)) = -1
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS005G029082P03LogArgument (-1) he hBridge43
theorem q11EdgeS005G029082P03LogDown_exact : rdn (q11EdgeS005G029082P03LogArgument / pow2z q11EdgeS005G029082P03LogK) = q11EdgeS005G029082P03LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G029082P03LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G029082P03LogK]
  have hBridge8 : pow2z q11EdgeS005G029082P03LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082P03LogArgument = N3.frac (159596324151269988215490161599933281) (231448703124224067264194498626562500) := by simp only [q11EdgeS005G029082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (231448703124224067264194498626562500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (231448703124224067264194498626562500 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (159596324151269988215490161599933281 : Int) * 1 * (231448703124224067264194498626562500 : Int) = (159596324151269988215490161599933281 : Int) * 231448703124224067264194498626562500 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082P03LogArgument / pow2z q11EdgeS005G029082P03LogK) = N3.frac (159596324151269988215490161599933281) (231448703124224067264194498626562500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (231448703124224067264194498626562500 : Nat) := by decide +kernel
  have hInt17 : (758172380255 : Int) * 231448703124224067264194498626562500 ≤ (159596324151269988215490161599933281 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (159596324151269988215490161599933281 : Int) * 1099511627776 < ((758172380255 : Int)+1) * 231448703124224067264194498626562500 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G029082P03LogArgument / pow2z q11EdgeS005G029082P03LogK)) = N3.frac (758172380255) 1099511627776 := root129_rdn_cert (758172380255 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G029082P03LogDown = N3.frac (758172380255) (1099511627776) := by simp only [q11EdgeS005G029082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (758172380255 : Int) * 1099511627776 = (758172380255 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G029082P03LogArgument / pow2z q11EdgeS005G029082P03LogK)) = q11EdgeS005G029082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G029082P03LogUp_exact : rup (q11EdgeS005G029082P03LogArgument / pow2z q11EdgeS005G029082P03LogK) = q11EdgeS005G029082P03LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G029082P03LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G029082P03LogK]
  have hBridge8 : pow2z q11EdgeS005G029082P03LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082P03LogArgument = N3.frac (159596324151269988215490161599933281) (231448703124224067264194498626562500) := by simp only [q11EdgeS005G029082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (231448703124224067264194498626562500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (231448703124224067264194498626562500 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (159596324151269988215490161599933281 : Int) * 1 * (231448703124224067264194498626562500 : Int) = (159596324151269988215490161599933281 : Int) * 231448703124224067264194498626562500 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082P03LogArgument / pow2z q11EdgeS005G029082P03LogK) = N3.frac (159596324151269988215490161599933281) (231448703124224067264194498626562500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (231448703124224067264194498626562500 : Nat) := by decide +kernel
  have hInt17 : ((758172380256 : Int)-1) * 231448703124224067264194498626562500 < (159596324151269988215490161599933281 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (159596324151269988215490161599933281 : Int) * 1099511627776 ≤ (758172380256 : Int) * 231448703124224067264194498626562500 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G029082P03LogArgument / pow2z q11EdgeS005G029082P03LogK)) = N3.frac (758172380256) 1099511627776 := root129_rup_cert (758172380256 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G029082P03LogUp = N3.frac (23692886883) (34359738368) := by simp only [q11EdgeS005G029082P03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (758172380256 : Int) * 34359738368 = (23692886883 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G029082P03LogArgument / pow2z q11EdgeS005G029082P03LogK)) = q11EdgeS005G029082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G029082P03LogY_exact : logCoordinate q11EdgeS005G029082P03LogDown = q11EdgeS005G029082P03LogY := by
  have hBridge1 : q11EdgeS005G029082P03LogDown = N3.frac (758172380255) (1099511627776) := by simp only [q11EdgeS005G029082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((758172380255 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-341339247521 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G029082P03LogDown - (1 : Rat)) = N3.frac (-341339247521) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((758172380255 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1857684008031 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G029082P03LogDown + (1 : Rat)) = N3.frac (1857684008031) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1857684008031 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1857684008031 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-341339247521 : Int) * 1099511627776 * (1857684008031 : Int) = (-341339247521 : Int) * 1099511627776 * (1857684008031 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G029082P03LogDown - (1 : Rat)) / (q11EdgeS005G029082P03LogDown + (1 : Rat))) = N3.frac (-341339247521) (1857684008031) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G029082P03LogDown = ((q11EdgeS005G029082P03LogDown - (1 : Rat)) / (q11EdgeS005G029082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G029082P03LogDown = N3.frac (-341339247521) (1857684008031) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G029082P03LogY = N3.frac (-341339247521) (1857684008031) := by simp only [q11EdgeS005G029082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1857684008031 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1857684008031 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-341339247521 : Int) * 1857684008031 = (-341339247521 : Int) * 1857684008031 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G029082P03LogDown = q11EdgeS005G029082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G029082P03LogH0 : Rat := ((63535796450030932768257912537784952502574346638419211080497802659701690617271698447913927646538602635538464345035906940861444 : Rat) / 62814209615508980348998306013661376985241846075491934625641925346351017805772577556337462754984621268174413718260393784802795)
def q11EdgeS005G029082P03LogH1 : Rat := ((6193214862184518397115776771905498297209387083351285239865179686802746032840354747690428313406518489 : Rat) / 18201794822500987943789072337526179450583009550595458294832531646902365809524790889740523498728151595)
def q11EdgeS005G029082P03LogH2 : Rat := ((1080999385635770587426199384340674550377523412789892249949398445127605650464 : Rat) / 5274369235693187523238577164312642170406545920788851657913135769562013132395)
def q11EdgeS005G029082P03LogH3 : Rat := ((44845905042103706673172891561920854595531948000317 : Rat) / 305672831780710280346454304538210300061799292045039)
def q11EdgeS005G029082P03LogH4 : Rat := ((1444796331397005471825020 : Rat) / 12653629536878441732488857)
def q11EdgeS005G029082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G029082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G029082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G029082P03LogP1 : Rat := ((116512481898202504645441 : Rat) / 3450989873694120472496961)
def q11EdgeS005G029082P03LogP2 : Rat := ((13575158438078966320076451849585461185122084481 : Rat) / 11909331108339361571939778098891310392018154235521)
def q11EdgeS005G029082P03LogP3 : Rat := ((1581675401781906549908767850528701527537332107492660840320123753501121 : Rat) / 41098981057349513168092809072566042886284773408744298633089369632950751681)
def q11EdgeS005G029082P03LogP4 : Rat := ((184284926618946560456613543941707977061106850080680898861970753937897866412847644590501039361 : Rat) / 141832167448059646315239524707996203511036438056587986712980766079758694619673695244731351938141441)
def q11EdgeS005G029082P03LogP5 : Rat := ((21471494176801588022755638629028071241313885157335853872036340896462641944524438846953494066093649381790341290203201 : Rat) / 489461373627342704018168618288270470014871527860976113966040976724813125759266838101330878610269776115644782220210860660801)
def q11EdgeS005G029082P03LogP6 : Rat := ((2501697076601955513354331659592016570677793287027302913236783866685774367992564376772355026103648543347476422294003643158926479705348256641 : Rat) / 1689126243952374107398358993237289342139687027467807574178983736544511510120951284990380921733527691591878076117002097092275256226612631542924325761)
theorem q11EdgeS005G029082P03LogH6_exact : hsum (q11EdgeS005G029082P03LogY ^ 2) 6 0 = q11EdgeS005G029082P03LogH6 := by
  have hBridge1 : q11EdgeS005G029082P03LogY = N3.frac (-341339247521) (1857684008031) := by simp only [q11EdgeS005G029082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1857684008031 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1857684008031 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3450989873694120472496961 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-341339247521 : Int) * (-341339247521 : Int) * (3450989873694120472496961 : Int) = (116512481898202504645441 : Int) * 1857684008031 * 1857684008031 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082P03LogY * q11EdgeS005G029082P03LogY) = N3.frac (116512481898202504645441) (3450989873694120472496961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P03LogY ^ 2) = (q11EdgeS005G029082P03LogY * q11EdgeS005G029082P03LogY) := pow_two q11EdgeS005G029082P03LogY
  have hBridge8 : (q11EdgeS005G029082P03LogY ^ 2) = N3.frac (116512481898202504645441) (3450989873694120472496961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082P03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G029082P03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G029082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G029082P03LogH5_exact : hsum (q11EdgeS005G029082P03LogY ^ 2) 5 1 = q11EdgeS005G029082P03LogH5 := by
  have hBridge1 : q11EdgeS005G029082P03LogY = N3.frac (-341339247521) (1857684008031) := by simp only [q11EdgeS005G029082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1857684008031 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1857684008031 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3450989873694120472496961 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-341339247521 : Int) * (-341339247521 : Int) * (3450989873694120472496961 : Int) = (116512481898202504645441 : Int) * 1857684008031 * 1857684008031 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082P03LogY * q11EdgeS005G029082P03LogY) = N3.frac (116512481898202504645441) (3450989873694120472496961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P03LogY ^ 2) = (q11EdgeS005G029082P03LogY * q11EdgeS005G029082P03LogY) := pow_two q11EdgeS005G029082P03LogY
  have hBridge8 : (q11EdgeS005G029082P03LogY ^ 2) = N3.frac (116512481898202504645441) (3450989873694120472496961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082P03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G029082P03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G029082P03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G029082P03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3450989873694120472496961 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (116512481898202504645441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3450989873694120472496961 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G029082P03LogY ^ 2) * q11EdgeS005G029082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G029082P03LogY ^ 2) * q11EdgeS005G029082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G029082P03LogY ^ 2) * q11EdgeS005G029082P03LogH6)) = q11EdgeS005G029082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G029082P03LogY ^ 2) 5 0 q11EdgeS005G029082P03LogH6 q11EdgeS005G029082P03LogH5 q11EdgeS005G029082P03LogH6_exact hBridge32
theorem q11EdgeS005G029082P03LogH4_exact : hsum (q11EdgeS005G029082P03LogY ^ 2) 4 2 = q11EdgeS005G029082P03LogH4 := by
  have hBridge1 : q11EdgeS005G029082P03LogY = N3.frac (-341339247521) (1857684008031) := by simp only [q11EdgeS005G029082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1857684008031 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1857684008031 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3450989873694120472496961 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-341339247521 : Int) * (-341339247521 : Int) * (3450989873694120472496961 : Int) = (116512481898202504645441 : Int) * 1857684008031 * 1857684008031 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082P03LogY * q11EdgeS005G029082P03LogY) = N3.frac (116512481898202504645441) (3450989873694120472496961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P03LogY ^ 2) = (q11EdgeS005G029082P03LogY * q11EdgeS005G029082P03LogY) := pow_two q11EdgeS005G029082P03LogY
  have hBridge8 : (q11EdgeS005G029082P03LogY ^ 2) = N3.frac (116512481898202504645441) (3450989873694120472496961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082P03LogH4 = N3.frac (1444796331397005471825020) (12653629536878441732488857) := by simp only [q11EdgeS005G029082P03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G029082P03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G029082P03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3450989873694120472496961 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (37960888610635325197466571 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (116512481898202504645441 : Int) * (1 : Int) * (37960888610635325197466571 : Int) = (116512481898202504645441 : Int) * 3450989873694120472496961 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G029082P03LogY ^ 2) * q11EdgeS005G029082P03LogH5) = N3.frac (116512481898202504645441) (37960888610635325197466571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (37960888610635325197466571 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (12653629536878441732488857 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 37960888610635325197466571 + (116512481898202504645441 : Int) * 9) * (12653629536878441732488857 : Int) = (1444796331397005471825020 : Int) * 9 * 37960888610635325197466571 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G029082P03LogY ^ 2) * q11EdgeS005G029082P03LogH5)) = N3.frac (1444796331397005471825020) (12653629536878441732488857) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12653629536878441732488857 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (12653629536878441732488857 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1444796331397005471825020 : Int) * 12653629536878441732488857 = (1444796331397005471825020 : Int) * 12653629536878441732488857 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G029082P03LogY ^ 2) * q11EdgeS005G029082P03LogH5)) = q11EdgeS005G029082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G029082P03LogY ^ 2) 4 1 q11EdgeS005G029082P03LogH5 q11EdgeS005G029082P03LogH4 q11EdgeS005G029082P03LogH5_exact hBridge32
theorem q11EdgeS005G029082P03LogH3_exact : hsum (q11EdgeS005G029082P03LogY ^ 2) 3 3 = q11EdgeS005G029082P03LogH3 := by
  have hBridge1 : q11EdgeS005G029082P03LogY = N3.frac (-341339247521) (1857684008031) := by simp only [q11EdgeS005G029082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1857684008031 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1857684008031 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3450989873694120472496961 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-341339247521 : Int) * (-341339247521 : Int) * (3450989873694120472496961 : Int) = (116512481898202504645441 : Int) * 1857684008031 * 1857684008031 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082P03LogY * q11EdgeS005G029082P03LogY) = N3.frac (116512481898202504645441) (3450989873694120472496961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P03LogY ^ 2) = (q11EdgeS005G029082P03LogY * q11EdgeS005G029082P03LogY) := pow_two q11EdgeS005G029082P03LogY
  have hBridge8 : (q11EdgeS005G029082P03LogY ^ 2) = N3.frac (116512481898202504645441) (3450989873694120472496961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082P03LogH3 = N3.frac (44845905042103706673172891561920854595531948000317) (305672831780710280346454304538210300061799292045039) := by simp only [q11EdgeS005G029082P03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G029082P03LogH4 = N3.frac (1444796331397005471825020) (12653629536878441732488857) := by simp only [q11EdgeS005G029082P03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3450989873694120472496961 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (12653629536878441732488857 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (43667547397244325763779186362601471437399898863577 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (116512481898202504645441 : Int) * (1444796331397005471825020 : Int) * (43667547397244325763779186362601471437399898863577 : Int) = (168336806408482987056243599902769022590292733820 : Int) * 3450989873694120472496961 * 12653629536878441732488857 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G029082P03LogY ^ 2) * q11EdgeS005G029082P03LogH4) = N3.frac (168336806408482987056243599902769022590292733820) (43667547397244325763779186362601471437399898863577) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (43667547397244325763779186362601471437399898863577 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (305672831780710280346454304538210300061799292045039 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 43667547397244325763779186362601471437399898863577 + (168336806408482987056243599902769022590292733820 : Int) * 7) * (305672831780710280346454304538210300061799292045039 : Int) = (44845905042103706673172891561920854595531948000317 : Int) * 7 * 43667547397244325763779186362601471437399898863577 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G029082P03LogY ^ 2) * q11EdgeS005G029082P03LogH4)) = N3.frac (44845905042103706673172891561920854595531948000317) (305672831780710280346454304538210300061799292045039) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (305672831780710280346454304538210300061799292045039 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (305672831780710280346454304538210300061799292045039 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (44845905042103706673172891561920854595531948000317 : Int) * 305672831780710280346454304538210300061799292045039 = (44845905042103706673172891561920854595531948000317 : Int) * 305672831780710280346454304538210300061799292045039 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G029082P03LogY ^ 2) * q11EdgeS005G029082P03LogH4)) = q11EdgeS005G029082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G029082P03LogY ^ 2) 3 2 q11EdgeS005G029082P03LogH4 q11EdgeS005G029082P03LogH3 q11EdgeS005G029082P03LogH4_exact hBridge32
theorem q11EdgeS005G029082P03LogH2_exact : hsum (q11EdgeS005G029082P03LogY ^ 2) 2 4 = q11EdgeS005G029082P03LogH2 := by
  have hBridge1 : q11EdgeS005G029082P03LogY = N3.frac (-341339247521) (1857684008031) := by simp only [q11EdgeS005G029082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1857684008031 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1857684008031 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3450989873694120472496961 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-341339247521 : Int) * (-341339247521 : Int) * (3450989873694120472496961 : Int) = (116512481898202504645441 : Int) * 1857684008031 * 1857684008031 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082P03LogY * q11EdgeS005G029082P03LogY) = N3.frac (116512481898202504645441) (3450989873694120472496961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P03LogY ^ 2) = (q11EdgeS005G029082P03LogY * q11EdgeS005G029082P03LogY) := pow_two q11EdgeS005G029082P03LogY
  have hBridge8 : (q11EdgeS005G029082P03LogY ^ 2) = N3.frac (116512481898202504645441) (3450989873694120472496961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082P03LogH2 = N3.frac (1080999385635770587426199384340674550377523412789892249949398445127605650464) (5274369235693187523238577164312642170406545920788851657913135769562013132395) := by simp only [q11EdgeS005G029082P03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G029082P03LogH3 = N3.frac (44845905042103706673172891561920854595531948000317) (305672831780710280346454304538210300061799292045039) := by simp only [q11EdgeS005G029082P03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3450989873694120472496961 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (305672831780710280346454304538210300061799292045039 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1054873847138637504647715432862528434081309184157770331582627153912402626479 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (116512481898202504645441 : Int) * (44845905042103706673172891561920854595531948000317 : Int) * (1054873847138637504647715432862528434081309184157770331582627153912402626479 : Int) = (5225107699426616555696790295629223259242845726424383673354258243040604797 : Int) * 3450989873694120472496961 * 305672831780710280346454304538210300061799292045039 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G029082P03LogY ^ 2) * q11EdgeS005G029082P03LogH3) = N3.frac (5225107699426616555696790295629223259242845726424383673354258243040604797) (1054873847138637504647715432862528434081309184157770331582627153912402626479) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1054873847138637504647715432862528434081309184157770331582627153912402626479 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (5274369235693187523238577164312642170406545920788851657913135769562013132395 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1054873847138637504647715432862528434081309184157770331582627153912402626479 + (5225107699426616555696790295629223259242845726424383673354258243040604797 : Int) * 5) * (5274369235693187523238577164312642170406545920788851657913135769562013132395 : Int) = (1080999385635770587426199384340674550377523412789892249949398445127605650464 : Int) * 5 * 1054873847138637504647715432862528434081309184157770331582627153912402626479 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G029082P03LogY ^ 2) * q11EdgeS005G029082P03LogH3)) = N3.frac (1080999385635770587426199384340674550377523412789892249949398445127605650464) (5274369235693187523238577164312642170406545920788851657913135769562013132395) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5274369235693187523238577164312642170406545920788851657913135769562013132395 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5274369235693187523238577164312642170406545920788851657913135769562013132395 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1080999385635770587426199384340674550377523412789892249949398445127605650464 : Int) * 5274369235693187523238577164312642170406545920788851657913135769562013132395 = (1080999385635770587426199384340674550377523412789892249949398445127605650464 : Int) * 5274369235693187523238577164312642170406545920788851657913135769562013132395 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G029082P03LogY ^ 2) * q11EdgeS005G029082P03LogH3)) = q11EdgeS005G029082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G029082P03LogY ^ 2) 2 3 q11EdgeS005G029082P03LogH3 q11EdgeS005G029082P03LogH2 q11EdgeS005G029082P03LogH3_exact hBridge32
theorem q11EdgeS005G029082P03LogH1_exact : hsum (q11EdgeS005G029082P03LogY ^ 2) 1 5 = q11EdgeS005G029082P03LogH1 := by
  have hBridge1 : q11EdgeS005G029082P03LogY = N3.frac (-341339247521) (1857684008031) := by simp only [q11EdgeS005G029082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1857684008031 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1857684008031 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3450989873694120472496961 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-341339247521 : Int) * (-341339247521 : Int) * (3450989873694120472496961 : Int) = (116512481898202504645441 : Int) * 1857684008031 * 1857684008031 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082P03LogY * q11EdgeS005G029082P03LogY) = N3.frac (116512481898202504645441) (3450989873694120472496961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P03LogY ^ 2) = (q11EdgeS005G029082P03LogY * q11EdgeS005G029082P03LogY) := pow_two q11EdgeS005G029082P03LogY
  have hBridge8 : (q11EdgeS005G029082P03LogY ^ 2) = N3.frac (116512481898202504645441) (3450989873694120472496961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082P03LogH1 = N3.frac (6193214862184518397115776771905498297209387083351285239865179686802746032840354747690428313406518489) (18201794822500987943789072337526179450583009550595458294832531646902365809524790889740523498728151595) := by simp only [q11EdgeS005G029082P03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G029082P03LogH2 = N3.frac (1080999385635770587426199384340674550377523412789892249949398445127605650464) (5274369235693187523238577164312642170406545920788851657913135769562013132395) := by simp only [q11EdgeS005G029082P03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3450989873694120472496961 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (5274369235693187523238577164312642170406545920788851657913135769562013132395 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (18201794822500987943789072337526179450583009550595458294832531646902365809524790889740523498728151595 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (116512481898202504645441 : Int) * (1080999385635770587426199384340674550377523412789892249949398445127605650464 : Int) * (18201794822500987943789072337526179450583009550595458294832531646902365809524790889740523498728151595 : Int) = (125949921350855749186085992730105147015050566486132474921002471168624096332091117776920480497134624 : Int) * 3450989873694120472496961 * 5274369235693187523238577164312642170406545920788851657913135769562013132395 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G029082P03LogY ^ 2) * q11EdgeS005G029082P03LogH2) = N3.frac (125949921350855749186085992730105147015050566486132474921002471168624096332091117776920480497134624) (18201794822500987943789072337526179450583009550595458294832531646902365809524790889740523498728151595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (18201794822500987943789072337526179450583009550595458294832531646902365809524790889740523498728151595 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (18201794822500987943789072337526179450583009550595458294832531646902365809524790889740523498728151595 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 18201794822500987943789072337526179450583009550595458294832531646902365809524790889740523498728151595 + (125949921350855749186085992730105147015050566486132474921002471168624096332091117776920480497134624 : Int) * 3) * (18201794822500987943789072337526179450583009550595458294832531646902365809524790889740523498728151595 : Int) = (6193214862184518397115776771905498297209387083351285239865179686802746032840354747690428313406518489 : Int) * 3 * 18201794822500987943789072337526179450583009550595458294832531646902365809524790889740523498728151595 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G029082P03LogY ^ 2) * q11EdgeS005G029082P03LogH2)) = N3.frac (6193214862184518397115776771905498297209387083351285239865179686802746032840354747690428313406518489) (18201794822500987943789072337526179450583009550595458294832531646902365809524790889740523498728151595) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18201794822500987943789072337526179450583009550595458294832531646902365809524790889740523498728151595 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (18201794822500987943789072337526179450583009550595458294832531646902365809524790889740523498728151595 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (6193214862184518397115776771905498297209387083351285239865179686802746032840354747690428313406518489 : Int) * 18201794822500987943789072337526179450583009550595458294832531646902365809524790889740523498728151595 = (6193214862184518397115776771905498297209387083351285239865179686802746032840354747690428313406518489 : Int) * 18201794822500987943789072337526179450583009550595458294832531646902365809524790889740523498728151595 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G029082P03LogY ^ 2) * q11EdgeS005G029082P03LogH2)) = q11EdgeS005G029082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G029082P03LogY ^ 2) 1 4 q11EdgeS005G029082P03LogH2 q11EdgeS005G029082P03LogH1 q11EdgeS005G029082P03LogH2_exact hBridge32
theorem q11EdgeS005G029082P03LogH0_exact : hsum (q11EdgeS005G029082P03LogY ^ 2) 0 6 = q11EdgeS005G029082P03LogH0 := by
  have hBridge1 : q11EdgeS005G029082P03LogY = N3.frac (-341339247521) (1857684008031) := by simp only [q11EdgeS005G029082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1857684008031 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1857684008031 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3450989873694120472496961 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-341339247521 : Int) * (-341339247521 : Int) * (3450989873694120472496961 : Int) = (116512481898202504645441 : Int) * 1857684008031 * 1857684008031 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082P03LogY * q11EdgeS005G029082P03LogY) = N3.frac (116512481898202504645441) (3450989873694120472496961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P03LogY ^ 2) = (q11EdgeS005G029082P03LogY * q11EdgeS005G029082P03LogY) := pow_two q11EdgeS005G029082P03LogY
  have hBridge8 : (q11EdgeS005G029082P03LogY ^ 2) = N3.frac (116512481898202504645441) (3450989873694120472496961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082P03LogH0 = N3.frac (63535796450030932768257912537784952502574346638419211080497802659701690617271698447913927646538602635538464345035906940861444) (62814209615508980348998306013661376985241846075491934625641925346351017805772577556337462754984621268174413718260393784802795) := by simp only [q11EdgeS005G029082P03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G029082P03LogH1 = N3.frac (6193214862184518397115776771905498297209387083351285239865179686802746032840354747690428313406518489) (18201794822500987943789072337526179450583009550595458294832531646902365809524790889740523498728151595) := by simp only [q11EdgeS005G029082P03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3450989873694120472496961 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (18201794822500987943789072337526179450583009550595458294832531646902365809524790889740523498728151595 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (62814209615508980348998306013661376985241846075491934625641925346351017805772577556337462754984621268174413718260393784802795 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (116512481898202504645441 : Int) * (6193214862184518397115776771905498297209387083351285239865179686802746032840354747690428313406518489 : Int) * (62814209615508980348998306013661376985241846075491934625641925346351017805772577556337462754984621268174413718260393784802795 : Int) = (721586834521952419259606524123575517332500562927276454855877313350672811499120891576464891553981367364050626775513156058649 : Int) * 3450989873694120472496961 * 18201794822500987943789072337526179450583009550595458294832531646902365809524790889740523498728151595 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G029082P03LogY ^ 2) * q11EdgeS005G029082P03LogH1) = N3.frac (721586834521952419259606524123575517332500562927276454855877313350672811499120891576464891553981367364050626775513156058649) (62814209615508980348998306013661376985241846075491934625641925346351017805772577556337462754984621268174413718260393784802795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (62814209615508980348998306013661376985241846075491934625641925346351017805772577556337462754984621268174413718260393784802795 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (62814209615508980348998306013661376985241846075491934625641925346351017805772577556337462754984621268174413718260393784802795 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 62814209615508980348998306013661376985241846075491934625641925346351017805772577556337462754984621268174413718260393784802795 + (721586834521952419259606524123575517332500562927276454855877313350672811499120891576464891553981367364050626775513156058649 : Int) * 1) * (62814209615508980348998306013661376985241846075491934625641925346351017805772577556337462754984621268174413718260393784802795 : Int) = (63535796450030932768257912537784952502574346638419211080497802659701690617271698447913927646538602635538464345035906940861444 : Int) * 1 * 62814209615508980348998306013661376985241846075491934625641925346351017805772577556337462754984621268174413718260393784802795 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G029082P03LogY ^ 2) * q11EdgeS005G029082P03LogH1)) = N3.frac (63535796450030932768257912537784952502574346638419211080497802659701690617271698447913927646538602635538464345035906940861444) (62814209615508980348998306013661376985241846075491934625641925346351017805772577556337462754984621268174413718260393784802795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (62814209615508980348998306013661376985241846075491934625641925346351017805772577556337462754984621268174413718260393784802795 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (62814209615508980348998306013661376985241846075491934625641925346351017805772577556337462754984621268174413718260393784802795 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (63535796450030932768257912537784952502574346638419211080497802659701690617271698447913927646538602635538464345035906940861444 : Int) * 62814209615508980348998306013661376985241846075491934625641925346351017805772577556337462754984621268174413718260393784802795 = (63535796450030932768257912537784952502574346638419211080497802659701690617271698447913927646538602635538464345035906940861444 : Int) * 62814209615508980348998306013661376985241846075491934625641925346351017805772577556337462754984621268174413718260393784802795 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G029082P03LogY ^ 2) * q11EdgeS005G029082P03LogH1)) = q11EdgeS005G029082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G029082P03LogY ^ 2) 0 5 q11EdgeS005G029082P03LogH1 q11EdgeS005G029082P03LogH0 q11EdgeS005G029082P03LogH1_exact hBridge32
theorem q11EdgeS005G029082P03LogP0_exact : (q11EdgeS005G029082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G029082P03LogP0 := by
  have hBridge1 : q11EdgeS005G029082P03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G029082P03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G029082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G029082P03LogP1_exact : (q11EdgeS005G029082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G029082P03LogP1 := by
  have hBridge1 : q11EdgeS005G029082P03LogP1 = N3.frac (116512481898202504645441) (3450989873694120472496961) := by simp only [q11EdgeS005G029082P03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082P03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G029082P03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082P03LogY = N3.frac (-341339247521) (1857684008031) := by simp only [q11EdgeS005G029082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1857684008031 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1857684008031 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3450989873694120472496961 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-341339247521 : Int) * (-341339247521 : Int) * (3450989873694120472496961 : Int) = (116512481898202504645441 : Int) * 1857684008031 * 1857684008031 := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082P03LogY * q11EdgeS005G029082P03LogY) = N3.frac (116512481898202504645441) (3450989873694120472496961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P03LogY ^ 2) = (q11EdgeS005G029082P03LogY * q11EdgeS005G029082P03LogY) := pow_two q11EdgeS005G029082P03LogY
  have hBridge10 : (q11EdgeS005G029082P03LogY ^ 2) = N3.frac (116512481898202504645441) (3450989873694120472496961) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3450989873694120472496961 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3450989873694120472496961 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (116512481898202504645441 : Int) * (3450989873694120472496961 : Int) = (116512481898202504645441 : Int) * 1 * 3450989873694120472496961 := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082P03LogP0 * (q11EdgeS005G029082P03LogY ^ 2)) = N3.frac (116512481898202504645441) (3450989873694120472496961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3450989873694120472496961 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3450989873694120472496961 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (116512481898202504645441 : Int) * 3450989873694120472496961 = (116512481898202504645441 : Int) * 3450989873694120472496961 := by decide +kernel
  have hBridge19 : (q11EdgeS005G029082P03LogP0 * (q11EdgeS005G029082P03LogY ^ 2)) = q11EdgeS005G029082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P03LogY ^ 2) 0 q11EdgeS005G029082P03LogP0 q11EdgeS005G029082P03LogP1 q11EdgeS005G029082P03LogP0_exact hBridge19
theorem q11EdgeS005G029082P03LogP2_exact : (q11EdgeS005G029082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G029082P03LogP2 := by
  have hBridge1 : q11EdgeS005G029082P03LogP2 = N3.frac (13575158438078966320076451849585461185122084481) (11909331108339361571939778098891310392018154235521) := by simp only [q11EdgeS005G029082P03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082P03LogP1 = N3.frac (116512481898202504645441) (3450989873694120472496961) := by simp only [q11EdgeS005G029082P03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082P03LogY = N3.frac (-341339247521) (1857684008031) := by simp only [q11EdgeS005G029082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1857684008031 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1857684008031 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3450989873694120472496961 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-341339247521 : Int) * (-341339247521 : Int) * (3450989873694120472496961 : Int) = (116512481898202504645441 : Int) * 1857684008031 * 1857684008031 := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082P03LogY * q11EdgeS005G029082P03LogY) = N3.frac (116512481898202504645441) (3450989873694120472496961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P03LogY ^ 2) = (q11EdgeS005G029082P03LogY * q11EdgeS005G029082P03LogY) := pow_two q11EdgeS005G029082P03LogY
  have hBridge10 : (q11EdgeS005G029082P03LogY ^ 2) = N3.frac (116512481898202504645441) (3450989873694120472496961) := hBridge9.trans hBridge8
  have hInt11 : (3450989873694120472496961 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3450989873694120472496961 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (11909331108339361571939778098891310392018154235521 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (116512481898202504645441 : Int) * (116512481898202504645441 : Int) * (11909331108339361571939778098891310392018154235521 : Int) = (13575158438078966320076451849585461185122084481 : Int) * 3450989873694120472496961 * 3450989873694120472496961 := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082P03LogP1 * (q11EdgeS005G029082P03LogY ^ 2)) = N3.frac (13575158438078966320076451849585461185122084481) (11909331108339361571939778098891310392018154235521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11909331108339361571939778098891310392018154235521 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (11909331108339361571939778098891310392018154235521 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (13575158438078966320076451849585461185122084481 : Int) * 11909331108339361571939778098891310392018154235521 = (13575158438078966320076451849585461185122084481 : Int) * 11909331108339361571939778098891310392018154235521 := by decide +kernel
  have hBridge19 : (q11EdgeS005G029082P03LogP1 * (q11EdgeS005G029082P03LogY ^ 2)) = q11EdgeS005G029082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P03LogY ^ 2) 1 q11EdgeS005G029082P03LogP1 q11EdgeS005G029082P03LogP2 q11EdgeS005G029082P03LogP1_exact hBridge19
theorem q11EdgeS005G029082P03LogP3_exact : (q11EdgeS005G029082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G029082P03LogP3 := by
  have hBridge1 : q11EdgeS005G029082P03LogP3 = N3.frac (1581675401781906549908767850528701527537332107492660840320123753501121) (41098981057349513168092809072566042886284773408744298633089369632950751681) := by simp only [q11EdgeS005G029082P03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082P03LogP2 = N3.frac (13575158438078966320076451849585461185122084481) (11909331108339361571939778098891310392018154235521) := by simp only [q11EdgeS005G029082P03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082P03LogY = N3.frac (-341339247521) (1857684008031) := by simp only [q11EdgeS005G029082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1857684008031 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1857684008031 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3450989873694120472496961 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-341339247521 : Int) * (-341339247521 : Int) * (3450989873694120472496961 : Int) = (116512481898202504645441 : Int) * 1857684008031 * 1857684008031 := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082P03LogY * q11EdgeS005G029082P03LogY) = N3.frac (116512481898202504645441) (3450989873694120472496961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P03LogY ^ 2) = (q11EdgeS005G029082P03LogY * q11EdgeS005G029082P03LogY) := pow_two q11EdgeS005G029082P03LogY
  have hBridge10 : (q11EdgeS005G029082P03LogY ^ 2) = N3.frac (116512481898202504645441) (3450989873694120472496961) := hBridge9.trans hBridge8
  have hInt11 : (11909331108339361571939778098891310392018154235521 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3450989873694120472496961 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (41098981057349513168092809072566042886284773408744298633089369632950751681 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (13575158438078966320076451849585461185122084481 : Int) * (116512481898202504645441 : Int) * (41098981057349513168092809072566042886284773408744298633089369632950751681 : Int) = (1581675401781906549908767850528701527537332107492660840320123753501121 : Int) * 11909331108339361571939778098891310392018154235521 * 3450989873694120472496961 := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082P03LogP2 * (q11EdgeS005G029082P03LogY ^ 2)) = N3.frac (1581675401781906549908767850528701527537332107492660840320123753501121) (41098981057349513168092809072566042886284773408744298633089369632950751681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (41098981057349513168092809072566042886284773408744298633089369632950751681 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (41098981057349513168092809072566042886284773408744298633089369632950751681 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1581675401781906549908767850528701527537332107492660840320123753501121 : Int) * 41098981057349513168092809072566042886284773408744298633089369632950751681 = (1581675401781906549908767850528701527537332107492660840320123753501121 : Int) * 41098981057349513168092809072566042886284773408744298633089369632950751681 := by decide +kernel
  have hBridge19 : (q11EdgeS005G029082P03LogP2 * (q11EdgeS005G029082P03LogY ^ 2)) = q11EdgeS005G029082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P03LogY ^ 2) 2 q11EdgeS005G029082P03LogP2 q11EdgeS005G029082P03LogP3 q11EdgeS005G029082P03LogP2_exact hBridge19
theorem q11EdgeS005G029082P03LogP4_exact : (q11EdgeS005G029082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G029082P03LogP4 := by
  have hBridge1 : q11EdgeS005G029082P03LogP4 = N3.frac (184284926618946560456613543941707977061106850080680898861970753937897866412847644590501039361) (141832167448059646315239524707996203511036438056587986712980766079758694619673695244731351938141441) := by simp only [q11EdgeS005G029082P03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082P03LogP3 = N3.frac (1581675401781906549908767850528701527537332107492660840320123753501121) (41098981057349513168092809072566042886284773408744298633089369632950751681) := by simp only [q11EdgeS005G029082P03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082P03LogY = N3.frac (-341339247521) (1857684008031) := by simp only [q11EdgeS005G029082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1857684008031 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1857684008031 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3450989873694120472496961 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-341339247521 : Int) * (-341339247521 : Int) * (3450989873694120472496961 : Int) = (116512481898202504645441 : Int) * 1857684008031 * 1857684008031 := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082P03LogY * q11EdgeS005G029082P03LogY) = N3.frac (116512481898202504645441) (3450989873694120472496961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P03LogY ^ 2) = (q11EdgeS005G029082P03LogY * q11EdgeS005G029082P03LogY) := pow_two q11EdgeS005G029082P03LogY
  have hBridge10 : (q11EdgeS005G029082P03LogY ^ 2) = N3.frac (116512481898202504645441) (3450989873694120472496961) := hBridge9.trans hBridge8
  have hInt11 : (41098981057349513168092809072566042886284773408744298633089369632950751681 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3450989873694120472496961 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (141832167448059646315239524707996203511036438056587986712980766079758694619673695244731351938141441 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1581675401781906549908767850528701527537332107492660840320123753501121 : Int) * (116512481898202504645441 : Int) * (141832167448059646315239524707996203511036438056587986712980766079758694619673695244731351938141441 : Int) = (184284926618946560456613543941707977061106850080680898861970753937897866412847644590501039361 : Int) * 41098981057349513168092809072566042886284773408744298633089369632950751681 * 3450989873694120472496961 := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082P03LogP3 * (q11EdgeS005G029082P03LogY ^ 2)) = N3.frac (184284926618946560456613543941707977061106850080680898861970753937897866412847644590501039361) (141832167448059646315239524707996203511036438056587986712980766079758694619673695244731351938141441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (141832167448059646315239524707996203511036438056587986712980766079758694619673695244731351938141441 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (141832167448059646315239524707996203511036438056587986712980766079758694619673695244731351938141441 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (184284926618946560456613543941707977061106850080680898861970753937897866412847644590501039361 : Int) * 141832167448059646315239524707996203511036438056587986712980766079758694619673695244731351938141441 = (184284926618946560456613543941707977061106850080680898861970753937897866412847644590501039361 : Int) * 141832167448059646315239524707996203511036438056587986712980766079758694619673695244731351938141441 := by decide +kernel
  have hBridge19 : (q11EdgeS005G029082P03LogP3 * (q11EdgeS005G029082P03LogY ^ 2)) = q11EdgeS005G029082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P03LogY ^ 2) 3 q11EdgeS005G029082P03LogP3 q11EdgeS005G029082P03LogP4 q11EdgeS005G029082P03LogP3_exact hBridge19
theorem q11EdgeS005G029082P03LogP5_exact : (q11EdgeS005G029082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G029082P03LogP5 := by
  have hBridge1 : q11EdgeS005G029082P03LogP5 = N3.frac (21471494176801588022755638629028071241313885157335853872036340896462641944524438846953494066093649381790341290203201) (489461373627342704018168618288270470014871527860976113966040976724813125759266838101330878610269776115644782220210860660801) := by simp only [q11EdgeS005G029082P03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082P03LogP4 = N3.frac (184284926618946560456613543941707977061106850080680898861970753937897866412847644590501039361) (141832167448059646315239524707996203511036438056587986712980766079758694619673695244731351938141441) := by simp only [q11EdgeS005G029082P03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082P03LogY = N3.frac (-341339247521) (1857684008031) := by simp only [q11EdgeS005G029082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1857684008031 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1857684008031 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3450989873694120472496961 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-341339247521 : Int) * (-341339247521 : Int) * (3450989873694120472496961 : Int) = (116512481898202504645441 : Int) * 1857684008031 * 1857684008031 := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082P03LogY * q11EdgeS005G029082P03LogY) = N3.frac (116512481898202504645441) (3450989873694120472496961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P03LogY ^ 2) = (q11EdgeS005G029082P03LogY * q11EdgeS005G029082P03LogY) := pow_two q11EdgeS005G029082P03LogY
  have hBridge10 : (q11EdgeS005G029082P03LogY ^ 2) = N3.frac (116512481898202504645441) (3450989873694120472496961) := hBridge9.trans hBridge8
  have hInt11 : (141832167448059646315239524707996203511036438056587986712980766079758694619673695244731351938141441 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3450989873694120472496961 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (489461373627342704018168618288270470014871527860976113966040976724813125759266838101330878610269776115644782220210860660801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (184284926618946560456613543941707977061106850080680898861970753937897866412847644590501039361 : Int) * (116512481898202504645441 : Int) * (489461373627342704018168618288270470014871527860976113966040976724813125759266838101330878610269776115644782220210860660801 : Int) = (21471494176801588022755638629028071241313885157335853872036340896462641944524438846953494066093649381790341290203201 : Int) * 141832167448059646315239524707996203511036438056587986712980766079758694619673695244731351938141441 * 3450989873694120472496961 := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082P03LogP4 * (q11EdgeS005G029082P03LogY ^ 2)) = N3.frac (21471494176801588022755638629028071241313885157335853872036340896462641944524438846953494066093649381790341290203201) (489461373627342704018168618288270470014871527860976113966040976724813125759266838101330878610269776115644782220210860660801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (489461373627342704018168618288270470014871527860976113966040976724813125759266838101330878610269776115644782220210860660801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (489461373627342704018168618288270470014871527860976113966040976724813125759266838101330878610269776115644782220210860660801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (21471494176801588022755638629028071241313885157335853872036340896462641944524438846953494066093649381790341290203201 : Int) * 489461373627342704018168618288270470014871527860976113966040976724813125759266838101330878610269776115644782220210860660801 = (21471494176801588022755638629028071241313885157335853872036340896462641944524438846953494066093649381790341290203201 : Int) * 489461373627342704018168618288270470014871527860976113966040976724813125759266838101330878610269776115644782220210860660801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G029082P03LogP4 * (q11EdgeS005G029082P03LogY ^ 2)) = q11EdgeS005G029082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P03LogY ^ 2) 4 q11EdgeS005G029082P03LogP4 q11EdgeS005G029082P03LogP5 q11EdgeS005G029082P03LogP4_exact hBridge19
theorem q11EdgeS005G029082P03LogP6_exact : (q11EdgeS005G029082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G029082P03LogP6 := by
  have hBridge1 : q11EdgeS005G029082P03LogP6 = N3.frac (2501697076601955513354331659592016570677793287027302913236783866685774367992564376772355026103648543347476422294003643158926479705348256641) (1689126243952374107398358993237289342139687027467807574178983736544511510120951284990380921733527691591878076117002097092275256226612631542924325761) := by simp only [q11EdgeS005G029082P03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082P03LogP5 = N3.frac (21471494176801588022755638629028071241313885157335853872036340896462641944524438846953494066093649381790341290203201) (489461373627342704018168618288270470014871527860976113966040976724813125759266838101330878610269776115644782220210860660801) := by simp only [q11EdgeS005G029082P03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082P03LogY = N3.frac (-341339247521) (1857684008031) := by simp only [q11EdgeS005G029082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1857684008031 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1857684008031 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3450989873694120472496961 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-341339247521 : Int) * (-341339247521 : Int) * (3450989873694120472496961 : Int) = (116512481898202504645441 : Int) * 1857684008031 * 1857684008031 := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082P03LogY * q11EdgeS005G029082P03LogY) = N3.frac (116512481898202504645441) (3450989873694120472496961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P03LogY ^ 2) = (q11EdgeS005G029082P03LogY * q11EdgeS005G029082P03LogY) := pow_two q11EdgeS005G029082P03LogY
  have hBridge10 : (q11EdgeS005G029082P03LogY ^ 2) = N3.frac (116512481898202504645441) (3450989873694120472496961) := hBridge9.trans hBridge8
  have hInt11 : (489461373627342704018168618288270470014871527860976113966040976724813125759266838101330878610269776115644782220210860660801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3450989873694120472496961 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1689126243952374107398358993237289342139687027467807574178983736544511510120951284990380921733527691591878076117002097092275256226612631542924325761 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (21471494176801588022755638629028071241313885157335853872036340896462641944524438846953494066093649381790341290203201 : Int) * (116512481898202504645441 : Int) * (1689126243952374107398358993237289342139687027467807574178983736544511510120951284990380921733527691591878076117002097092275256226612631542924325761 : Int) = (2501697076601955513354331659592016570677793287027302913236783866685774367992564376772355026103648543347476422294003643158926479705348256641 : Int) * 489461373627342704018168618288270470014871527860976113966040976724813125759266838101330878610269776115644782220210860660801 * 3450989873694120472496961 := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082P03LogP5 * (q11EdgeS005G029082P03LogY ^ 2)) = N3.frac (2501697076601955513354331659592016570677793287027302913236783866685774367992564376772355026103648543347476422294003643158926479705348256641) (1689126243952374107398358993237289342139687027467807574178983736544511510120951284990380921733527691591878076117002097092275256226612631542924325761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1689126243952374107398358993237289342139687027467807574178983736544511510120951284990380921733527691591878076117002097092275256226612631542924325761 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1689126243952374107398358993237289342139687027467807574178983736544511510120951284990380921733527691591878076117002097092275256226612631542924325761 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2501697076601955513354331659592016570677793287027302913236783866685774367992564376772355026103648543347476422294003643158926479705348256641 : Int) * 1689126243952374107398358993237289342139687027467807574178983736544511510120951284990380921733527691591878076117002097092275256226612631542924325761 = (2501697076601955513354331659592016570677793287027302913236783866685774367992564376772355026103648543347476422294003643158926479705348256641 : Int) * 1689126243952374107398358993237289342139687027467807574178983736544511510120951284990380921733527691591878076117002097092275256226612631542924325761 := by decide +kernel
  have hBridge19 : (q11EdgeS005G029082P03LogP5 * (q11EdgeS005G029082P03LogY ^ 2)) = q11EdgeS005G029082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P03LogY ^ 2) 5 q11EdgeS005G029082P03LogP5 q11EdgeS005G029082P03LogP6 q11EdgeS005G029082P03LogP5_exact hBridge19
def q11EdgeS005G029082P03LogPositive : QI := ⟨((-204350069811 : Rat) / 549755813888), ((-408700138381 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G029082P03LogPositive_exact : logPos q11EdgeS005G029082P03LogArgument q11EdgeS005G029082P03LogK = q11EdgeS005G029082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G029082P03LogArgument q11EdgeS005G029082P03LogK q11EdgeS005G029082P03LogDown q11EdgeS005G029082P03LogUp q11EdgeS005G029082P03LogY q11EdgeS005G029082P03LogH0 q11EdgeS005G029082P03LogP6 q11EdgeS005G029082P03LogPositive
    q11EdgeS005G029082P03LogDown_exact q11EdgeS005G029082P03LogUp_exact q11EdgeS005G029082P03LogY_exact q11EdgeS005G029082P03LogH0_exact q11EdgeS005G029082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G029082P03LogDown = N3.frac (758172380255) (1099511627776) := by simp only [q11EdgeS005G029082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G029082P03LogUp = N3.frac (23692886883) (34359738368) := by simp only [q11EdgeS005G029082P03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G029082P03LogY = N3.frac (-341339247521) (1857684008031) := by simp only [q11EdgeS005G029082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G029082P03LogH0 = N3.frac (63535796450030932768257912537784952502574346638419211080497802659701690617271698447913927646538602635538464345035906940861444) (62814209615508980348998306013661376985241846075491934625641925346351017805772577556337462754984621268174413718260393784802795) := by simp only [q11EdgeS005G029082P03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G029082P03LogP6 = N3.frac (2501697076601955513354331659592016570677793287027302913236783866685774367992564376772355026103648543347476422294003643158926479705348256641) (1689126243952374107398358993237289342139687027467807574178983736544511510120951284990380921733527691591878076117002097092275256226612631542924325761) := by simp only [q11EdgeS005G029082P03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (758172380255 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G029082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1857684008031 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-341339247521 : Int) * 1 < (0 : Int) * 1857684008031 := by decide +kernel
  have hBridge16 : q11EdgeS005G029082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G029082P03LogY) = N3.frac (341339247521) (1857684008031) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-341339247521) (1857684008031))
  have hInt18 : (1857684008031 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (62814209615508980348998306013661376985241846075491934625641925346351017805772577556337462754984621268174413718260393784802795 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (116688952679838102072801190291487917039166532153381424915376721423641046618043848963326773515477014561228810978501557939076817912531246645 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-341339247521 : Int) * (63535796450030932768257912537784952502574346638419211080497802659701690617271698447913927646538602635538464345035906940861444 : Int) * (116688952679838102072801190291487917039166532153381424915376721423641046618043848963326773515477014561228810978501557939076817912531246645 : Int) = (-21687260950900981668290897339701747167345453296916229379167585317956527505631067554220563675045125083893526832186444586919426342481480324 : Int) * 1857684008031 * 62814209615508980348998306013661376985241846075491934625641925346351017805772577556337462754984621268174413718260393784802795 := by decide +kernel
  have hBridge22 : (q11EdgeS005G029082P03LogY * q11EdgeS005G029082P03LogH0) = N3.frac (-21687260950900981668290897339701747167345453296916229379167585317956527505631067554220563675045125083893526832186444586919426342481480324) (116688952679838102072801190291487917039166532153381424915376721423641046618043848963326773515477014561228810978501557939076817912531246645) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (116688952679838102072801190291487917039166532153381424915376721423641046618043848963326773515477014561228810978501557939076817912531246645 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (116688952679838102072801190291487917039166532153381424915376721423641046618043848963326773515477014561228810978501557939076817912531246645 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-21687260950900981668290897339701747167345453296916229379167585317956527505631067554220563675045125083893526832186444586919426342481480324 : Int) * (116688952679838102072801190291487917039166532153381424915376721423641046618043848963326773515477014561228810978501557939076817912531246645 : Int) = (-43374521901801963336581794679403494334690906593832458758335170635913055011262135108441127350090250167787053664372889173838852684962960648 : Int) * 1 * 116688952679838102072801190291487917039166532153381424915376721423641046618043848963326773515477014561228810978501557939076817912531246645 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G029082P03LogY * q11EdgeS005G029082P03LogH0)) = N3.frac (-43374521901801963336581794679403494334690906593832458758335170635913055011262135108441127350090250167787053664372889173838852684962960648) (116688952679838102072801190291487917039166532153381424915376721423641046618043848963326773515477014561228810978501557939076817912531246645) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1857684008031 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1689126243952374107398358993237289342139687027467807574178983736544511510120951284990380921733527691591878076117002097092275256226612631542924325761 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3137862810935795006509729584509241688952093062658333163225073851870372708356501204687430561967375838669127323127709753030410108836141242571111877098222784186591 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (341339247521 : Int) * (2501697076601955513354331659592016570677793287027302913236783866685774367992564376772355026103648543347476422294003643158926479705348256641 : Int) * (3137862810935795006509729584509241688952093062658333163225073851870372708356501204687430561967375838669127323127709753030410108836141242571111877098222784186591 : Int) = (853927397652796990565484835331006058094120873538684747386374955552635002925771271690625995325281706338875352420124432186300563996785051721088131036961 : Int) * 1857684008031 * 1689126243952374107398358993237289342139687027467807574178983736544511510120951284990380921733527691591878076117002097092275256226612631542924325761 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G029082P03LogY) * q11EdgeS005G029082P03LogP6) = N3.frac (853927397652796990565484835331006058094120873538684747386374955552635002925771271690625995325281706338875352420124432186300563996785051721088131036961) (3137862810935795006509729584509241688952093062658333163225073851870372708356501204687430561967375838669127323127709753030410108836141242571111877098222784186591) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1857684008031 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1857684008031 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3450989873694120472496961 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-341339247521 : Int) * (-341339247521 : Int) * (3450989873694120472496961 : Int) = (116512481898202504645441 : Int) * 1857684008031 * 1857684008031 := by decide +kernel
  have hBridge37 : (q11EdgeS005G029082P03LogY * q11EdgeS005G029082P03LogY) = N3.frac (116512481898202504645441) (3450989873694120472496961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G029082P03LogY ^ 2) = (q11EdgeS005G029082P03LogY * q11EdgeS005G029082P03LogY) := pow_two q11EdgeS005G029082P03LogY
  have hBridge39 : (q11EdgeS005G029082P03LogY ^ 2) = N3.frac (116512481898202504645441) (3450989873694120472496961) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (3450989873694120472496961 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (3450989873694120472496961 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 3450989873694120472496961 - (116512481898202504645441 : Int) * 1) * (3450989873694120472496961 : Int) = (3334477391795917967851520 : Int) * 1 * 3450989873694120472496961 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G029082P03LogY ^ 2)) = N3.frac (3334477391795917967851520) (3450989873694120472496961) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3137862810935795006509729584509241688952093062658333163225073851870372708356501204687430561967375838669127323127709753030410108836141242571111877098222784186591 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3450989873694120472496961 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (3031922139609848158361803060844519292201018177983460641632506445623066552826095120027089019991780480807442945722033649619288331692277674583253367565266840453120 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3334477391795917967851520 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (853927397652796990565484835331006058094120873538684747386374955552635002925771271690625995325281706338875352420124432186300563996785051721088131036961 : Int) * 3450989873694120472496961 * (3031922139609848158361803060844519292201018177983460641632506445623066552826095120027089019991780480807442945722033649619288331692277674583253367565266840453120 : Int) = (853927397652796990565484835331006058094120873538684747386374955552635002925771271690625995325281706338875352420124432186300563996785051721088131036961 : Int) * 3137862810935795006509729584509241688952093062658333163225073851870372708356501204687430561967375838669127323127709753030410108836141242571111877098222784186591 * (3334477391795917967851520 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G029082P03LogY) * q11EdgeS005G029082P03LogP6) / ((1 : Rat) - (q11EdgeS005G029082P03LogY ^ 2))) = N3.frac (853927397652796990565484835331006058094120873538684747386374955552635002925771271690625995325281706338875352420124432186300563996785051721088131036961) (3031922139609848158361803060844519292201018177983460641632506445623066552826095120027089019991780480807442945722033649619288331692277674583253367565266840453120) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (3031922139609848158361803060844519292201018177983460641632506445623066552826095120027089019991780480807442945722033649619288331692277674583253367565266840453120 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (1515961069804924079180901530422259646100509088991730320816253222811533276413047560013544509995890240403721472861016824809644165846138837291626683782633420226560 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (853927397652796990565484835331006058094120873538684747386374955552635002925771271690625995325281706338875352420124432186300563996785051721088131036961 : Int) * (1515961069804924079180901530422259646100509088991730320816253222811533276413047560013544509995890240403721472861016824809644165846138837291626683782633420226560 : Int) = (853927397652796990565484835331006058094120873538684747386374955552635002925771271690625995325281706338875352420124432186300563996785051721088131036961 : Int) * 1 * 3031922139609848158361803060844519292201018177983460641632506445623066552826095120027089019991780480807442945722033649619288331692277674583253367565266840453120 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G029082P03LogY) * q11EdgeS005G029082P03LogP6) / ((1 : Rat) - (q11EdgeS005G029082P03LogY ^ 2)))) = N3.frac (853927397652796990565484835331006058094120873538684747386374955552635002925771271690625995325281706338875352420124432186300563996785051721088131036961) (1515961069804924079180901530422259646100509088991730320816253222811533276413047560013544509995890240403721472861016824809644165846138837291626683782633420226560) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge61 : (q11EdgeS005G029082P03LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G029082P03LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge62 : (q11EdgeS005G029082P03LogK : Rat) = N3.frac (0) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G029082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((23692886883 : Int) * 1099511627776 - (758172380255 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G029082P03LogUp - q11EdgeS005G029082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (758172380255 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (758172380255 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (758172380255 : Int) = (1 : Int) * 1099511627776 * (758172380255 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G029082P03LogUp - q11EdgeS005G029082P03LogDown) / q11EdgeS005G029082P03LogDown) = N3.frac (1) (758172380255) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (116688952679838102072801190291487917039166532153381424915376721423641046618043848963326773515477014561228810978501557939076817912531246645 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (1515961069804924079180901530422259646100509088991730320816253222811533276413047560013544509995890240403721472861016824809644165846138837291626683782633420226560 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (23345800474995830819385883568502798549947839970472646940570299631297612456760932424208585453936709702217310682059659102068520154030538094291050930252554671489024 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-43374521901801963336581794679403494334690906593832458758335170635913055011262135108441127350090250167787053664372889173838852684962960648 : Int) * 1515961069804924079180901530422259646100509088991730320816253222811533276413047560013544509995890240403721472861016824809644165846138837291626683782633420226560 - (853927397652796990565484835331006058094120873538684747386374955552635002925771271690625995325281706338875352420124432186300563996785051721088131036961 : Int) * 116688952679838102072801190291487917039166532153381424915376721423641046618043848963326773515477014561228810978501557939076817912531246645) * (23345800474995830819385883568502798549947839970472646940570299631297612456760932424208585453936709702217310682059659102068520154030538094291050930252554671489024 : Int) = (-8677881772841413737884456620665956771871400742613222725517820232664466106060044264658870245208084382083234570872906323741271766039042870977340615438166589988297 : Int) * 116688952679838102072801190291487917039166532153381424915376721423641046618043848963326773515477014561228810978501557939076817912531246645 * 1515961069804924079180901530422259646100509088991730320816253222811533276413047560013544509995890240403721472861016824809644165846138837291626683782633420226560 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G029082P03LogY * q11EdgeS005G029082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G029082P03LogY) * q11EdgeS005G029082P03LogP6) / ((1 : Rat) - (q11EdgeS005G029082P03LogY ^ 2))))) = N3.frac (-8677881772841413737884456620665956771871400742613222725517820232664466106060044264658870245208084382083234570872906323741271766039042870977340615438166589988297) (23345800474995830819385883568502798549947839970472646940570299631297612456760932424208585453936709702217310682059659102068520154030538094291050930252554671489024) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G029082P03LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (23345800474995830819385883568502798549947839970472646940570299631297612456760932424208585453936709702217310682059659102068520154030538094291050930252554671489024 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (23345800474995830819385883568502798549947839970472646940570299631297612456760932424208585453936709702217310682059659102068520154030538094291050930252554671489024 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-8677881772841413737884456620665956771871400742613222725517820232664466106060044264658870245208084382083234570872906323741271766039042870977340615438166589988297 : Int) * 1 + (0 : Int) * 23345800474995830819385883568502798549947839970472646940570299631297612456760932424208585453936709702217310682059659102068520154030538094291050930252554671489024) * (23345800474995830819385883568502798549947839970472646940570299631297612456760932424208585453936709702217310682059659102068520154030538094291050930252554671489024 : Int) = (-8677881772841413737884456620665956771871400742613222725517820232664466106060044264658870245208084382083234570872906323741271766039042870977340615438166589988297 : Int) * 23345800474995830819385883568502798549947839970472646940570299631297612456760932424208585453936709702217310682059659102068520154030538094291050930252554671489024 * 1 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G029082P03LogY * q11EdgeS005G029082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G029082P03LogY) * q11EdgeS005G029082P03LogP6) / ((1 : Rat) - (q11EdgeS005G029082P03LogY ^ 2))))) + ((q11EdgeS005G029082P03LogK : Rat) * L2.lo)) = N3.frac (-8677881772841413737884456620665956771871400742613222725517820232664466106060044264658870245208084382083234570872906323741271766039042870977340615438166589988297) (23345800474995830819385883568502798549947839970472646940570299631297612456760932424208585453936709702217310682059659102068520154030538094291050930252554671489024) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (116688952679838102072801190291487917039166532153381424915376721423641046618043848963326773515477014561228810978501557939076817912531246645 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1515961069804924079180901530422259646100509088991730320816253222811533276413047560013544509995890240403721472861016824809644165846138837291626683782633420226560 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (116729002374979154096929417842513992749739199852363234702851498156488062283804662121042927269683548511086553410298295510342600770152690471455254651262773357445120 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-43374521901801963336581794679403494334690906593832458758335170635913055011262135108441127350090250167787053664372889173838852684962960648 : Int) * 1515961069804924079180901530422259646100509088991730320816253222811533276413047560013544509995890240403721472861016824809644165846138837291626683782633420226560 + (853927397652796990565484835331006058094120873538684747386374955552635002925771271690625995325281706338875352420124432186300563996785051721088131036961 : Int) * 116688952679838102072801190291487917039166532153381424915376721423641046618043848963326773515477014561228810978501557939076817912531246645) * (116729002374979154096929417842513992749739199852363234702851498156488062283804662121042927269683548511086553410298295510342600770152690471455254651262773357445120 : Int) = (-43389408732702249450891546556245119218382070766571499102631650065820587375194430872725575385684018630322790078177727346007196273504927499381805112143260770249491 : Int) * 116688952679838102072801190291487917039166532153381424915376721423641046618043848963326773515477014561228810978501557939076817912531246645 * 1515961069804924079180901530422259646100509088991730320816253222811533276413047560013544509995890240403721472861016824809644165846138837291626683782633420226560 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G029082P03LogY * q11EdgeS005G029082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G029082P03LogY) * q11EdgeS005G029082P03LogP6) / ((1 : Rat) - (q11EdgeS005G029082P03LogY ^ 2))))) = N3.frac (-43389408732702249450891546556245119218382070766571499102631650065820587375194430872725575385684018630322790078177727346007196273504927499381805112143260770249491) (116729002374979154096929417842513992749739199852363234702851498156488062283804662121042927269683548511086553410298295510342600770152690471455254651262773357445120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (116729002374979154096929417842513992749739199852363234702851498156488062283804662121042927269683548511086553410298295510342600770152690471455254651262773357445120 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (758172380255 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (116729002374979154096929417842513992749739199852363234702851498156488062283804662121042927269683548511086553410298295510342600770152690471455254651262773357445120 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-43389408732702249450891546556245119218382070766571499102631650065820587375194430872725575385684018630322790078177727346007196273504927499381805112143260770249491 : Int) * 758172380255 + (1 : Int) * 116729002374979154096929417842513992749739199852363234702851498156488062283804662121042927269683548511086553410298295510342600770152690471455254651262773357445120) * (116729002374979154096929417842513992749739199852363234702851498156488062283804662121042927269683548511086553410298295510342600770152690471455254651262773357445120 : Int) = (-43389408732548288418526164041461664726709961717474575534494483522207017556764712081618694955156084577271345016326531892753882752731791905899748809678732983675667 : Int) * 116729002374979154096929417842513992749739199852363234702851498156488062283804662121042927269683548511086553410298295510342600770152690471455254651262773357445120 * 758172380255 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G029082P03LogY * q11EdgeS005G029082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G029082P03LogY) * q11EdgeS005G029082P03LogP6) / ((1 : Rat) - (q11EdgeS005G029082P03LogY ^ 2))))) + ((q11EdgeS005G029082P03LogUp - q11EdgeS005G029082P03LogDown) / q11EdgeS005G029082P03LogDown)) = N3.frac (-43389408732548288418526164041461664726709961717474575534494483522207017556764712081618694955156084577271345016326531892753882752731791905899748809678732983675667) (116729002374979154096929417842513992749739199852363234702851498156488062283804662121042927269683548511086553410298295510342600770152690471455254651262773357445120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G029082P03LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (116729002374979154096929417842513992749739199852363234702851498156488062283804662121042927269683548511086553410298295510342600770152690471455254651262773357445120 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (116729002374979154096929417842513992749739199852363234702851498156488062283804662121042927269683548511086553410298295510342600770152690471455254651262773357445120 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-43389408732548288418526164041461664726709961717474575534494483522207017556764712081618694955156084577271345016326531892753882752731791905899748809678732983675667 : Int) * 1 + (0 : Int) * 116729002374979154096929417842513992749739199852363234702851498156488062283804662121042927269683548511086553410298295510342600770152690471455254651262773357445120) * (116729002374979154096929417842513992749739199852363234702851498156488062283804662121042927269683548511086553410298295510342600770152690471455254651262773357445120 : Int) = (-43389408732548288418526164041461664726709961717474575534494483522207017556764712081618694955156084577271345016326531892753882752731791905899748809678732983675667 : Int) * 116729002374979154096929417842513992749739199852363234702851498156488062283804662121042927269683548511086553410298295510342600770152690471455254651262773357445120 * 1 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G029082P03LogY * q11EdgeS005G029082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G029082P03LogY) * q11EdgeS005G029082P03LogP6) / ((1 : Rat) - (q11EdgeS005G029082P03LogY ^ 2))))) + ((q11EdgeS005G029082P03LogUp - q11EdgeS005G029082P03LogDown) / q11EdgeS005G029082P03LogDown)) + ((q11EdgeS005G029082P03LogK : Rat) * L2.hi)) = N3.frac (-43389408732548288418526164041461664726709961717474575534494483522207017556764712081618694955156084577271345016326531892753882752731791905899748809678732983675667) (116729002374979154096929417842513992749739199852363234702851498156488062283804662121042927269683548511086553410298295510342600770152690471455254651262773357445120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (23345800474995830819385883568502798549947839970472646940570299631297612456760932424208585453936709702217310682059659102068520154030538094291050930252554671489024 : Nat) := by decide +kernel
  have hInt114 : (-408700139622 : Int) * 23345800474995830819385883568502798549947839970472646940570299631297612456760932424208585453936709702217310682059659102068520154030538094291050930252554671489024 ≤ (-8677881772841413737884456620665956771871400742613222725517820232664466106060044264658870245208084382083234570872906323741271766039042870977340615438166589988297 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (-8677881772841413737884456620665956771871400742613222725517820232664466106060044264658870245208084382083234570872906323741271766039042870977340615438166589988297 : Int) * 1099511627776 < ((-408700139622 : Int)+1) * 23345800474995830819385883568502798549947839970472646940570299631297612456760932424208585453936709702217310682059659102068520154030538094291050930252554671489024 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G029082P03LogY * q11EdgeS005G029082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G029082P03LogY) * q11EdgeS005G029082P03LogP6) / ((1 : Rat) - (q11EdgeS005G029082P03LogY ^ 2))))) + ((q11EdgeS005G029082P03LogK : Rat) * L2.lo))) = N3.frac (-408700139622) 1099511627776 := root129_rdn_cert (-408700139622 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (116729002374979154096929417842513992749739199852363234702851498156488062283804662121042927269683548511086553410298295510342600770152690471455254651262773357445120 : Nat) := by decide +kernel
  have hInt118 : ((-408700138381 : Int)-1) * 116729002374979154096929417842513992749739199852363234702851498156488062283804662121042927269683548511086553410298295510342600770152690471455254651262773357445120 < (-43389408732548288418526164041461664726709961717474575534494483522207017556764712081618694955156084577271345016326531892753882752731791905899748809678732983675667 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (-43389408732548288418526164041461664726709961717474575534494483522207017556764712081618694955156084577271345016326531892753882752731791905899748809678732983675667 : Int) * 1099511627776 ≤ (-408700138381 : Int) * 116729002374979154096929417842513992749739199852363234702851498156488062283804662121042927269683548511086553410298295510342600770152690471455254651262773357445120 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G029082P03LogY * q11EdgeS005G029082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G029082P03LogY) * q11EdgeS005G029082P03LogP6) / ((1 : Rat) - (q11EdgeS005G029082P03LogY ^ 2))))) + ((q11EdgeS005G029082P03LogUp - q11EdgeS005G029082P03LogDown) / q11EdgeS005G029082P03LogDown)) + ((q11EdgeS005G029082P03LogK : Rat) * L2.hi))) = N3.frac (-408700138381) 1099511627776 := root129_rup_cert (-408700138381 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G029082P03LogPositive.lo = N3.frac (-204350069811) (549755813888) := by simp only [q11EdgeS005G029082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G029082P03LogPositive.hi = N3.frac (-408700138381) (1099511627776) := by simp only [q11EdgeS005G029082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (-408700139622 : Int) * 549755813888 = (-204350069811 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G029082P03LogY * q11EdgeS005G029082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G029082P03LogY) * q11EdgeS005G029082P03LogP6) / ((1 : Rat) - (q11EdgeS005G029082P03LogY ^ 2))))) + ((q11EdgeS005G029082P03LogK : Rat) * L2.lo))) = q11EdgeS005G029082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (-408700138381 : Int) * 1099511627776 = (-408700138381 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G029082P03LogY * q11EdgeS005G029082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G029082P03LogY) * q11EdgeS005G029082P03LogP6) / ((1 : Rat) - (q11EdgeS005G029082P03LogY ^ 2))))) + ((q11EdgeS005G029082P03LogUp - q11EdgeS005G029082P03LogDown) / q11EdgeS005G029082P03LogDown)) + ((q11EdgeS005G029082P03LogK : Rat) * L2.hi))) = q11EdgeS005G029082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G029082P03LogValue : QI := ⟨((-204350069811 : Rat) / 549755813888), ((-408700138381 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G029082P03LogValue_exact : logI q11EdgeS005G029082P03LogArgument = q11EdgeS005G029082P03LogValue := by
  refine q11LogI082_exact q11EdgeS005G029082P03LogArgument q11EdgeS005G029082P03LogK q11EdgeS005G029082P03LogPositive q11EdgeS005G029082P03LogValue q11EdgeS005G029082P03LogK_exact q11EdgeS005G029082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G029082P03LogArgument = N3.frac (159596324151269988215490161599933281) (231448703124224067264194498626562500) := by simp only [q11EdgeS005G029082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (231448703124224067264194498626562500 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 231448703124224067264194498626562500 < (159596324151269988215490161599933281 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G029082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G029082P03LogPositive.lo = N3.frac (-204350069811) (549755813888) := by simp only [q11EdgeS005G029082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G029082P03LogPositive.hi = N3.frac (-408700138381) (1099511627776) := by simp only [q11EdgeS005G029082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G029082P03LogValue.lo = N3.frac (-204350069811) (549755813888) := by simp only [q11EdgeS005G029082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G029082P03LogValue.hi = N3.frac (-408700138381) (1099511627776) := by simp only [q11EdgeS005G029082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-204350069811 : Int) * 549755813888 = (-204350069811 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G029082P03LogPositive.lo = q11EdgeS005G029082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-408700138381 : Int) * 1099511627776 = (-408700138381 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G029082P03LogPositive.hi = q11EdgeS005G029082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G029082P03AtanMagnitude : Rat := ((97682705446997947 : Rat) / 90504220687500000)
def q11EdgeS005G029082P03AtanReduced : Rat := ((90504220687500000 : Rat) / 97682705446997947)
def q11EdgeS005G029082P03AtanRatio : Rat := ((68968766409006159 : Rat) / 662243483850491788)
def q11EdgeS005G029082P03AtanDown : Rat := ((57253836745 : Rat) / 549755813888)
def q11EdgeS005G029082P03AtanUp : Rat := ((114507673491 : Rat) / 1099511627776)
def q11EdgeS005G029082P03AtanIndex : Nat := 3
theorem q11EdgeS005G029082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G029082P03AtanArgument = q11EdgeS005G029082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS005G029082P03AtanArgument = N3.frac (-97682705446997947) (90504220687500000) := by simp only [q11EdgeS005G029082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (90504220687500000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-97682705446997947 : Int) * 1 < (0 : Int) * 90504220687500000 := by decide +kernel
  have hBridge6 : q11EdgeS005G029082P03AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G029082P03AtanArgument) = N3.frac (97682705446997947) (90504220687500000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-97682705446997947) (90504220687500000))
  have hBridge8 : q11EdgeS005G029082P03AtanMagnitude = N3.frac (97682705446997947) (90504220687500000) := by simp only [q11EdgeS005G029082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (90504220687500000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (90504220687500000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (97682705446997947 : Int) * 90504220687500000 = (97682705446997947 : Int) * 90504220687500000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G029082P03AtanArgument) = q11EdgeS005G029082P03AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G029082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS005G029082P03AtanMagnitude = q11EdgeS005G029082P03AtanReduced := by
  have hBridge1 : q11EdgeS005G029082P03AtanMagnitude = N3.frac (97682705446997947) (90504220687500000) := by simp only [q11EdgeS005G029082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (90504220687500000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 90504220687500000 < (97682705446997947 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G029082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (90504220687500000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (97682705446997947 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (97682705446997947 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 90504220687500000 * (97682705446997947 : Int) = (90504220687500000 : Int) * 1 * (97682705446997947 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G029082P03AtanMagnitude) = N3.frac (90504220687500000) (97682705446997947) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G029082P03AtanReduced = N3.frac (90504220687500000) (97682705446997947) := by simp only [q11EdgeS005G029082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (97682705446997947 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (97682705446997947 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (90504220687500000 : Int) * 97682705446997947 = (90504220687500000 : Int) * 97682705446997947 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G029082P03AtanMagnitude) = q11EdgeS005G029082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G029082P03AtanIndex_exact : atIdx q11EdgeS005G029082P03AtanReduced = q11EdgeS005G029082P03AtanIndex := by
  have hBridge1 : q11EdgeS005G029082P03AtanReduced = N3.frac (90504220687500000) (97682705446997947) := by simp only [q11EdgeS005G029082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (97682705446997947 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 97682705446997947 ≤ (90504220687500000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G029082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (97682705446997947 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 97682705446997947 ≤ (90504220687500000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G029082P03AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (97682705446997947 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 97682705446997947 ≤ (90504220687500000 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G029082P03AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G029082P03AtanIndex]
theorem q11EdgeS005G029082P03AtanRatio_exact : (q11EdgeS005G029082P03AtanReduced - (q11EdgeS005G029082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS005G029082P03AtanReduced * ((q11EdgeS005G029082P03AtanIndex : Rat) / 4)) = q11EdgeS005G029082P03AtanRatio := by
  have hBridge1 : q11EdgeS005G029082P03AtanReduced = N3.frac (90504220687500000) (97682705446997947) := by simp only [q11EdgeS005G029082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G029082P03AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G029082P03AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G029082P03AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G029082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (97682705446997947 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (390730821787991788 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((90504220687500000 : Int) * 4 - (3 : Int) * 97682705446997947) * (390730821787991788 : Int) = (68968766409006159 : Int) * 97682705446997947 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G029082P03AtanReduced - ((q11EdgeS005G029082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (68968766409006159) (390730821787991788) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (97682705446997947 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (97682705446997947 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (90504220687500000 : Int) * (3 : Int) * (97682705446997947 : Int) = (67878165515625000 : Int) * 97682705446997947 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G029082P03AtanReduced * ((q11EdgeS005G029082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (67878165515625000) (97682705446997947) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (97682705446997947 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (97682705446997947 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 97682705446997947 + (67878165515625000 : Int) * 1) * (97682705446997947 : Int) = (165560870962622947 : Int) * 1 * 97682705446997947 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G029082P03AtanReduced * ((q11EdgeS005G029082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (165560870962622947) (97682705446997947) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (390730821787991788 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (97682705446997947 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (662243483850491788 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (165560870962622947 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (68968766409006159 : Int) * 97682705446997947 * (662243483850491788 : Int) = (68968766409006159 : Int) * 390730821787991788 * (165560870962622947 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G029082P03AtanReduced - ((q11EdgeS005G029082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G029082P03AtanReduced * ((q11EdgeS005G029082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (68968766409006159) (662243483850491788) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G029082P03AtanRatio = N3.frac (68968766409006159) (662243483850491788) := by simp only [q11EdgeS005G029082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (662243483850491788 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (662243483850491788 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (68968766409006159 : Int) * 662243483850491788 = (68968766409006159 : Int) * 662243483850491788 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G029082P03AtanReduced - ((q11EdgeS005G029082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G029082P03AtanReduced * ((q11EdgeS005G029082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G029082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G029082P03AtanDown_exact : rdn q11EdgeS005G029082P03AtanRatio = q11EdgeS005G029082P03AtanDown := by
  have hBridge1 : q11EdgeS005G029082P03AtanRatio = N3.frac (68968766409006159) (662243483850491788) := by simp only [q11EdgeS005G029082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (662243483850491788 : Nat) := by decide +kernel
  have hInt3 : (114507673490 : Int) * 662243483850491788 ≤ (68968766409006159 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (68968766409006159 : Int) * 1099511627776 < ((114507673490 : Int)+1) * 662243483850491788 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G029082P03AtanRatio) = N3.frac (114507673490) 1099511627776 := root129_rdn_cert (114507673490 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G029082P03AtanDown = N3.frac (57253836745) (549755813888) := by simp only [q11EdgeS005G029082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (114507673490 : Int) * 549755813888 = (57253836745 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G029082P03AtanRatio) = q11EdgeS005G029082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G029082P03AtanUp_exact : rup q11EdgeS005G029082P03AtanRatio = q11EdgeS005G029082P03AtanUp := by
  have hBridge1 : q11EdgeS005G029082P03AtanRatio = N3.frac (68968766409006159) (662243483850491788) := by simp only [q11EdgeS005G029082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (662243483850491788 : Nat) := by decide +kernel
  have hInt3 : ((114507673491 : Int)-1) * 662243483850491788 < (68968766409006159 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (68968766409006159 : Int) * 1099511627776 ≤ (114507673491 : Int) * 662243483850491788 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G029082P03AtanRatio) = N3.frac (114507673491) 1099511627776 := root129_rup_cert (114507673491 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G029082P03AtanUp = N3.frac (114507673491) (1099511627776) := by simp only [q11EdgeS005G029082P03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (114507673491 : Int) * 1099511627776 = (114507673491 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G029082P03AtanRatio) = q11EdgeS005G029082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G029082P03AtanH0 : Rat := ((248754367876754534573603551591238153977419683335490369743587083196540629992451937159090489635172625130213453206313333351 : Rat) / (99 * 2 ^ 390))
def q11EdgeS005G029082P03AtanH1 : Rat := ((273564028420043706192844755079953175000580718081803118805204445421685315227627202783349103824713 : Rat) / (99 * 2 ^ 312))
def q11EdgeS005G029082P03AtanH2 : Rat := ((2712094937211985208081254118025219392601797500678917199792113318419949091 : Rat) / (495 * 2 ^ 234))
def q11EdgeS005G029082P03AtanH3 : Rat := ((8967433259621298457503677953563445126376980391839 : Rat) / (693 * 2 ^ 156))
def q11EdgeS005G029082P03AtanH4 : Rat := ((3295043987542022220686759 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G029082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G029082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G029082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G029082P03AtanP1 : Rat := ((3278001822023112195025 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G029082P03AtanP2 : Rat := ((10745295945186843318805272844658873634750625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G029082P03AtanP3 : Rat := ((35223099686500031904958711280847256459164403682681937062240640625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G029082P03AtanP4 : Rat := ((115461384949648816536852191510445388376537793207895298182966120515624499999605937890625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G029082P03AtanP5 : Rat := ((378482630238260764914758097168993088079576571328110421839900228915873931576872030691146591578426162119140625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G029082P03AtanP6 : Rat := ((1240666751525118645865332362224727951272726150436631099044337654018750625848535672291336618615972380884434957865678595410400390625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G029082P03AtanH6_exact : hsum (-q11EdgeS005G029082P03AtanDown ^ 2) 6 0 = q11EdgeS005G029082P03AtanH6 := by
  have hBridge1 : q11EdgeS005G029082P03AtanDown = N3.frac (57253836745) (549755813888) := by simp only [q11EdgeS005G029082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57253836745 : Int) * (57253836745 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3278001822023112195025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G029082P03AtanDown * q11EdgeS005G029082P03AtanDown) = N3.frac (3278001822023112195025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P03AtanDown ^ 2) = (q11EdgeS005G029082P03AtanDown * q11EdgeS005G029082P03AtanDown) := pow_two q11EdgeS005G029082P03AtanDown
  have hBridge8 : (q11EdgeS005G029082P03AtanDown ^ 2) = N3.frac (3278001822023112195025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082P03AtanDown ^ 2)) = N3.frac (-3278001822023112195025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3278001822023112195025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082P03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G029082P03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G029082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G029082P03AtanH5_exact : hsum (-q11EdgeS005G029082P03AtanDown ^ 2) 5 1 = q11EdgeS005G029082P03AtanH5 := by
  have hBridge1 : q11EdgeS005G029082P03AtanDown = N3.frac (57253836745) (549755813888) := by simp only [q11EdgeS005G029082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57253836745 : Int) * (57253836745 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3278001822023112195025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G029082P03AtanDown * q11EdgeS005G029082P03AtanDown) = N3.frac (3278001822023112195025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P03AtanDown ^ 2) = (q11EdgeS005G029082P03AtanDown * q11EdgeS005G029082P03AtanDown) := pow_two q11EdgeS005G029082P03AtanDown
  have hBridge8 : (q11EdgeS005G029082P03AtanDown ^ 2) = N3.frac (3278001822023112195025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082P03AtanDown ^ 2)) = N3.frac (-3278001822023112195025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3278001822023112195025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082P03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G029082P03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G029082P03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G029082P03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-3278001822023112195025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G029082P03AtanDown ^ 2)) * q11EdgeS005G029082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G029082P03AtanDown ^ 2)) * q11EdgeS005G029082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G029082P03AtanDown ^ 2)) * q11EdgeS005G029082P03AtanH6)) = q11EdgeS005G029082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G029082P03AtanDown ^ 2) 5 0 q11EdgeS005G029082P03AtanH6 q11EdgeS005G029082P03AtanH5 q11EdgeS005G029082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9576e64ca12074c7 : q11EdgeS005G029082P03AtanH4 = N3.frac (3295043987542022220686759) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G029082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P03AtanH4_exact : hsum (-q11EdgeS005G029082P03AtanDown ^ 2) 4 2 = q11EdgeS005G029082P03AtanH4 := by
  have hBridge1 : q11EdgeS005G029082P03AtanDown = N3.frac (57253836745) (549755813888) := by simp only [q11EdgeS005G029082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57253836745 : Int) * (57253836745 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3278001822023112195025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G029082P03AtanDown * q11EdgeS005G029082P03AtanDown) = N3.frac (3278001822023112195025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P03AtanDown ^ 2) = (q11EdgeS005G029082P03AtanDown * q11EdgeS005G029082P03AtanDown) := pow_two q11EdgeS005G029082P03AtanDown
  have hBridge8 : (q11EdgeS005G029082P03AtanDown ^ 2) = N3.frac (3278001822023112195025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082P03AtanDown ^ 2)) = N3.frac (-3278001822023112195025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3278001822023112195025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082P03AtanH4 = N3.frac (3295043987542022220686759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9576e64ca12074c7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G029082P03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G029082P03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3278001822023112195025 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-3278001822023112195025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G029082P03AtanDown ^ 2)) * q11EdgeS005G029082P03AtanH5) = N3.frac (-3278001822023112195025) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-3278001822023112195025 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3295043987542022220686759 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G029082P03AtanDown ^ 2)) * q11EdgeS005G029082P03AtanH5)) = N3.frac (3295043987542022220686759) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3295043987542022220686759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3295043987542022220686759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G029082P03AtanDown ^ 2)) * q11EdgeS005G029082P03AtanH5)) = q11EdgeS005G029082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G029082P03AtanDown ^ 2) 4 1 q11EdgeS005G029082P03AtanH5 q11EdgeS005G029082P03AtanH4 q11EdgeS005G029082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4e59ed472154dbaa : q11EdgeS005G029082P03AtanH3 = N3.frac (8967433259621298457503677953563445126376980391839) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G029082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P03AtanH3_exact : hsum (-q11EdgeS005G029082P03AtanDown ^ 2) 3 3 = q11EdgeS005G029082P03AtanH3 := by
  have hBridge1 : q11EdgeS005G029082P03AtanDown = N3.frac (57253836745) (549755813888) := by simp only [q11EdgeS005G029082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57253836745 : Int) * (57253836745 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3278001822023112195025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G029082P03AtanDown * q11EdgeS005G029082P03AtanDown) = N3.frac (3278001822023112195025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P03AtanDown ^ 2) = (q11EdgeS005G029082P03AtanDown * q11EdgeS005G029082P03AtanDown) := pow_two q11EdgeS005G029082P03AtanDown
  have hBridge8 : (q11EdgeS005G029082P03AtanDown ^ 2) = N3.frac (3278001822023112195025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082P03AtanDown ^ 2)) = N3.frac (-3278001822023112195025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3278001822023112195025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082P03AtanH3 = N3.frac (8967433259621298457503677953563445126376980391839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_4e59ed472154dbaa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G029082P03AtanH4 = N3.frac (3295043987542022220686759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9576e64ca12074c7
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3278001822023112195025 : Int) * (3295043987542022220686759 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-10801160194809049840231706981222293963443173975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G029082P03AtanDown ^ 2)) * q11EdgeS005G029082P03AtanH4) = N3.frac (-10801160194809049840231706981222293963443173975) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-10801160194809049840231706981222293963443173975 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8967433259621298457503677953563445126376980391839 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G029082P03AtanDown ^ 2)) * q11EdgeS005G029082P03AtanH4)) = N3.frac (8967433259621298457503677953563445126376980391839) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8967433259621298457503677953563445126376980391839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8967433259621298457503677953563445126376980391839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G029082P03AtanDown ^ 2)) * q11EdgeS005G029082P03AtanH4)) = q11EdgeS005G029082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G029082P03AtanDown ^ 2) 3 2 q11EdgeS005G029082P03AtanH4 q11EdgeS005G029082P03AtanH3 q11EdgeS005G029082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_04534e06f1a039b2 : q11EdgeS005G029082P03AtanH2 = N3.frac (2712094937211985208081254118025219392601797500678917199792113318419949091) (((495 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G029082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P03AtanH2_exact : hsum (-q11EdgeS005G029082P03AtanDown ^ 2) 2 4 = q11EdgeS005G029082P03AtanH2 := by
  have hBridge1 : q11EdgeS005G029082P03AtanDown = N3.frac (57253836745) (549755813888) := by simp only [q11EdgeS005G029082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57253836745 : Int) * (57253836745 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3278001822023112195025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G029082P03AtanDown * q11EdgeS005G029082P03AtanDown) = N3.frac (3278001822023112195025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P03AtanDown ^ 2) = (q11EdgeS005G029082P03AtanDown * q11EdgeS005G029082P03AtanDown) := pow_two q11EdgeS005G029082P03AtanDown
  have hBridge8 : (q11EdgeS005G029082P03AtanDown ^ 2) = N3.frac (3278001822023112195025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082P03AtanDown ^ 2)) = N3.frac (-3278001822023112195025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3278001822023112195025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082P03AtanH2 = N3.frac (2712094937211985208081254118025219392601797500678917199792113318419949091) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_04534e06f1a039b2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G029082P03AtanH3 = N3.frac (8967433259621298457503677953563445126376980391839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_4e59ed472154dbaa
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3278001822023112195025 : Int) * (8967433259621298457503677953563445126376980391839 : Int) * (((99 * 2 ^ 234 : Nat) : Int) : Int) = (-4199323223415610348581840687296537313768330460111175210449254840914425 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G029082P03AtanDown ^ 2)) * q11EdgeS005G029082P03AtanH3) = N3.frac (-4199323223415610348581840687296537313768330460111175210449254840914425) (((99 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 234 : Nat) : Int) + (-4199323223415610348581840687296537313768330460111175210449254840914425 : Int) * 5) * (((495 * 2 ^ 234 : Nat) : Int) : Int) = (2712094937211985208081254118025219392601797500678917199792113318419949091 : Int) * 5 * ((99 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G029082P03AtanDown ^ 2)) * q11EdgeS005G029082P03AtanH3)) = N3.frac (2712094937211985208081254118025219392601797500678917199792113318419949091) (((495 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (2712094937211985208081254118025219392601797500678917199792113318419949091 : Int) * ((495 * 2 ^ 234 : Nat) : Int) = (2712094937211985208081254118025219392601797500678917199792113318419949091 : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G029082P03AtanDown ^ 2)) * q11EdgeS005G029082P03AtanH3)) = q11EdgeS005G029082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G029082P03AtanDown ^ 2) 2 3 q11EdgeS005G029082P03AtanH3 q11EdgeS005G029082P03AtanH2 q11EdgeS005G029082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_86a77f91cc796639 : q11EdgeS005G029082P03AtanH1 = N3.frac (273564028420043706192844755079953175000580718081803118805204445421685315227627202783349103824713) (((99 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G029082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P03AtanH1_exact : hsum (-q11EdgeS005G029082P03AtanDown ^ 2) 1 5 = q11EdgeS005G029082P03AtanH1 := by
  have hBridge1 : q11EdgeS005G029082P03AtanDown = N3.frac (57253836745) (549755813888) := by simp only [q11EdgeS005G029082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57253836745 : Int) * (57253836745 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3278001822023112195025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G029082P03AtanDown * q11EdgeS005G029082P03AtanDown) = N3.frac (3278001822023112195025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P03AtanDown ^ 2) = (q11EdgeS005G029082P03AtanDown * q11EdgeS005G029082P03AtanDown) := pow_two q11EdgeS005G029082P03AtanDown
  have hBridge8 : (q11EdgeS005G029082P03AtanDown ^ 2) = N3.frac (3278001822023112195025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082P03AtanDown ^ 2)) = N3.frac (-3278001822023112195025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3278001822023112195025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082P03AtanH1 = N3.frac (273564028420043706192844755079953175000580718081803118805204445421685315227627202783349103824713) (((99 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_86a77f91cc796639
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G029082P03AtanH2 = N3.frac (2712094937211985208081254118025219392601797500678917199792113318419949091) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_04534e06f1a039b2
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((99 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3278001822023112195025 : Int) * (2712094937211985208081254118025219392601797500678917199792113318419949091 : Int) * (((99 * 2 ^ 312 : Nat) : Int) : Int) = (-1778050429136109115888511730965652272424161753234152320781386836647696298783493118048352694455 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G029082P03AtanDown ^ 2)) * q11EdgeS005G029082P03AtanH2) = N3.frac (-1778050429136109115888511730965652272424161753234152320781386836647696298783493118048352694455) (((99 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 312 : Nat) : Int) + (-1778050429136109115888511730965652272424161753234152320781386836647696298783493118048352694455 : Int) * 3) * (((99 * 2 ^ 312 : Nat) : Int) : Int) = (273564028420043706192844755079953175000580718081803118805204445421685315227627202783349103824713 : Int) * 3 * ((99 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G029082P03AtanDown ^ 2)) * q11EdgeS005G029082P03AtanH2)) = N3.frac (273564028420043706192844755079953175000580718081803118805204445421685315227627202783349103824713) (((99 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (273564028420043706192844755079953175000580718081803118805204445421685315227627202783349103824713 : Int) * ((99 * 2 ^ 312 : Nat) : Int) = (273564028420043706192844755079953175000580718081803118805204445421685315227627202783349103824713 : Int) * ((99 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G029082P03AtanDown ^ 2)) * q11EdgeS005G029082P03AtanH2)) = q11EdgeS005G029082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G029082P03AtanDown ^ 2) 1 4 q11EdgeS005G029082P03AtanH2 q11EdgeS005G029082P03AtanH1 q11EdgeS005G029082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_33b50a33f3f53ba2 : q11EdgeS005G029082P03AtanH0 = N3.frac (248754367876754534573603551591238153977419683335490369743587083196540629992451937159090489635172625130213453206313333351) (((99 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G029082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P03AtanH0_exact : hsum (-q11EdgeS005G029082P03AtanDown ^ 2) 0 6 = q11EdgeS005G029082P03AtanH0 := by
  have hBridge1 : q11EdgeS005G029082P03AtanDown = N3.frac (57253836745) (549755813888) := by simp only [q11EdgeS005G029082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57253836745 : Int) * (57253836745 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3278001822023112195025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G029082P03AtanDown * q11EdgeS005G029082P03AtanDown) = N3.frac (3278001822023112195025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P03AtanDown ^ 2) = (q11EdgeS005G029082P03AtanDown * q11EdgeS005G029082P03AtanDown) := pow_two q11EdgeS005G029082P03AtanDown
  have hBridge8 : (q11EdgeS005G029082P03AtanDown ^ 2) = N3.frac (3278001822023112195025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082P03AtanDown ^ 2)) = N3.frac (-3278001822023112195025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3278001822023112195025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082P03AtanH0 = N3.frac (248754367876754534573603551591238153977419683335490369743587083196540629992451937159090489635172625130213453206313333351) (((99 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_33b50a33f3f53ba2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G029082P03AtanH1 = N3.frac (273564028420043706192844755079953175000580718081803118805204445421685315227627202783349103824713) (((99 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_86a77f91cc796639
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3278001822023112195025 : Int) * (273564028420043706192844755079953175000580718081803118805204445421685315227627202783349103824713 : Int) * (((99 * 2 ^ 390 : Nat) : Int) : Int) = (-896743383600885715396446483271783091565544682178700344533303812760263151754389274830301355778200369937341740270652825 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G029082P03AtanDown ^ 2)) * q11EdgeS005G029082P03AtanH1) = N3.frac (-896743383600885715396446483271783091565544682178700344533303812760263151754389274830301355778200369937341740270652825) (((99 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 390 : Nat) : Int) + (-896743383600885715396446483271783091565544682178700344533303812760263151754389274830301355778200369937341740270652825 : Int) * 1) * (((99 * 2 ^ 390 : Nat) : Int) : Int) = (248754367876754534573603551591238153977419683335490369743587083196540629992451937159090489635172625130213453206313333351 : Int) * 1 * ((99 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G029082P03AtanDown ^ 2)) * q11EdgeS005G029082P03AtanH1)) = N3.frac (248754367876754534573603551591238153977419683335490369743587083196540629992451937159090489635172625130213453206313333351) (((99 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (248754367876754534573603551591238153977419683335490369743587083196540629992451937159090489635172625130213453206313333351 : Int) * ((99 * 2 ^ 390 : Nat) : Int) = (248754367876754534573603551591238153977419683335490369743587083196540629992451937159090489635172625130213453206313333351 : Int) * ((99 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G029082P03AtanDown ^ 2)) * q11EdgeS005G029082P03AtanH1)) = q11EdgeS005G029082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G029082P03AtanDown ^ 2) 0 5 q11EdgeS005G029082P03AtanH1 q11EdgeS005G029082P03AtanH0 q11EdgeS005G029082P03AtanH1_exact hBridge33
theorem q11EdgeS005G029082P03AtanP0_exact : (q11EdgeS005G029082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G029082P03AtanP0 := by
  have hBridge1 : q11EdgeS005G029082P03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G029082P03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G029082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1c5eb1989cf65124 : q11EdgeS005G029082P03AtanP1 = N3.frac (3278001822023112195025) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G029082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P03AtanP1_exact : (q11EdgeS005G029082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G029082P03AtanP1 := by
  have hBridge1 : q11EdgeS005G029082P03AtanP1 = N3.frac (3278001822023112195025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_1c5eb1989cf65124
  have hBridge2 : q11EdgeS005G029082P03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G029082P03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082P03AtanDown = N3.frac (57253836745) (549755813888) := by simp only [q11EdgeS005G029082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57253836745 : Int) * (57253836745 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3278001822023112195025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G029082P03AtanDown * q11EdgeS005G029082P03AtanDown) = N3.frac (3278001822023112195025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P03AtanDown ^ 2) = (q11EdgeS005G029082P03AtanDown * q11EdgeS005G029082P03AtanDown) := pow_two q11EdgeS005G029082P03AtanDown
  have hBridge10 : (q11EdgeS005G029082P03AtanDown ^ 2) = N3.frac (3278001822023112195025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3278001822023112195025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3278001822023112195025 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G029082P03AtanP0 * (q11EdgeS005G029082P03AtanDown ^ 2)) = N3.frac (3278001822023112195025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3278001822023112195025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (3278001822023112195025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G029082P03AtanP0 * (q11EdgeS005G029082P03AtanDown ^ 2)) = q11EdgeS005G029082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P03AtanDown ^ 2) 0 q11EdgeS005G029082P03AtanP0 q11EdgeS005G029082P03AtanP1 q11EdgeS005G029082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e482eff6f37d79b4 : q11EdgeS005G029082P03AtanP2 = N3.frac (10745295945186843318805272844658873634750625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G029082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P03AtanP2_exact : (q11EdgeS005G029082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G029082P03AtanP2 := by
  have hBridge1 : q11EdgeS005G029082P03AtanP2 = N3.frac (10745295945186843318805272844658873634750625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e482eff6f37d79b4
  have hBridge2 : q11EdgeS005G029082P03AtanP1 = N3.frac (3278001822023112195025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_1c5eb1989cf65124
  have hBridge3 : q11EdgeS005G029082P03AtanDown = N3.frac (57253836745) (549755813888) := by simp only [q11EdgeS005G029082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57253836745 : Int) * (57253836745 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3278001822023112195025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G029082P03AtanDown * q11EdgeS005G029082P03AtanDown) = N3.frac (3278001822023112195025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P03AtanDown ^ 2) = (q11EdgeS005G029082P03AtanDown * q11EdgeS005G029082P03AtanDown) := pow_two q11EdgeS005G029082P03AtanDown
  have hBridge10 : (q11EdgeS005G029082P03AtanDown ^ 2) = N3.frac (3278001822023112195025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3278001822023112195025 : Int) * (3278001822023112195025 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (10745295945186843318805272844658873634750625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G029082P03AtanP1 * (q11EdgeS005G029082P03AtanDown ^ 2)) = N3.frac (10745295945186843318805272844658873634750625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10745295945186843318805272844658873634750625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (10745295945186843318805272844658873634750625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G029082P03AtanP1 * (q11EdgeS005G029082P03AtanDown ^ 2)) = q11EdgeS005G029082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P03AtanDown ^ 2) 1 q11EdgeS005G029082P03AtanP1 q11EdgeS005G029082P03AtanP2 q11EdgeS005G029082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_011091d9ce357f88 : q11EdgeS005G029082P03AtanP3 = N3.frac (35223099686500031904958711280847256459164403682681937062240640625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G029082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P03AtanP3_exact : (q11EdgeS005G029082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G029082P03AtanP3 := by
  have hBridge1 : q11EdgeS005G029082P03AtanP3 = N3.frac (35223099686500031904958711280847256459164403682681937062240640625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_011091d9ce357f88
  have hBridge2 : q11EdgeS005G029082P03AtanP2 = N3.frac (10745295945186843318805272844658873634750625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e482eff6f37d79b4
  have hBridge3 : q11EdgeS005G029082P03AtanDown = N3.frac (57253836745) (549755813888) := by simp only [q11EdgeS005G029082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57253836745 : Int) * (57253836745 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3278001822023112195025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G029082P03AtanDown * q11EdgeS005G029082P03AtanDown) = N3.frac (3278001822023112195025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P03AtanDown ^ 2) = (q11EdgeS005G029082P03AtanDown * q11EdgeS005G029082P03AtanDown) := pow_two q11EdgeS005G029082P03AtanDown
  have hBridge10 : (q11EdgeS005G029082P03AtanDown ^ 2) = N3.frac (3278001822023112195025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10745295945186843318805272844658873634750625 : Int) * (3278001822023112195025 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (35223099686500031904958711280847256459164403682681937062240640625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G029082P03AtanP2 * (q11EdgeS005G029082P03AtanDown ^ 2)) = N3.frac (35223099686500031904958711280847256459164403682681937062240640625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (35223099686500031904958711280847256459164403682681937062240640625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (35223099686500031904958711280847256459164403682681937062240640625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G029082P03AtanP2 * (q11EdgeS005G029082P03AtanDown ^ 2)) = q11EdgeS005G029082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P03AtanDown ^ 2) 2 q11EdgeS005G029082P03AtanP2 q11EdgeS005G029082P03AtanP3 q11EdgeS005G029082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_169ddb4254b9e784 : q11EdgeS005G029082P03AtanP4 = N3.frac (115461384949648816536852191510445388376537793207895298182966120515624499999605937890625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G029082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P03AtanP4_exact : (q11EdgeS005G029082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G029082P03AtanP4 := by
  have hBridge1 : q11EdgeS005G029082P03AtanP4 = N3.frac (115461384949648816536852191510445388376537793207895298182966120515624499999605937890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_169ddb4254b9e784
  have hBridge2 : q11EdgeS005G029082P03AtanP3 = N3.frac (35223099686500031904958711280847256459164403682681937062240640625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_011091d9ce357f88
  have hBridge3 : q11EdgeS005G029082P03AtanDown = N3.frac (57253836745) (549755813888) := by simp only [q11EdgeS005G029082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57253836745 : Int) * (57253836745 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3278001822023112195025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G029082P03AtanDown * q11EdgeS005G029082P03AtanDown) = N3.frac (3278001822023112195025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P03AtanDown ^ 2) = (q11EdgeS005G029082P03AtanDown * q11EdgeS005G029082P03AtanDown) := pow_two q11EdgeS005G029082P03AtanDown
  have hBridge10 : (q11EdgeS005G029082P03AtanDown ^ 2) = N3.frac (3278001822023112195025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (35223099686500031904958711280847256459164403682681937062240640625 : Int) * (3278001822023112195025 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (115461384949648816536852191510445388376537793207895298182966120515624499999605937890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G029082P03AtanP3 * (q11EdgeS005G029082P03AtanDown ^ 2)) = N3.frac (115461384949648816536852191510445388376537793207895298182966120515624499999605937890625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (115461384949648816536852191510445388376537793207895298182966120515624499999605937890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (115461384949648816536852191510445388376537793207895298182966120515624499999605937890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G029082P03AtanP3 * (q11EdgeS005G029082P03AtanDown ^ 2)) = q11EdgeS005G029082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P03AtanDown ^ 2) 3 q11EdgeS005G029082P03AtanP3 q11EdgeS005G029082P03AtanP4 q11EdgeS005G029082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b8043e5e19bacce2 : q11EdgeS005G029082P03AtanP5 = N3.frac (378482630238260764914758097168993088079576571328110421839900228915873931576872030691146591578426162119140625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G029082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P03AtanP5_exact : (q11EdgeS005G029082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G029082P03AtanP5 := by
  have hBridge1 : q11EdgeS005G029082P03AtanP5 = N3.frac (378482630238260764914758097168993088079576571328110421839900228915873931576872030691146591578426162119140625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b8043e5e19bacce2
  have hBridge2 : q11EdgeS005G029082P03AtanP4 = N3.frac (115461384949648816536852191510445388376537793207895298182966120515624499999605937890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_169ddb4254b9e784
  have hBridge3 : q11EdgeS005G029082P03AtanDown = N3.frac (57253836745) (549755813888) := by simp only [q11EdgeS005G029082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57253836745 : Int) * (57253836745 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3278001822023112195025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G029082P03AtanDown * q11EdgeS005G029082P03AtanDown) = N3.frac (3278001822023112195025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P03AtanDown ^ 2) = (q11EdgeS005G029082P03AtanDown * q11EdgeS005G029082P03AtanDown) := pow_two q11EdgeS005G029082P03AtanDown
  have hBridge10 : (q11EdgeS005G029082P03AtanDown ^ 2) = N3.frac (3278001822023112195025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (115461384949648816536852191510445388376537793207895298182966120515624499999605937890625 : Int) * (3278001822023112195025 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (378482630238260764914758097168993088079576571328110421839900228915873931576872030691146591578426162119140625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G029082P03AtanP4 * (q11EdgeS005G029082P03AtanDown ^ 2)) = N3.frac (378482630238260764914758097168993088079576571328110421839900228915873931576872030691146591578426162119140625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (378482630238260764914758097168993088079576571328110421839900228915873931576872030691146591578426162119140625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (378482630238260764914758097168993088079576571328110421839900228915873931576872030691146591578426162119140625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G029082P03AtanP4 * (q11EdgeS005G029082P03AtanDown ^ 2)) = q11EdgeS005G029082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P03AtanDown ^ 2) 4 q11EdgeS005G029082P03AtanP4 q11EdgeS005G029082P03AtanP5 q11EdgeS005G029082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_df0ecbda353d4367 : q11EdgeS005G029082P03AtanP6 = N3.frac (1240666751525118645865332362224727951272726150436631099044337654018750625848535672291336618615972380884434957865678595410400390625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G029082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P03AtanP6_exact : (q11EdgeS005G029082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G029082P03AtanP6 := by
  have hBridge1 : q11EdgeS005G029082P03AtanP6 = N3.frac (1240666751525118645865332362224727951272726150436631099044337654018750625848535672291336618615972380884434957865678595410400390625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_df0ecbda353d4367
  have hBridge2 : q11EdgeS005G029082P03AtanP5 = N3.frac (378482630238260764914758097168993088079576571328110421839900228915873931576872030691146591578426162119140625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b8043e5e19bacce2
  have hBridge3 : q11EdgeS005G029082P03AtanDown = N3.frac (57253836745) (549755813888) := by simp only [q11EdgeS005G029082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57253836745 : Int) * (57253836745 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3278001822023112195025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G029082P03AtanDown * q11EdgeS005G029082P03AtanDown) = N3.frac (3278001822023112195025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P03AtanDown ^ 2) = (q11EdgeS005G029082P03AtanDown * q11EdgeS005G029082P03AtanDown) := pow_two q11EdgeS005G029082P03AtanDown
  have hBridge10 : (q11EdgeS005G029082P03AtanDown ^ 2) = N3.frac (3278001822023112195025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (378482630238260764914758097168993088079576571328110421839900228915873931576872030691146591578426162119140625 : Int) * (3278001822023112195025 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1240666751525118645865332362224727951272726150436631099044337654018750625848535672291336618615972380884434957865678595410400390625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G029082P03AtanP5 * (q11EdgeS005G029082P03AtanDown ^ 2)) = N3.frac (1240666751525118645865332362224727951272726150436631099044337654018750625848535672291336618615972380884434957865678595410400390625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1240666751525118645865332362224727951272726150436631099044337654018750625848535672291336618615972380884434957865678595410400390625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1240666751525118645865332362224727951272726150436631099044337654018750625848535672291336618615972380884434957865678595410400390625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G029082P03AtanP5 * (q11EdgeS005G029082P03AtanDown ^ 2)) = q11EdgeS005G029082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P03AtanDown ^ 2) 5 q11EdgeS005G029082P03AtanP5 q11EdgeS005G029082P03AtanP6 q11EdgeS005G029082P03AtanP5_exact hBridge19
def q11EdgeS005G029082P03AtanSeries : QI := ⟨((55957502743206956023846156312362914716961281878537075555502294138602172753732773210998917616157036955239452439293560655527184718896706762515628979705817765 : Rat) / (1287 * 2 ^ 507)), ((55957502743711461265046674751832307134528346012926037410387341964309908000053923154884348104912586725572635067180936767703663924453568485747554155876373851 : Rat) / (1287 * 2 ^ 507))⟩
def q11EdgeS005G029082P03AtanShifted : QI := ⟨((192147462479881043813894198574713491999535315160673234240199950360185706725342053324880807378237259407679525886218232957739930523560008495054743068330449848229424279811561 : Rat) / (613689422607421875 * 2 ^ 507)), ((192147462480121610659663968107227955064046403032360910302223403390678816222165111181774401731836841239519293823791082355117367959832295605903026640596503554451020581997079 : Rat) / (613689422607421875 * 2 ^ 507))⟩
def q11EdgeS005G029082P03AtanPositive : QI := ⟨((211754828578411050647063302886518530303724118973985465218978157830593106807004490740111165157460859504877274709932639296846729686996179830186255097311820666801157845251561 : Rat) / (613689422607421875 * 2 ^ 507)), ((211754828578651617494118733341995131608807403848791158892361113520161358022597383799256872607975973609707389512991157227626630246581507044607799963881632460443296693520919 : Rat) / (613689422607421875 * 2 ^ 507))⟩
def q11EdgeS005G029082P03AtanValue : QI := ⟨((-226368877771 : Rat) / 274877906944), ((-452737755541 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_5ac1e2f7cbd103c7 : q11EdgeS005G029082P03AtanSeries.lo = N3.frac (55957502743206956023846156312362914716961281878537075555502294138602172753732773210998917616157036955239452439293560655527184718896706762515628979705817765) (((1287 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G029082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4d3638621c0c640b : q11EdgeS005G029082P03AtanSeries.hi = N3.frac (55957502743711461265046674751832307134528346012926037410387341964309908000053923154884348104912586725572635067180936767703663924453568485747554155876373851) (((1287 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G029082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P03AtanSeries_exact : atser q11EdgeS005G029082P03AtanRatio = q11EdgeS005G029082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G029082P03AtanRatio q11EdgeS005G029082P03AtanDown q11EdgeS005G029082P03AtanUp q11EdgeS005G029082P03AtanH0 q11EdgeS005G029082P03AtanP6 q11EdgeS005G029082P03AtanSeries
    q11EdgeS005G029082P03AtanDown_exact q11EdgeS005G029082P03AtanUp_exact q11EdgeS005G029082P03AtanH0_exact q11EdgeS005G029082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G029082P03AtanDown = N3.frac (57253836745) (549755813888) := by simp only [q11EdgeS005G029082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G029082P03AtanUp = N3.frac (114507673491) (1099511627776) := by simp only [q11EdgeS005G029082P03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G029082P03AtanH0 = N3.frac (248754367876754534573603551591238153977419683335490369743587083196540629992451937159090489635172625130213453206313333351) (((99 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_33b50a33f3f53ba2
  have hBridge7 : q11EdgeS005G029082P03AtanP6 = N3.frac (1240666751525118645865332362224727951272726150436631099044337654018750625848535672291336618615972380884434957865678595410400390625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_df0ecbda353d4367
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 549755813888 ≤ (57253836745 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G029082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((99 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt14 : (((99 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt15 : (57253836745 : Int) * (248754367876754534573603551591238153977419683335490369743587083196540629992451937159090489635172625130213453206313333351 : Int) * (((99 * 2 ^ 429 : Nat) : Int) : Int) = (14242141968021376402915555929156934240238358966039762693819022372025469978347293792365565986254288089098325416876960390994917782495 : Int) * 549755813888 * ((99 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G029082P03AtanDown * q11EdgeS005G029082P03AtanH0) = N3.frac (14242141968021376402915555929156934240238358966039762693819022372025469978347293792365565986254288089098325416876960390994917782495) (((99 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (57253836745 : Int) * (1240666751525118645865332362224727951272726150436631099044337654018750625848535672291336618615972380884434957865678595410400390625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (71032931646768622717129208321979779124206977988191187412474433559845841501198638478677006840079210544586397789212515940267970239927978515625 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G029082P03AtanDown * q11EdgeS005G029082P03AtanP6) = N3.frac (71032931646768622717129208321979779124206977988191187412474433559845841501198638478677006840079210544586397789212515940267970239927978515625) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (71032931646768622717129208321979779124206977988191187412474433559845841501198638478677006840079210544586397789212515940267970239927978515625 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (71032931646768622717129208321979779124206977988191187412474433559845841501198638478677006840079210544586397789212515940267970239927978515625 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G029082P03AtanDown * q11EdgeS005G029082P03AtanP6) / (13 : Rat)) = N3.frac (71032931646768622717129208321979779124206977988191187412474433559845841501198638478677006840079210544586397789212515940267970239927978515625) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((99 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt32 : ((14242141968021376402915555929156934240238358966039762693819022372025469978347293792365565986254288089098325416876960390994917782495 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (71032931646768622717129208321979779124206977988191187412474433559845841501198638478677006840079210544586397789212515940267970239927978515625 : Int) * ((99 * 2 ^ 429 : Nat) : Int)) * (((1287 * 2 ^ 507 : Nat) : Int) : Int) = (55957502743206956023846156312362914716961281878537075555502294138602172753732773210998917616157036955239452439293560655527184718896706762515628979705817765 : Int) * ((99 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G029082P03AtanDown * q11EdgeS005G029082P03AtanH0) - ((q11EdgeS005G029082P03AtanDown * q11EdgeS005G029082P03AtanP6) / (13 : Rat))) = N3.frac (55957502743206956023846156312362914716961281878537075555502294138602172753732773210998917616157036955239452439293560655527184718896706762515628979705817765) (((1287 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((99 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt37 : ((14242141968021376402915555929156934240238358966039762693819022372025469978347293792365565986254288089098325416876960390994917782495 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (71032931646768622717129208321979779124206977988191187412474433559845841501198638478677006840079210544586397789212515940267970239927978515625 : Int) * ((99 * 2 ^ 429 : Nat) : Int)) * (((1287 * 2 ^ 507 : Nat) : Int) : Int) = (55957502743221020544312216499660906300209033874803668537143955993709842691577622687616154946575815002593788122981388762289448797052879820623134719451911515 : Int) * ((99 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G029082P03AtanDown * q11EdgeS005G029082P03AtanH0) + ((q11EdgeS005G029082P03AtanDown * q11EdgeS005G029082P03AtanP6) / (13 : Rat))) = N3.frac (55957502743221020544312216499660906300209033874803668537143955993709842691577622687616154946575815002593788122981388762289448797052879820623134719451911515) (((1287 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((114507673491 : Int) * 549755813888 - (57253836745 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge43 : (q11EdgeS005G029082P03AtanUp - q11EdgeS005G029082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt47 : ((55957502743221020544312216499660906300209033874803668537143955993709842691577622687616154946575815002593788122981388762289448797052879820623134719451911515 : Int) * 1099511627776 + (1 : Int) * ((1287 * 2 ^ 507 : Nat) : Int)) * (((1287 * 2 ^ 507 : Nat) : Int) : Int) = (55957502743711461265046674751832307134528346012926037410387341964309908000053923154884348104912586725572635067180936767703663924453568485747554155876373851 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G029082P03AtanDown * q11EdgeS005G029082P03AtanH0) + ((q11EdgeS005G029082P03AtanDown * q11EdgeS005G029082P03AtanP6) / (13 : Rat))) + (q11EdgeS005G029082P03AtanUp - q11EdgeS005G029082P03AtanDown)) = N3.frac (55957502743711461265046674751832307134528346012926037410387341964309908000053923154884348104912586725572635067180936767703663924453568485747554155876373851) (((1287 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G029082P03AtanSeries.lo = N3.frac (55957502743206956023846156312362914716961281878537075555502294138602172753732773210998917616157036955239452439293560655527184718896706762515628979705817765) (((1287 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5ac1e2f7cbd103c7
  have hBridge52 : q11EdgeS005G029082P03AtanSeries.hi = N3.frac (55957502743711461265046674751832307134528346012926037410387341964309908000053923154884348104912586725572635067180936767703663924453568485747554155876373851) (((1287 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4d3638621c0c640b
  have hInt53 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt54 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt55 : (55957502743206956023846156312362914716961281878537075555502294138602172753732773210998917616157036955239452439293560655527184718896706762515628979705817765 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) = (55957502743206956023846156312362914716961281878537075555502294138602172753732773210998917616157036955239452439293560655527184718896706762515628979705817765 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G029082P03AtanDown * q11EdgeS005G029082P03AtanH0) - ((q11EdgeS005G029082P03AtanDown * q11EdgeS005G029082P03AtanP6) / (13 : Rat))) = q11EdgeS005G029082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt58 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt59 : (55957502743711461265046674751832307134528346012926037410387341964309908000053923154884348104912586725572635067180936767703663924453568485747554155876373851 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) = (55957502743711461265046674751832307134528346012926037410387341964309908000053923154884348104912586725572635067180936767703663924453568485747554155876373851 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G029082P03AtanDown * q11EdgeS005G029082P03AtanH0) + ((q11EdgeS005G029082P03AtanDown * q11EdgeS005G029082P03AtanP6) / (13 : Rat))) + (q11EdgeS005G029082P03AtanUp - q11EdgeS005G029082P03AtanDown)) = q11EdgeS005G029082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_67768e24dd812b4c : q11EdgeS005G029082P03AtanShifted.lo = N3.frac (192147462479881043813894198574713491999535315160673234240199950360185706725342053324880807378237259407679525886218232957739930523560008495054743068330449848229424279811561) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G029082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bb0707a47cfac963 : q11EdgeS005G029082P03AtanShifted.hi = N3.frac (192147462480121610659663968107227955064046403032360910302223403390678816222165111181774401731836841239519293823791082355117367959832295605903026640596503554451020581997079) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G029082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P03AtanShifted_exact : atanS q11EdgeS005G029082P03AtanReduced = q11EdgeS005G029082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G029082P03AtanReduced q11EdgeS005G029082P03AtanRatio q11EdgeS005G029082P03AtanIndex q11EdgeS005G029082P03AtanSeries q11EdgeS005G029082P03AtanShifted
    q11EdgeS005G029082P03AtanIndex_exact q11EdgeS005G029082P03AtanRatio_exact q11EdgeS005G029082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G029082P03AtanSeries.lo = N3.frac (55957502743206956023846156312362914716961281878537075555502294138602172753732773210998917616157036955239452439293560655527184718896706762515628979705817765) (((1287 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5ac1e2f7cbd103c7
  have hBridge9 : q11EdgeS005G029082P03AtanSeries.hi = N3.frac (55957502743711461265046674751832307134528346012926037410387341964309908000053923154884348104912586725572635067180936767703663924453568485747554155876373851) (((1287 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4d3638621c0c640b
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt12 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((643501108793284386802 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) + (55957502743206956023846156312362914716961281878537075555502294138602172753732773210998917616157036955239452439293560655527184718896706762515628979705817765 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (192147462479881043813894198574713491999535315160673234240199950360185706725342053324880807378237259407679525886218232957739930523560008495054743068330449848229424279811561 : Int) * 1000000000000000000000 * ((1287 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G029082P03AtanSeries.lo) = N3.frac (192147462479881043813894198574713491999535315160673234240199950360185706725342053324880807378237259407679525886218232957739930523560008495054743068330449848229424279811561) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt17 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((643501108793284386803 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) + (55957502743711461265046674751832307134528346012926037410387341964309908000053923154884348104912586725572635067180936767703663924453568485747554155876373851 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (192147462480121610659663968107227955064046403032360910302223403390678816222165111181774401731836841239519293823791082355117367959832295605903026640596503554451020581997079 : Int) * 1000000000000000000000 * ((1287 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G029082P03AtanSeries.hi) = N3.frac (192147462480121610659663968107227955064046403032360910302223403390678816222165111181774401731836841239519293823791082355117367959832295605903026640596503554451020581997079) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G029082P03AtanShifted.lo = N3.frac (192147462479881043813894198574713491999535315160673234240199950360185706725342053324880807378237259407679525886218232957739930523560008495054743068330449848229424279811561) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_67768e24dd812b4c
  have hBridge21 : q11EdgeS005G029082P03AtanShifted.hi = N3.frac (192147462480121610659663968107227955064046403032360910302223403390678816222165111181774401731836841239519293823791082355117367959832295605903026640596503554451020581997079) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bb0707a47cfac963
  have hInt22 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (192147462479881043813894198574713491999535315160673234240199950360185706725342053324880807378237259407679525886218232957739930523560008495054743068330449848229424279811561 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (192147462479881043813894198574713491999535315160673234240199950360185706725342053324880807378237259407679525886218232957739930523560008495054743068330449848229424279811561 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G029082P03AtanSeries.lo) = q11EdgeS005G029082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (192147462480121610659663968107227955064046403032360910302223403390678816222165111181774401731836841239519293823791082355117367959832295605903026640596503554451020581997079 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (192147462480121610659663968107227955064046403032360910302223403390678816222165111181774401731836841239519293823791082355117367959832295605903026640596503554451020581997079 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G029082P03AtanSeries.hi) = q11EdgeS005G029082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G029082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_0b5a9a0c2846154b : q11EdgeS005G029082P03AtanPositive.lo = N3.frac (211754828578411050647063302886518530303724118973985465218978157830593106807004490740111165157460859504877274709932639296846729686996179830186255097311820666801157845251561) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G029082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f65ef2c198a61281 : q11EdgeS005G029082P03AtanPositive.hi = N3.frac (211754828578651617494118733341995131608807403848791158892361113520161358022597383799256872607975973609707389512991157227626630246581507044607799963881632460443296693520919) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G029082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P03AtanPositive_exact : atanP q11EdgeS005G029082P03AtanMagnitude = q11EdgeS005G029082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G029082P03AtanMagnitude q11EdgeS005G029082P03AtanReduced q11EdgeS005G029082P03AtanShifted q11EdgeS005G029082P03AtanPositive
    q11EdgeS005G029082P03AtanReduced_exact q11EdgeS005G029082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G029082P03AtanMagnitude = N3.frac (97682705446997947) (90504220687500000) := by simp only [q11EdgeS005G029082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (90504220687500000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 90504220687500000 < (97682705446997947 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G029082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G029082P03AtanShifted.lo = N3.frac (192147462479881043813894198574713491999535315160673234240199950360185706725342053324880807378237259407679525886218232957739930523560008495054743068330449848229424279811561) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_67768e24dd812b4c
  have hBridge24 : q11EdgeS005G029082P03AtanShifted.hi = N3.frac (192147462480121610659663968107227955064046403032360910302223403390678816222165111181774401731836841239519293823791082355117367959832295605903026640596503554451020581997079) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bb0707a47cfac963
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt32 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt33 : ((157079632679489661923 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) - (192147462480121610659663968107227955064046403032360910302223403390678816222165111181774401731836841239519293823791082355117367959832295605903026640596503554451020581997079 : Int) * 100000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (211754828578411050647063302886518530303724118973985465218978157830593106807004490740111165157460859504877274709932639296846729686996179830186255097311820666801157845251561 : Int) * 100000000000000000000 * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G029082P03AtanShifted.hi) = N3.frac (211754828578411050647063302886518530303724118973985465218978157830593106807004490740111165157460859504877274709932639296846729686996179830186255097311820666801157845251561) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) - (192147462479881043813894198574713491999535315160673234240199950360185706725342053324880807378237259407679525886218232957739930523560008495054743068330449848229424279811561 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (211754828578651617494118733341995131608807403848791158892361113520161358022597383799256872607975973609707389512991157227626630246581507044607799963881632460443296693520919 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G029082P03AtanShifted.lo) = N3.frac (211754828578651617494118733341995131608807403848791158892361113520161358022597383799256872607975973609707389512991157227626630246581507044607799963881632460443296693520919) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G029082P03AtanPositive.lo = N3.frac (211754828578411050647063302886518530303724118973985465218978157830593106807004490740111165157460859504877274709932639296846729686996179830186255097311820666801157845251561) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0b5a9a0c2846154b
  have hBridge46 : q11EdgeS005G029082P03AtanPositive.hi = N3.frac (211754828578651617494118733341995131608807403848791158892361113520161358022597383799256872607975973609707389512991157227626630246581507044607799963881632460443296693520919) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f65ef2c198a61281
  have hInt47 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt48 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt49 : (211754828578411050647063302886518530303724118973985465218978157830593106807004490740111165157460859504877274709932639296846729686996179830186255097311820666801157845251561 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (211754828578411050647063302886518530303724118973985465218978157830593106807004490740111165157460859504877274709932639296846729686996179830186255097311820666801157845251561 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G029082P03AtanShifted.hi) = q11EdgeS005G029082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (211754828578651617494118733341995131608807403848791158892361113520161358022597383799256872607975973609707389512991157227626630246581507044607799963881632460443296693520919 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (211754828578651617494118733341995131608807403848791158892361113520161358022597383799256872607975973609707389512991157227626630246581507044607799963881632460443296693520919 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G029082P03AtanShifted.lo) = q11EdgeS005G029082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G029082P03AtanValue_exact : atanI q11EdgeS005G029082P03AtanArgument = q11EdgeS005G029082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G029082P03AtanArgument q11EdgeS005G029082P03AtanMagnitude q11EdgeS005G029082P03AtanPositive q11EdgeS005G029082P03AtanValue
    q11EdgeS005G029082P03AtanMagnitude_exact q11EdgeS005G029082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G029082P03AtanArgument = N3.frac (-97682705446997947) (90504220687500000) := by simp only [q11EdgeS005G029082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (90504220687500000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-97682705446997947 : Int) * 1 < (0 : Int) * 90504220687500000 := by decide +kernel
  have hBridge8 : q11EdgeS005G029082P03AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G029082P03AtanPositive.lo = N3.frac (211754828578411050647063302886518530303724118973985465218978157830593106807004490740111165157460859504877274709932639296846729686996179830186255097311820666801157845251561) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0b5a9a0c2846154b
  have hBridge10 : q11EdgeS005G029082P03AtanPositive.hi = N3.frac (211754828578651617494118733341995131608807403848791158892361113520161358022597383799256872607975973609707389512991157227626630246581507044607799963881632460443296693520919) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f65ef2c198a61281
  have hBridge11 : (-q11EdgeS005G029082P03AtanPositive.hi) = N3.frac (-211754828578651617494118733341995131608807403848791158892361113520161358022597383799256872607975973609707389512991157227626630246581507044607799963881632460443296693520919) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (211754828578651617494118733341995131608807403848791158892361113520161358022597383799256872607975973609707389512991157227626630246581507044607799963881632460443296693520919) (((613689422607421875 * 2 ^ 507 : Nat) : Int)))
  have hInt12 : 0 < ((613689422607421875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : (-905475511084 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) ≤ (-211754828578651617494118733341995131608807403848791158892361113520161358022597383799256872607975973609707389512991157227626630246581507044607799963881632460443296693520919 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 32770518540318596331675988264532593359217228951920005780786696111555720166172184463893967694614050783001438915709439689629359726889449372641628686342921959095757602553856 rfl
  have hInt14 : (-211754828578651617494118733341995131608807403848791158892361113520161358022597383799256872607975973609707389512991157227626630246581507044607799963881632460443296693520919 : Int) * 1099511627776 < ((-905475511084 : Int)+1) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 224361666052109051782763412359070928912683302863108337973180344338866899216934270134175405402519655897491185746898581025022899133862168111466880530425078040904242397446143 rfl
  have hBridge15 : (rdn (-q11EdgeS005G029082P03AtanPositive.hi)) = N3.frac (-905475511084) 1099511627776 := root129_rdn_cert (-905475511084 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G029082P03AtanPositive.lo) = N3.frac (-211754828578411050647063302886518530303724118973985465218978157830593106807004490740111165157460859504877274709932639296846729686996179830186255097311820666801157845251561) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (211754828578411050647063302886518530303724118973985465218978157830593106807004490740111165157460859504877274709932639296846729686996179830186255097311820666801157845251561) (((613689422607421875 * 2 ^ 507 : Nat) : Int)))
  have hInt17 : 0 < ((613689422607421875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((-905475511082 : Int)-1) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) < (-211754828578411050647063302886518530303724118973985465218978157830593106807004490740111165157460859504877274709932639296846729686996179830186255097311820666801157845251561 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 40144379542747320818679582473217607034045319671010156878088092367365661181454772744788673689616975158333527706993176428053505960362410375323610239005214645943452685041663 rfl
  have hInt19 : (-211754828578411050647063302886518530303724118973985465218978157830593106807004490740111165157460859504877274709932639296846729686996179830186255097311820666801157845251561 : Int) * 1099511627776 ≤ (-905475511082 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 216987805049680327295759818150385915237855212144018186875878948083056958201651681853280699407516731522159096955614844286598752900389207108784898977762785354056547314958336 rfl
  have hBridge20 : (rup (-q11EdgeS005G029082P03AtanPositive.lo)) = N3.frac (-905475511082) 1099511627776 := root129_rup_cert (-905475511082 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G029082P03AtanValue.lo = N3.frac (-226368877771) (274877906944) := by simp only [q11EdgeS005G029082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G029082P03AtanValue.hi = N3.frac (-452737755541) (549755813888) := by simp only [q11EdgeS005G029082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-905475511084 : Int) * 274877906944 = (-226368877771 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G029082P03AtanPositive.hi)) = q11EdgeS005G029082P03AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-905475511082 : Int) * 549755813888 = (-452737755541 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G029082P03AtanPositive.lo)) = q11EdgeS005G029082P03AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G029082P03 : EV := ⟨⟨((283202352219 : Rat) / 1099511627776), ((283202352599 : Rat) / 1099511627776)⟩, ⟨((-204350069811 : Rat) / 1099511627776), ((-408700138381 : Rat) / 2199023255552)⟩, ⟨((-226368877771 : Rat) / 274877906944), ((-452737755541 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G029082P03AtU_exact : edge q11EdgeS005G029082P03U q11EdgeS005G029082Y = q11EdgeS005G029082P03 := by
  refine q11Edge082_exact q11EdgeS005G029082P03U q11EdgeS005G029082Y q11EdgeS005G029082P03LogArgument q11EdgeS005G029082P03AtanArgument q11EdgeS005G029082P03LogValue q11EdgeS005G029082P03AtanValue q11EdgeS005G029082P03
    q11EdgeS005G029082P03LogArgument_exact q11EdgeS005G029082P03AtanArgument_exact q11EdgeS005G029082P03LogValue_exact q11EdgeS005G029082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G029082P03U = N3.frac (-293048116340993841) (481091158850611250) := by simp only [q11EdgeS005G029082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G029082Y = N3.frac (217210129650000) (384872927080489) := by simp only [q11EdgeS005G029082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (481091158850611250 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-293048116340993841 : Int) * 1 < (0 : Int) * 481091158850611250 := by decide +kernel
  have hBridge19 : q11EdgeS005G029082P03U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (384872927080489 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 384872927080489 ≤ (217210129650000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G029082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G029082P03LogValue.lo = N3.frac (-204350069811) (549755813888) := by simp only [q11EdgeS005G029082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G029082P03LogValue.hi = N3.frac (-408700138381) (1099511627776) := by simp only [q11EdgeS005G029082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-204350069811 : Int) * (1099511627776 : Int) = (-204350069811 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P03LogValue.lo) = N3.frac (-204350069811) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-408700138381 : Int) * (2199023255552 : Int) = (-408700138381 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P03LogValue.hi) = N3.frac (-408700138381) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G029082P03AtanValue.lo = N3.frac (-226368877771) (274877906944) := by simp only [q11EdgeS005G029082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G029082P03AtanValue.hi = N3.frac (-452737755541) (549755813888) := by simp only [q11EdgeS005G029082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-408700138381 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2607723393933 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P03LogValue.hi) - (1 : Rat)) = N3.frac (-2607723393933) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (481091158850611250 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1057930646352955529400156160000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-293048116340993841 : Int) * (-2607723393933 : Int) * (1057930646352955529400156160000 : Int) = (764188428530409096590769766653 : Int) * 481091158850611250 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G029082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P03LogValue.hi) - (1 : Rat))) = N3.frac (764188428530409096590769766653) (1057930646352955529400156160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (6612066539705972058750976 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (217210129650000 : Int) * (-226368877771 : Int) * (6612066539705972058750976 : Int) = (-3073100830585244563134375 : Int) * 384872927080489 * 274877906944 := by decide +kernel
  have hBridge52 : (q11EdgeS005G029082Y * q11EdgeS005G029082P03AtanValue.lo) = N3.frac (-3073100830585244563134375) (6612066539705972058750976) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1057930646352955529400156160000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (6612066539705972058750976 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (1057930646352955529400156160000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((764188428530409096590769766653 : Int) * 6612066539705972058750976 + (-3073100830585244563134375 : Int) * 1057930646352955529400156160000) * (1057930646352955529400156160000 : Int) = (272492295636769966489269766653 : Int) * 1057930646352955529400156160000 * 6612066539705972058750976 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G029082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G029082Y * q11EdgeS005G029082P03AtanValue.lo)) = N3.frac (272492295636769966489269766653) (1057930646352955529400156160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-204350069811 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1303861697587 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P03LogValue.lo) - (1 : Rat)) = N3.frac (-1303861697587) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (481091158850611250 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (528965323176477764700078080000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-293048116340993841 : Int) * (-1303861697587 : Int) * (528965323176477764700078080000 : Int) = (382094214447040904484971561667 : Int) * 481091158850611250 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G029082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P03LogValue.lo) - (1 : Rat))) = N3.frac (382094214447040904484971561667) (528965323176477764700078080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (13224133079411944117501952 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (217210129650000 : Int) * (-452737755541 : Int) * (13224133079411944117501952 : Int) = (-6146201661156913493165625 : Int) * 384872927080489 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G029082Y * q11EdgeS005G029082P03AtanValue.hi) = N3.frac (-6146201661156913493165625) (13224133079411944117501952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (528965323176477764700078080000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (13224133079411944117501952 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (528965323176477764700078080000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((382094214447040904484971561667 : Int) * 13224133079411944117501952 + (-6146201661156913493165625 : Int) * 528965323176477764700078080000) * (528965323176477764700078080000 : Int) = (136246148000764364758346561667 : Int) * 528965323176477764700078080000 * 13224133079411944117501952 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G029082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G029082Y * q11EdgeS005G029082P03AtanValue.hi)) = N3.frac (136246148000764364758346561667) (528965323176477764700078080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1057930646352955529400156160000 : Nat) := by decide +kernel
  have hInt79 : (283202352219 : Int) * 1057930646352955529400156160000 ≤ (272492295636769966489269766653 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (272492295636769966489269766653 : Int) * 1099511627776 < ((283202352219 : Int)+1) * 1057930646352955529400156160000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G029082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G029082Y * q11EdgeS005G029082P03AtanValue.lo))) = N3.frac (283202352219) 1099511627776 := root129_rdn_cert (283202352219 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (528965323176477764700078080000 : Nat) := by decide +kernel
  have hInt83 : ((283202352599 : Int)-1) * 528965323176477764700078080000 < (136246148000764364758346561667 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (136246148000764364758346561667 : Int) * 1099511627776 ≤ (283202352599 : Int) * 528965323176477764700078080000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G029082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G029082Y * q11EdgeS005G029082P03AtanValue.hi))) = N3.frac (283202352599) 1099511627776 := root129_rup_cert (283202352599 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G029082P03.g.lo = N3.frac (283202352219) (1099511627776) := by simp only [q11EdgeS005G029082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (283202352219 : Int) * 1099511627776 = (283202352219 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G029082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G029082Y * q11EdgeS005G029082P03AtanValue.lo))) = q11EdgeS005G029082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G029082P03.g.hi = N3.frac (283202352599) (1099511627776) := by simp only [q11EdgeS005G029082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (283202352599 : Int) * 1099511627776 = (283202352599 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G029082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G029082Y * q11EdgeS005G029082P03AtanValue.hi))) = q11EdgeS005G029082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G029082P03.l.lo = N3.frac (-204350069811) (1099511627776) := by simp only [q11EdgeS005G029082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-204350069811 : Int) * 1099511627776 = (-204350069811 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P03LogValue.lo) = q11EdgeS005G029082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G029082P03.l.hi = N3.frac (-408700138381) (2199023255552) := by simp only [q11EdgeS005G029082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-408700138381 : Int) * 2199023255552 = (-408700138381 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P03LogValue.hi) = q11EdgeS005G029082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G029082P03.a.lo = N3.frac (-226368877771) (274877906944) := by simp only [q11EdgeS005G029082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-226368877771 : Int) * 274877906944 = (-226368877771 : Int) * 274877906944 := by decide +kernel
  have hBridge110 : q11EdgeS005G029082P03AtanValue.lo = q11EdgeS005G029082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G029082P03.a.hi = N3.frac (-452737755541) (549755813888) := by simp only [q11EdgeS005G029082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-452737755541 : Int) * 549755813888 = (-452737755541 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G029082P03AtanValue.hi = q11EdgeS005G029082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G029082P03_exact : edge (q11EdgeS005G029082X - pinnedEdge 3) q11EdgeS005G029082Y = q11EdgeS005G029082P03 := by
  rw [q11EdgeS005G029082P03U_exact]
  exact q11EdgeS005G029082P03AtU_exact

end Li2Lean.P0.Q11Data
end
