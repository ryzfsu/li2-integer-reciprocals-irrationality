/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G011.Coordinates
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

def q11EdgeS005G011082P03U : Rat := ((53631320961740500431 : Rat) / 188471431937899251250)
def q11EdgeS005G011082P03LogArgument : Rat := ((48084734504158840330479753634270311185761 : Rat) / 35521480656722189913487082995310626562500)
def q11EdgeS005G011082P03AtanArgument : Rat := ((53631320961740500431 : Rat) / 212622707903125000000)
theorem q11EdgeS005G011082P03U_exact : q11EdgeS005G011082X - pinnedEdge 3 = q11EdgeS005G011082P03U := by
  have hBridge1 : q11EdgeS005G011082X = N3.frac (685703863691710129849) (753885727751597005000) := by simp only [q11EdgeS005G011082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (188471431937899251250 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((685703863691710129849 : Int) * 32 - (20 : Int) * 753885727751597005000) * (188471431937899251250 : Int) = (53631320961740500431 : Int) * 753885727751597005000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G011082X - pinnedEdge 3) = N3.frac (53631320961740500431) (188471431937899251250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G011082P03U = N3.frac (53631320961740500431) (188471431937899251250) := by simp only [q11EdgeS005G011082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (188471431937899251250 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (188471431937899251250 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (53631320961740500431 : Int) * 188471431937899251250 = (53631320961740500431 : Int) * 188471431937899251250 := by decide +kernel
  have hBridge12 : (q11EdgeS005G011082X - pinnedEdge 3) = q11EdgeS005G011082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G011082P03LogArgument_exact : q11EdgeS005G011082P03U ^ 2 + q11EdgeS005G011082Y ^ 2 = q11EdgeS005G011082P03LogArgument := by
  have hBridge1 : q11EdgeS005G011082P03U = N3.frac (53631320961740500431) (188471431937899251250) := by simp only [q11EdgeS005G011082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (188471431937899251250 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (188471431937899251250 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (35521480656722189913487082995310626562500 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (53631320961740500431 : Int) * (53631320961740500431 : Int) * (35521480656722189913487082995310626562500 : Int) = (2876318588101225996094988009270311185761 : Int) * 188471431937899251250 * 188471431937899251250 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082P03U * q11EdgeS005G011082P03U) = N3.frac (2876318588101225996094988009270311185761) (35521480656722189913487082995310626562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P03U ^ 2) = (q11EdgeS005G011082P03U * q11EdgeS005G011082P03U) := pow_two q11EdgeS005G011082P03U
  have hBridge8 : (q11EdgeS005G011082P03U ^ 2) = N3.frac (2876318588101225996094988009270311185761) (35521480656722189913487082995310626562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082Y = N3.frac (170098166322500000) (150777145550319401) := by simp only [q11EdgeS005G011082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (150777145550319401 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (150777145550319401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (22733747620302201544631733116998801 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (170098166322500000 : Int) * (170098166322500000 : Int) * (22733747620302201544631733116998801 : Int) = (28933386186276873174006250000000000 : Int) * 150777145550319401 * 150777145550319401 := by decide +kernel
  have hBridge14 : (q11EdgeS005G011082Y * q11EdgeS005G011082Y) = N3.frac (28933386186276873174006250000000000) (22733747620302201544631733116998801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G011082Y ^ 2) = (q11EdgeS005G011082Y * q11EdgeS005G011082Y) := pow_two q11EdgeS005G011082Y
  have hBridge16 : (q11EdgeS005G011082Y ^ 2) = N3.frac (28933386186276873174006250000000000) (22733747620302201544631733116998801) := hBridge15.trans hBridge14
  have hInt17 : (35521480656722189913487082995310626562500 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (22733747620302201544631733116998801 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (35521480656722189913487082995310626562500 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((2876318588101225996094988009270311185761 : Int) * 22733747620302201544631733116998801 + (28933386186276873174006250000000000 : Int) * 35521480656722189913487082995310626562500) * (35521480656722189913487082995310626562500 : Int) = (48084734504158840330479753634270311185761 : Int) * 35521480656722189913487082995310626562500 * 22733747620302201544631733116998801 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G011082P03U ^ 2) + (q11EdgeS005G011082Y ^ 2)) = N3.frac (48084734504158840330479753634270311185761) (35521480656722189913487082995310626562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G011082P03LogArgument = N3.frac (48084734504158840330479753634270311185761) (35521480656722189913487082995310626562500) := by simp only [q11EdgeS005G011082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (35521480656722189913487082995310626562500 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (35521480656722189913487082995310626562500 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (48084734504158840330479753634270311185761 : Int) * 35521480656722189913487082995310626562500 = (48084734504158840330479753634270311185761 : Int) * 35521480656722189913487082995310626562500 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G011082P03U ^ 2) + (q11EdgeS005G011082Y ^ 2)) = q11EdgeS005G011082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G011082P03AtanArgument_exact : q11EdgeS005G011082P03U / q11EdgeS005G011082Y = q11EdgeS005G011082P03AtanArgument := by
  have hBridge1 : q11EdgeS005G011082P03U = N3.frac (53631320961740500431) (188471431937899251250) := by simp only [q11EdgeS005G011082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082Y = N3.frac (170098166322500000) (150777145550319401) := by simp only [q11EdgeS005G011082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (188471431937899251250 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (150777145550319401 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (212622707903125000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (170098166322500000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (53631320961740500431 : Int) * 150777145550319401 * (212622707903125000000 : Int) = (53631320961740500431 : Int) * 188471431937899251250 * (170098166322500000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082P03U / q11EdgeS005G011082Y) = N3.frac (53631320961740500431) (212622707903125000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G011082P03AtanArgument = N3.frac (53631320961740500431) (212622707903125000000) := by simp only [q11EdgeS005G011082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (212622707903125000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (212622707903125000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (53631320961740500431 : Int) * 212622707903125000000 = (53631320961740500431 : Int) * 212622707903125000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G011082P03U / q11EdgeS005G011082Y) = q11EdgeS005G011082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G011082P03LogK : Int := 1
def q11EdgeS005G011082P03LogDown : Rat := ((744193706573 : Rat) / 1099511627776)
def q11EdgeS005G011082P03LogUp : Rat := ((372096853287 : Rat) / 549755813888)
def q11EdgeS005G011082P03LogY : Rat := ((-355317921203 : Rat) / 1843705334349)
theorem q11EdgeS005G011082P03LogK_exact : logRed q11EdgeS005G011082P03LogArgument = q11EdgeS005G011082P03LogK := by
  have hBridge1 : q11EdgeS005G011082P03LogArgument = N3.frac (48084734504158840330479753634270311185761) (35521480656722189913487082995310626562500) := by simp only [q11EdgeS005G011082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (35521480656722189913487082995310626562500 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (8764566452507225563570066617954203463341 : Int) * 48084734504158840330479753634270311185761 + (-11864422403605868056259273581064620221907 : Int) * 35521480656722189913487082995310626562500 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G011082P03LogArgument.num = (48084734504158840330479753634270311185761 : Int) ∧ q11EdgeS005G011082P03LogArgument.den = (35521480656722189913487082995310626562500 : Nat) := N3.canonical hInt2 (8764566452507225563570066617954203463341) (-11864422403605868056259273581064620221907) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 48084734504158840330479753634270311185761 := by decide +kernel
  have hInt6 : (48084734504158840330479753634270311185761 : Nat) < 2 ^ (135 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 48084734504158840330479753634270311185761 = 135 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 35521480656722189913487082995310626562500 := by decide +kernel
  have hInt9 : (35521480656722189913487082995310626562500 : Nat) < 2 ^ (134 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 35521480656722189913487082995310626562500 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (35521480656722189913487082995310626562500 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (71042961313444379826974165990621253125000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (48084734504158840330479753634270311185761 : Int) * 1 * (71042961313444379826974165990621253125000 : Int) = (48084734504158840330479753634270311185761 : Int) * 35521480656722189913487082995310626562500 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G011082P03LogArgument / pow2z (1 : Int)) = N3.frac (48084734504158840330479753634270311185761) (71042961313444379826974165990621253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (71042961313444379826974165990621253125000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (48084734504158840330479753634270311185761 : Int) * 3 ≤ (4 : Int) * 71042961313444379826974165990621253125000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G011082P03LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (71042961313444379826974165990621253125000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 71042961313444379826974165990621253125000 ≤ (48084734504158840330479753634270311185761 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G011082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (135 : Int) - 134 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G011082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G011082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 48084734504158840330479753634270311185761 : Int) - (Nat.log2 35521480656722189913487082995310626562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G011082P03LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G011082P03LogDown_exact : rdn (q11EdgeS005G011082P03LogArgument / pow2z q11EdgeS005G011082P03LogK) = q11EdgeS005G011082P03LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G011082P03LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G011082P03LogK]
  have hBridge8 : pow2z q11EdgeS005G011082P03LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082P03LogArgument = N3.frac (48084734504158840330479753634270311185761) (35521480656722189913487082995310626562500) := by simp only [q11EdgeS005G011082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (35521480656722189913487082995310626562500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (71042961313444379826974165990621253125000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (48084734504158840330479753634270311185761 : Int) * 1 * (71042961313444379826974165990621253125000 : Int) = (48084734504158840330479753634270311185761 : Int) * 35521480656722189913487082995310626562500 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082P03LogArgument / pow2z q11EdgeS005G011082P03LogK) = N3.frac (48084734504158840330479753634270311185761) (71042961313444379826974165990621253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (71042961313444379826974165990621253125000 : Nat) := by decide +kernel
  have hInt17 : (744193706573 : Int) * 71042961313444379826974165990621253125000 ≤ (48084734504158840330479753634270311185761 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (48084734504158840330479753634270311185761 : Int) * 1099511627776 < ((744193706573 : Int)+1) * 71042961313444379826974165990621253125000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G011082P03LogArgument / pow2z q11EdgeS005G011082P03LogK)) = N3.frac (744193706573) 1099511627776 := root129_rdn_cert (744193706573 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G011082P03LogDown = N3.frac (744193706573) (1099511627776) := by simp only [q11EdgeS005G011082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (744193706573 : Int) * 1099511627776 = (744193706573 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G011082P03LogArgument / pow2z q11EdgeS005G011082P03LogK)) = q11EdgeS005G011082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G011082P03LogUp_exact : rup (q11EdgeS005G011082P03LogArgument / pow2z q11EdgeS005G011082P03LogK) = q11EdgeS005G011082P03LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G011082P03LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G011082P03LogK]
  have hBridge8 : pow2z q11EdgeS005G011082P03LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082P03LogArgument = N3.frac (48084734504158840330479753634270311185761) (35521480656722189913487082995310626562500) := by simp only [q11EdgeS005G011082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (35521480656722189913487082995310626562500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (71042961313444379826974165990621253125000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (48084734504158840330479753634270311185761 : Int) * 1 * (71042961313444379826974165990621253125000 : Int) = (48084734504158840330479753634270311185761 : Int) * 35521480656722189913487082995310626562500 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082P03LogArgument / pow2z q11EdgeS005G011082P03LogK) = N3.frac (48084734504158840330479753634270311185761) (71042961313444379826974165990621253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (71042961313444379826974165990621253125000 : Nat) := by decide +kernel
  have hInt17 : ((744193706574 : Int)-1) * 71042961313444379826974165990621253125000 < (48084734504158840330479753634270311185761 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (48084734504158840330479753634270311185761 : Int) * 1099511627776 ≤ (744193706574 : Int) * 71042961313444379826974165990621253125000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G011082P03LogArgument / pow2z q11EdgeS005G011082P03LogK)) = N3.frac (744193706574) 1099511627776 := root129_rup_cert (744193706574 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G011082P03LogUp = N3.frac (372096853287) (549755813888) := by simp only [q11EdgeS005G011082P03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (744193706574 : Int) * 549755813888 = (372096853287 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G011082P03LogArgument / pow2z q11EdgeS005G011082P03LogK)) = q11EdgeS005G011082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G011082P03LogY_exact : logCoordinate q11EdgeS005G011082P03LogDown = q11EdgeS005G011082P03LogY := by
  have hBridge1 : q11EdgeS005G011082P03LogDown = N3.frac (744193706573) (1099511627776) := by simp only [q11EdgeS005G011082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((744193706573 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-355317921203 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G011082P03LogDown - (1 : Rat)) = N3.frac (-355317921203) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((744193706573 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1843705334349 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G011082P03LogDown + (1 : Rat)) = N3.frac (1843705334349) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1843705334349 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1843705334349 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-355317921203 : Int) * 1099511627776 * (1843705334349 : Int) = (-355317921203 : Int) * 1099511627776 * (1843705334349 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G011082P03LogDown - (1 : Rat)) / (q11EdgeS005G011082P03LogDown + (1 : Rat))) = N3.frac (-355317921203) (1843705334349) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G011082P03LogDown = ((q11EdgeS005G011082P03LogDown - (1 : Rat)) / (q11EdgeS005G011082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G011082P03LogDown = N3.frac (-355317921203) (1843705334349) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G011082P03LogY = N3.frac (-355317921203) (1843705334349) := by simp only [q11EdgeS005G011082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1843705334349 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1843705334349 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-355317921203 : Int) * 1843705334349 = (-355317921203 : Int) * 1843705334349 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G011082P03LogDown = q11EdgeS005G011082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G011082P03LogH0 : Rat := ((25278019808949072991058683200491044264264285290274447571096606605170421993412852853451055684690467142276695712438746648778036 : Rat) / 24961909924817700806384008186070686949417507176021410369584037303993004040546062015804214156483795124605170762607384336795055)
def q11EdgeS005G011082P03LogH1 : Rat := ((2503824302223999724749960591104707943490514823724394632243764956898991530804167042893548026906310909 : Rat) / 7343359454365225663650577113761086538322012608325315880662165316850782988821554911173932042041036055)
def q11EdgeS005G011082P03LogH2 : Rat := ((443860999552022733211735492165035678766024622217380493485330124401896850336 : Rat) / 2160288545164637021897215520376591870134950687579721675856363288012419477055)
def q11EdgeS005G011082P03LogH3 : Rat := ((130887118638449444295288511075287233011805874735655 : Rat) / 889727008233745440313134386719810611125764116965277)
def q11EdgeS005G011082P03LogH4 : Rat := ((4280888931680969836055188 : Rat) / 37391742958976536671791811)
def q11EdgeS005G011082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G011082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G011082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G011082P03LogP1 : Rat := ((126250825128021316967209 : Rat) / 3399249359906957879253801)
def q11EdgeS005G011082P03LogP2 : Rat := ((15939270845506218785782725992868594989581249681 : Rat) / 11554896210827862861209537489867670274360572947601)
def q11EdgeS005G011082P03LogP3 : Rat := ((2012346096184174109474312457699655271278067947230875589364091118710329 : Rat) / 39277973548447945852676645825028943093362739774176757742842968872953081401)
def q11EdgeS005G011082P03LogP4 : Rat := ((254060355086404530692092067304587485494899361218535644449081799068246468345886748209662601761 : Rat) / 133515626443004102975465038432019755242218411060460288739312096670014236160391907475889673491655201)
def q11EdgeS005G011082P03LogP5 : Rat := ((32075329461976659530932708183489953304068116701603815172395660684948536972321031803029539539091128867546692862655049 : Rat) / 453852907723958196479709239746739762716681948654934733992437041890781891646292036650985711936069002265548559320134260669001)
def q11EdgeS005G011082P03LogP6 : Rat := ((4049536810827685316403738675672788881198322633984243187717788203727201697952740100883300428543722057553963369545520599241300884020211288241 : Rat) / 1542759206072576519008939854912633133596645489687605243297550229970877485163777868080718866674130034681834438619834226349533701375958663500932122801)
theorem q11EdgeS005G011082P03LogH6_exact : hsum (q11EdgeS005G011082P03LogY ^ 2) 6 0 = q11EdgeS005G011082P03LogH6 := by
  have hBridge1 : q11EdgeS005G011082P03LogY = N3.frac (-355317921203) (1843705334349) := by simp only [q11EdgeS005G011082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1843705334349 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1843705334349 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3399249359906957879253801 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-355317921203 : Int) * (-355317921203 : Int) * (3399249359906957879253801 : Int) = (126250825128021316967209 : Int) * 1843705334349 * 1843705334349 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082P03LogY * q11EdgeS005G011082P03LogY) = N3.frac (126250825128021316967209) (3399249359906957879253801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P03LogY ^ 2) = (q11EdgeS005G011082P03LogY * q11EdgeS005G011082P03LogY) := pow_two q11EdgeS005G011082P03LogY
  have hBridge8 : (q11EdgeS005G011082P03LogY ^ 2) = N3.frac (126250825128021316967209) (3399249359906957879253801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082P03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G011082P03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G011082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G011082P03LogH5_exact : hsum (q11EdgeS005G011082P03LogY ^ 2) 5 1 = q11EdgeS005G011082P03LogH5 := by
  have hBridge1 : q11EdgeS005G011082P03LogY = N3.frac (-355317921203) (1843705334349) := by simp only [q11EdgeS005G011082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1843705334349 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1843705334349 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3399249359906957879253801 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-355317921203 : Int) * (-355317921203 : Int) * (3399249359906957879253801 : Int) = (126250825128021316967209 : Int) * 1843705334349 * 1843705334349 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082P03LogY * q11EdgeS005G011082P03LogY) = N3.frac (126250825128021316967209) (3399249359906957879253801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P03LogY ^ 2) = (q11EdgeS005G011082P03LogY * q11EdgeS005G011082P03LogY) := pow_two q11EdgeS005G011082P03LogY
  have hBridge8 : (q11EdgeS005G011082P03LogY ^ 2) = N3.frac (126250825128021316967209) (3399249359906957879253801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082P03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G011082P03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G011082P03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G011082P03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3399249359906957879253801 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (126250825128021316967209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3399249359906957879253801 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G011082P03LogY ^ 2) * q11EdgeS005G011082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G011082P03LogY ^ 2) * q11EdgeS005G011082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G011082P03LogY ^ 2) * q11EdgeS005G011082P03LogH6)) = q11EdgeS005G011082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G011082P03LogY ^ 2) 5 0 q11EdgeS005G011082P03LogH6 q11EdgeS005G011082P03LogH5 q11EdgeS005G011082P03LogH6_exact hBridge32
theorem q11EdgeS005G011082P03LogH4_exact : hsum (q11EdgeS005G011082P03LogY ^ 2) 4 2 = q11EdgeS005G011082P03LogH4 := by
  have hBridge1 : q11EdgeS005G011082P03LogY = N3.frac (-355317921203) (1843705334349) := by simp only [q11EdgeS005G011082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1843705334349 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1843705334349 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3399249359906957879253801 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-355317921203 : Int) * (-355317921203 : Int) * (3399249359906957879253801 : Int) = (126250825128021316967209 : Int) * 1843705334349 * 1843705334349 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082P03LogY * q11EdgeS005G011082P03LogY) = N3.frac (126250825128021316967209) (3399249359906957879253801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P03LogY ^ 2) = (q11EdgeS005G011082P03LogY * q11EdgeS005G011082P03LogY) := pow_two q11EdgeS005G011082P03LogY
  have hBridge8 : (q11EdgeS005G011082P03LogY ^ 2) = N3.frac (126250825128021316967209) (3399249359906957879253801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082P03LogH4 = N3.frac (4280888931680969836055188) (37391742958976536671791811) := by simp only [q11EdgeS005G011082P03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G011082P03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G011082P03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3399249359906957879253801 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (37391742958976536671791811 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (126250825128021316967209 : Int) * (1 : Int) * (37391742958976536671791811 : Int) = (126250825128021316967209 : Int) * 3399249359906957879253801 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G011082P03LogY ^ 2) * q11EdgeS005G011082P03LogH5) = N3.frac (126250825128021316967209) (37391742958976536671791811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (37391742958976536671791811 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (37391742958976536671791811 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 37391742958976536671791811 + (126250825128021316967209 : Int) * 9) * (37391742958976536671791811 : Int) = (4280888931680969836055188 : Int) * 9 * 37391742958976536671791811 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G011082P03LogY ^ 2) * q11EdgeS005G011082P03LogH5)) = N3.frac (4280888931680969836055188) (37391742958976536671791811) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37391742958976536671791811 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (37391742958976536671791811 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4280888931680969836055188 : Int) * 37391742958976536671791811 = (4280888931680969836055188 : Int) * 37391742958976536671791811 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G011082P03LogY ^ 2) * q11EdgeS005G011082P03LogH5)) = q11EdgeS005G011082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G011082P03LogY ^ 2) 4 1 q11EdgeS005G011082P03LogH5 q11EdgeS005G011082P03LogH4 q11EdgeS005G011082P03LogH5_exact hBridge32
theorem q11EdgeS005G011082P03LogH3_exact : hsum (q11EdgeS005G011082P03LogY ^ 2) 3 3 = q11EdgeS005G011082P03LogH3 := by
  have hBridge1 : q11EdgeS005G011082P03LogY = N3.frac (-355317921203) (1843705334349) := by simp only [q11EdgeS005G011082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1843705334349 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1843705334349 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3399249359906957879253801 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-355317921203 : Int) * (-355317921203 : Int) * (3399249359906957879253801 : Int) = (126250825128021316967209 : Int) * 1843705334349 * 1843705334349 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082P03LogY * q11EdgeS005G011082P03LogY) = N3.frac (126250825128021316967209) (3399249359906957879253801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P03LogY ^ 2) = (q11EdgeS005G011082P03LogY * q11EdgeS005G011082P03LogY) := pow_two q11EdgeS005G011082P03LogY
  have hBridge8 : (q11EdgeS005G011082P03LogY ^ 2) = N3.frac (126250825128021316967209) (3399249359906957879253801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082P03LogH3 = N3.frac (130887118638449444295288511075287233011805874735655) (889727008233745440313134386719810611125764116965277) := by simp only [q11EdgeS005G011082P03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G011082P03LogH4 = N3.frac (4280888931680969836055188) (37391742958976536671791811) := by simp only [q11EdgeS005G011082P03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3399249359906957879253801 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (37391742958976536671791811 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (127103858319106491473304912388544373017966302423611 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (126250825128021316967209 : Int) * (4280888931680969836055188 : Int) * (127103858319106491473304912388544373017966302423611 : Int) = (540465759906136117426228383820408570548510330292 : Int) * 3399249359906957879253801 * 37391742958976536671791811 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G011082P03LogY ^ 2) * q11EdgeS005G011082P03LogH4) = N3.frac (540465759906136117426228383820408570548510330292) (127103858319106491473304912388544373017966302423611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (127103858319106491473304912388544373017966302423611 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (889727008233745440313134386719810611125764116965277 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 127103858319106491473304912388544373017966302423611 + (540465759906136117426228383820408570548510330292 : Int) * 7) * (889727008233745440313134386719810611125764116965277 : Int) = (130887118638449444295288511075287233011805874735655 : Int) * 7 * 127103858319106491473304912388544373017966302423611 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G011082P03LogY ^ 2) * q11EdgeS005G011082P03LogH4)) = N3.frac (130887118638449444295288511075287233011805874735655) (889727008233745440313134386719810611125764116965277) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (889727008233745440313134386719810611125764116965277 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (889727008233745440313134386719810611125764116965277 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (130887118638449444295288511075287233011805874735655 : Int) * 889727008233745440313134386719810611125764116965277 = (130887118638449444295288511075287233011805874735655 : Int) * 889727008233745440313134386719810611125764116965277 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G011082P03LogY ^ 2) * q11EdgeS005G011082P03LogH4)) = q11EdgeS005G011082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G011082P03LogY ^ 2) 3 2 q11EdgeS005G011082P03LogH4 q11EdgeS005G011082P03LogH3 q11EdgeS005G011082P03LogH4_exact hBridge32
theorem q11EdgeS005G011082P03LogH2_exact : hsum (q11EdgeS005G011082P03LogY ^ 2) 2 4 = q11EdgeS005G011082P03LogH2 := by
  have hBridge1 : q11EdgeS005G011082P03LogY = N3.frac (-355317921203) (1843705334349) := by simp only [q11EdgeS005G011082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1843705334349 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1843705334349 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3399249359906957879253801 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-355317921203 : Int) * (-355317921203 : Int) * (3399249359906957879253801 : Int) = (126250825128021316967209 : Int) * 1843705334349 * 1843705334349 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082P03LogY * q11EdgeS005G011082P03LogY) = N3.frac (126250825128021316967209) (3399249359906957879253801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P03LogY ^ 2) = (q11EdgeS005G011082P03LogY * q11EdgeS005G011082P03LogY) := pow_two q11EdgeS005G011082P03LogY
  have hBridge8 : (q11EdgeS005G011082P03LogY ^ 2) = N3.frac (126250825128021316967209) (3399249359906957879253801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082P03LogH2 = N3.frac (443860999552022733211735492165035678766024622217380493485330124401896850336) (2160288545164637021897215520376591870134950687579721675856363288012419477055) := by simp only [q11EdgeS005G011082P03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G011082P03LogH3 = N3.frac (130887118638449444295288511075287233011805874735655) (889727008233745440313134386719810611125764116965277) := by simp only [q11EdgeS005G011082P03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3399249359906957879253801 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (889727008233745440313134386719810611125764116965277 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (432057709032927404379443104075318374026990137515944335171272657602483895411 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (126250825128021316967209 : Int) * (130887118638449444295288511075287233011805874735655 : Int) * (432057709032927404379443104075318374026990137515944335171272657602483895411 : Int) = (2360658103819065766458477617943460947806896940287231662811493359882590985 : Int) * 3399249359906957879253801 * 889727008233745440313134386719810611125764116965277 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G011082P03LogY ^ 2) * q11EdgeS005G011082P03LogH3) = N3.frac (2360658103819065766458477617943460947806896940287231662811493359882590985) (432057709032927404379443104075318374026990137515944335171272657602483895411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (432057709032927404379443104075318374026990137515944335171272657602483895411 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2160288545164637021897215520376591870134950687579721675856363288012419477055 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 432057709032927404379443104075318374026990137515944335171272657602483895411 + (2360658103819065766458477617943460947806896940287231662811493359882590985 : Int) * 5) * (2160288545164637021897215520376591870134950687579721675856363288012419477055 : Int) = (443860999552022733211735492165035678766024622217380493485330124401896850336 : Int) * 5 * 432057709032927404379443104075318374026990137515944335171272657602483895411 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G011082P03LogY ^ 2) * q11EdgeS005G011082P03LogH3)) = N3.frac (443860999552022733211735492165035678766024622217380493485330124401896850336) (2160288545164637021897215520376591870134950687579721675856363288012419477055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2160288545164637021897215520376591870134950687579721675856363288012419477055 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2160288545164637021897215520376591870134950687579721675856363288012419477055 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (443860999552022733211735492165035678766024622217380493485330124401896850336 : Int) * 2160288545164637021897215520376591870134950687579721675856363288012419477055 = (443860999552022733211735492165035678766024622217380493485330124401896850336 : Int) * 2160288545164637021897215520376591870134950687579721675856363288012419477055 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G011082P03LogY ^ 2) * q11EdgeS005G011082P03LogH3)) = q11EdgeS005G011082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G011082P03LogY ^ 2) 2 3 q11EdgeS005G011082P03LogH3 q11EdgeS005G011082P03LogH2 q11EdgeS005G011082P03LogH3_exact hBridge32
theorem q11EdgeS005G011082P03LogH1_exact : hsum (q11EdgeS005G011082P03LogY ^ 2) 1 5 = q11EdgeS005G011082P03LogH1 := by
  have hBridge1 : q11EdgeS005G011082P03LogY = N3.frac (-355317921203) (1843705334349) := by simp only [q11EdgeS005G011082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1843705334349 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1843705334349 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3399249359906957879253801 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-355317921203 : Int) * (-355317921203 : Int) * (3399249359906957879253801 : Int) = (126250825128021316967209 : Int) * 1843705334349 * 1843705334349 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082P03LogY * q11EdgeS005G011082P03LogY) = N3.frac (126250825128021316967209) (3399249359906957879253801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P03LogY ^ 2) = (q11EdgeS005G011082P03LogY * q11EdgeS005G011082P03LogY) := pow_two q11EdgeS005G011082P03LogY
  have hBridge8 : (q11EdgeS005G011082P03LogY ^ 2) = N3.frac (126250825128021316967209) (3399249359906957879253801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082P03LogH1 = N3.frac (2503824302223999724749960591104707943490514823724394632243764956898991530804167042893548026906310909) (7343359454365225663650577113761086538322012608325315880662165316850782988821554911173932042041036055) := by simp only [q11EdgeS005G011082P03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G011082P03LogH2 = N3.frac (443860999552022733211735492165035678766024622217380493485330124401896850336) (2160288545164637021897215520376591870134950687579721675856363288012419477055) := by simp only [q11EdgeS005G011082P03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3399249359906957879253801 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2160288545164637021897215520376591870134950687579721675856363288012419477055 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7343359454365225663650577113761086538322012608325315880662165316850782988821554911173932042041036055 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (126250825128021316967209 : Int) * (443860999552022733211735492165035678766024622217380493485330124401896850336 : Int) * (7343359454365225663650577113761086538322012608325315880662165316850782988821554911173932042041036055 : Int) = (56037817435591170199768219851012430716510620949289338689709851282063867863648739168904012892632224 : Int) * 3399249359906957879253801 * 2160288545164637021897215520376591870134950687579721675856363288012419477055 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G011082P03LogY ^ 2) * q11EdgeS005G011082P03LogH2) = N3.frac (56037817435591170199768219851012430716510620949289338689709851282063867863648739168904012892632224) (7343359454365225663650577113761086538322012608325315880662165316850782988821554911173932042041036055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (7343359454365225663650577113761086538322012608325315880662165316850782988821554911173932042041036055 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (7343359454365225663650577113761086538322012608325315880662165316850782988821554911173932042041036055 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 7343359454365225663650577113761086538322012608325315880662165316850782988821554911173932042041036055 + (56037817435591170199768219851012430716510620949289338689709851282063867863648739168904012892632224 : Int) * 3) * (7343359454365225663650577113761086538322012608325315880662165316850782988821554911173932042041036055 : Int) = (2503824302223999724749960591104707943490514823724394632243764956898991530804167042893548026906310909 : Int) * 3 * 7343359454365225663650577113761086538322012608325315880662165316850782988821554911173932042041036055 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G011082P03LogY ^ 2) * q11EdgeS005G011082P03LogH2)) = N3.frac (2503824302223999724749960591104707943490514823724394632243764956898991530804167042893548026906310909) (7343359454365225663650577113761086538322012608325315880662165316850782988821554911173932042041036055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7343359454365225663650577113761086538322012608325315880662165316850782988821554911173932042041036055 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (7343359454365225663650577113761086538322012608325315880662165316850782988821554911173932042041036055 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2503824302223999724749960591104707943490514823724394632243764956898991530804167042893548026906310909 : Int) * 7343359454365225663650577113761086538322012608325315880662165316850782988821554911173932042041036055 = (2503824302223999724749960591104707943490514823724394632243764956898991530804167042893548026906310909 : Int) * 7343359454365225663650577113761086538322012608325315880662165316850782988821554911173932042041036055 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G011082P03LogY ^ 2) * q11EdgeS005G011082P03LogH2)) = q11EdgeS005G011082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G011082P03LogY ^ 2) 1 4 q11EdgeS005G011082P03LogH2 q11EdgeS005G011082P03LogH1 q11EdgeS005G011082P03LogH2_exact hBridge32
theorem q11EdgeS005G011082P03LogH0_exact : hsum (q11EdgeS005G011082P03LogY ^ 2) 0 6 = q11EdgeS005G011082P03LogH0 := by
  have hBridge1 : q11EdgeS005G011082P03LogY = N3.frac (-355317921203) (1843705334349) := by simp only [q11EdgeS005G011082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1843705334349 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1843705334349 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3399249359906957879253801 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-355317921203 : Int) * (-355317921203 : Int) * (3399249359906957879253801 : Int) = (126250825128021316967209 : Int) * 1843705334349 * 1843705334349 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082P03LogY * q11EdgeS005G011082P03LogY) = N3.frac (126250825128021316967209) (3399249359906957879253801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P03LogY ^ 2) = (q11EdgeS005G011082P03LogY * q11EdgeS005G011082P03LogY) := pow_two q11EdgeS005G011082P03LogY
  have hBridge8 : (q11EdgeS005G011082P03LogY ^ 2) = N3.frac (126250825128021316967209) (3399249359906957879253801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082P03LogH0 = N3.frac (25278019808949072991058683200491044264264285290274447571096606605170421993412852853451055684690467142276695712438746648778036) (24961909924817700806384008186070686949417507176021410369584037303993004040546062015804214156483795124605170762607384336795055) := by simp only [q11EdgeS005G011082P03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G011082P03LogH1 = N3.frac (2503824302223999724749960591104707943490514823724394632243764956898991530804167042893548026906310909) (7343359454365225663650577113761086538322012608325315880662165316850782988821554911173932042041036055) := by simp only [q11EdgeS005G011082P03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3399249359906957879253801 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (7343359454365225663650577113761086538322012608325315880662165316850782988821554911173932042041036055 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (24961909924817700806384008186070686949417507176021410369584037303993004040546062015804214156483795124605170762607384336795055 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (126250825128021316967209 : Int) * (2503824302223999724749960591104707943490514823724394632243764956898991530804167042893548026906310909 : Int) * (24961909924817700806384008186070686949417507176021410369584037303993004040546062015804214156483795124605170762607384336795055 : Int) = (316109884131372184674675014420357314846778114253037201512569301177417952866790837646841528206672017671524949831362311982981 : Int) * 3399249359906957879253801 * 7343359454365225663650577113761086538322012608325315880662165316850782988821554911173932042041036055 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G011082P03LogY ^ 2) * q11EdgeS005G011082P03LogH1) = N3.frac (316109884131372184674675014420357314846778114253037201512569301177417952866790837646841528206672017671524949831362311982981) (24961909924817700806384008186070686949417507176021410369584037303993004040546062015804214156483795124605170762607384336795055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (24961909924817700806384008186070686949417507176021410369584037303993004040546062015804214156483795124605170762607384336795055 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (24961909924817700806384008186070686949417507176021410369584037303993004040546062015804214156483795124605170762607384336795055 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 24961909924817700806384008186070686949417507176021410369584037303993004040546062015804214156483795124605170762607384336795055 + (316109884131372184674675014420357314846778114253037201512569301177417952866790837646841528206672017671524949831362311982981 : Int) * 1) * (24961909924817700806384008186070686949417507176021410369584037303993004040546062015804214156483795124605170762607384336795055 : Int) = (25278019808949072991058683200491044264264285290274447571096606605170421993412852853451055684690467142276695712438746648778036 : Int) * 1 * 24961909924817700806384008186070686949417507176021410369584037303993004040546062015804214156483795124605170762607384336795055 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G011082P03LogY ^ 2) * q11EdgeS005G011082P03LogH1)) = N3.frac (25278019808949072991058683200491044264264285290274447571096606605170421993412852853451055684690467142276695712438746648778036) (24961909924817700806384008186070686949417507176021410369584037303993004040546062015804214156483795124605170762607384336795055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24961909924817700806384008186070686949417507176021410369584037303993004040546062015804214156483795124605170762607384336795055 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (24961909924817700806384008186070686949417507176021410369584037303993004040546062015804214156483795124605170762607384336795055 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (25278019808949072991058683200491044264264285290274447571096606605170421993412852853451055684690467142276695712438746648778036 : Int) * 24961909924817700806384008186070686949417507176021410369584037303993004040546062015804214156483795124605170762607384336795055 = (25278019808949072991058683200491044264264285290274447571096606605170421993412852853451055684690467142276695712438746648778036 : Int) * 24961909924817700806384008186070686949417507176021410369584037303993004040546062015804214156483795124605170762607384336795055 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G011082P03LogY ^ 2) * q11EdgeS005G011082P03LogH1)) = q11EdgeS005G011082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G011082P03LogY ^ 2) 0 5 q11EdgeS005G011082P03LogH1 q11EdgeS005G011082P03LogH0 q11EdgeS005G011082P03LogH1_exact hBridge32
theorem q11EdgeS005G011082P03LogP0_exact : (q11EdgeS005G011082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G011082P03LogP0 := by
  have hBridge1 : q11EdgeS005G011082P03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G011082P03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G011082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G011082P03LogP1_exact : (q11EdgeS005G011082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G011082P03LogP1 := by
  have hBridge1 : q11EdgeS005G011082P03LogP1 = N3.frac (126250825128021316967209) (3399249359906957879253801) := by simp only [q11EdgeS005G011082P03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082P03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G011082P03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082P03LogY = N3.frac (-355317921203) (1843705334349) := by simp only [q11EdgeS005G011082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1843705334349 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1843705334349 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3399249359906957879253801 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-355317921203 : Int) * (-355317921203 : Int) * (3399249359906957879253801 : Int) = (126250825128021316967209 : Int) * 1843705334349 * 1843705334349 := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082P03LogY * q11EdgeS005G011082P03LogY) = N3.frac (126250825128021316967209) (3399249359906957879253801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P03LogY ^ 2) = (q11EdgeS005G011082P03LogY * q11EdgeS005G011082P03LogY) := pow_two q11EdgeS005G011082P03LogY
  have hBridge10 : (q11EdgeS005G011082P03LogY ^ 2) = N3.frac (126250825128021316967209) (3399249359906957879253801) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3399249359906957879253801 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3399249359906957879253801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (126250825128021316967209 : Int) * (3399249359906957879253801 : Int) = (126250825128021316967209 : Int) * 1 * 3399249359906957879253801 := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082P03LogP0 * (q11EdgeS005G011082P03LogY ^ 2)) = N3.frac (126250825128021316967209) (3399249359906957879253801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3399249359906957879253801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3399249359906957879253801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (126250825128021316967209 : Int) * 3399249359906957879253801 = (126250825128021316967209 : Int) * 3399249359906957879253801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G011082P03LogP0 * (q11EdgeS005G011082P03LogY ^ 2)) = q11EdgeS005G011082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P03LogY ^ 2) 0 q11EdgeS005G011082P03LogP0 q11EdgeS005G011082P03LogP1 q11EdgeS005G011082P03LogP0_exact hBridge19
theorem q11EdgeS005G011082P03LogP2_exact : (q11EdgeS005G011082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G011082P03LogP2 := by
  have hBridge1 : q11EdgeS005G011082P03LogP2 = N3.frac (15939270845506218785782725992868594989581249681) (11554896210827862861209537489867670274360572947601) := by simp only [q11EdgeS005G011082P03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082P03LogP1 = N3.frac (126250825128021316967209) (3399249359906957879253801) := by simp only [q11EdgeS005G011082P03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082P03LogY = N3.frac (-355317921203) (1843705334349) := by simp only [q11EdgeS005G011082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1843705334349 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1843705334349 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3399249359906957879253801 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-355317921203 : Int) * (-355317921203 : Int) * (3399249359906957879253801 : Int) = (126250825128021316967209 : Int) * 1843705334349 * 1843705334349 := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082P03LogY * q11EdgeS005G011082P03LogY) = N3.frac (126250825128021316967209) (3399249359906957879253801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P03LogY ^ 2) = (q11EdgeS005G011082P03LogY * q11EdgeS005G011082P03LogY) := pow_two q11EdgeS005G011082P03LogY
  have hBridge10 : (q11EdgeS005G011082P03LogY ^ 2) = N3.frac (126250825128021316967209) (3399249359906957879253801) := hBridge9.trans hBridge8
  have hInt11 : (3399249359906957879253801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3399249359906957879253801 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (11554896210827862861209537489867670274360572947601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (126250825128021316967209 : Int) * (126250825128021316967209 : Int) * (11554896210827862861209537489867670274360572947601 : Int) = (15939270845506218785782725992868594989581249681 : Int) * 3399249359906957879253801 * 3399249359906957879253801 := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082P03LogP1 * (q11EdgeS005G011082P03LogY ^ 2)) = N3.frac (15939270845506218785782725992868594989581249681) (11554896210827862861209537489867670274360572947601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11554896210827862861209537489867670274360572947601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (11554896210827862861209537489867670274360572947601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (15939270845506218785782725992868594989581249681 : Int) * 11554896210827862861209537489867670274360572947601 = (15939270845506218785782725992868594989581249681 : Int) * 11554896210827862861209537489867670274360572947601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G011082P03LogP1 * (q11EdgeS005G011082P03LogY ^ 2)) = q11EdgeS005G011082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P03LogY ^ 2) 1 q11EdgeS005G011082P03LogP1 q11EdgeS005G011082P03LogP2 q11EdgeS005G011082P03LogP1_exact hBridge19
theorem q11EdgeS005G011082P03LogP3_exact : (q11EdgeS005G011082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G011082P03LogP3 := by
  have hBridge1 : q11EdgeS005G011082P03LogP3 = N3.frac (2012346096184174109474312457699655271278067947230875589364091118710329) (39277973548447945852676645825028943093362739774176757742842968872953081401) := by simp only [q11EdgeS005G011082P03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082P03LogP2 = N3.frac (15939270845506218785782725992868594989581249681) (11554896210827862861209537489867670274360572947601) := by simp only [q11EdgeS005G011082P03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082P03LogY = N3.frac (-355317921203) (1843705334349) := by simp only [q11EdgeS005G011082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1843705334349 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1843705334349 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3399249359906957879253801 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-355317921203 : Int) * (-355317921203 : Int) * (3399249359906957879253801 : Int) = (126250825128021316967209 : Int) * 1843705334349 * 1843705334349 := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082P03LogY * q11EdgeS005G011082P03LogY) = N3.frac (126250825128021316967209) (3399249359906957879253801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P03LogY ^ 2) = (q11EdgeS005G011082P03LogY * q11EdgeS005G011082P03LogY) := pow_two q11EdgeS005G011082P03LogY
  have hBridge10 : (q11EdgeS005G011082P03LogY ^ 2) = N3.frac (126250825128021316967209) (3399249359906957879253801) := hBridge9.trans hBridge8
  have hInt11 : (11554896210827862861209537489867670274360572947601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3399249359906957879253801 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (39277973548447945852676645825028943093362739774176757742842968872953081401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (15939270845506218785782725992868594989581249681 : Int) * (126250825128021316967209 : Int) * (39277973548447945852676645825028943093362739774176757742842968872953081401 : Int) = (2012346096184174109474312457699655271278067947230875589364091118710329 : Int) * 11554896210827862861209537489867670274360572947601 * 3399249359906957879253801 := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082P03LogP2 * (q11EdgeS005G011082P03LogY ^ 2)) = N3.frac (2012346096184174109474312457699655271278067947230875589364091118710329) (39277973548447945852676645825028943093362739774176757742842968872953081401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (39277973548447945852676645825028943093362739774176757742842968872953081401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (39277973548447945852676645825028943093362739774176757742842968872953081401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2012346096184174109474312457699655271278067947230875589364091118710329 : Int) * 39277973548447945852676645825028943093362739774176757742842968872953081401 = (2012346096184174109474312457699655271278067947230875589364091118710329 : Int) * 39277973548447945852676645825028943093362739774176757742842968872953081401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G011082P03LogP2 * (q11EdgeS005G011082P03LogY ^ 2)) = q11EdgeS005G011082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P03LogY ^ 2) 2 q11EdgeS005G011082P03LogP2 q11EdgeS005G011082P03LogP3 q11EdgeS005G011082P03LogP2_exact hBridge19
theorem q11EdgeS005G011082P03LogP4_exact : (q11EdgeS005G011082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G011082P03LogP4 := by
  have hBridge1 : q11EdgeS005G011082P03LogP4 = N3.frac (254060355086404530692092067304587485494899361218535644449081799068246468345886748209662601761) (133515626443004102975465038432019755242218411060460288739312096670014236160391907475889673491655201) := by simp only [q11EdgeS005G011082P03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082P03LogP3 = N3.frac (2012346096184174109474312457699655271278067947230875589364091118710329) (39277973548447945852676645825028943093362739774176757742842968872953081401) := by simp only [q11EdgeS005G011082P03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082P03LogY = N3.frac (-355317921203) (1843705334349) := by simp only [q11EdgeS005G011082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1843705334349 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1843705334349 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3399249359906957879253801 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-355317921203 : Int) * (-355317921203 : Int) * (3399249359906957879253801 : Int) = (126250825128021316967209 : Int) * 1843705334349 * 1843705334349 := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082P03LogY * q11EdgeS005G011082P03LogY) = N3.frac (126250825128021316967209) (3399249359906957879253801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P03LogY ^ 2) = (q11EdgeS005G011082P03LogY * q11EdgeS005G011082P03LogY) := pow_two q11EdgeS005G011082P03LogY
  have hBridge10 : (q11EdgeS005G011082P03LogY ^ 2) = N3.frac (126250825128021316967209) (3399249359906957879253801) := hBridge9.trans hBridge8
  have hInt11 : (39277973548447945852676645825028943093362739774176757742842968872953081401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3399249359906957879253801 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (133515626443004102975465038432019755242218411060460288739312096670014236160391907475889673491655201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2012346096184174109474312457699655271278067947230875589364091118710329 : Int) * (126250825128021316967209 : Int) * (133515626443004102975465038432019755242218411060460288739312096670014236160391907475889673491655201 : Int) = (254060355086404530692092067304587485494899361218535644449081799068246468345886748209662601761 : Int) * 39277973548447945852676645825028943093362739774176757742842968872953081401 * 3399249359906957879253801 := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082P03LogP3 * (q11EdgeS005G011082P03LogY ^ 2)) = N3.frac (254060355086404530692092067304587485494899361218535644449081799068246468345886748209662601761) (133515626443004102975465038432019755242218411060460288739312096670014236160391907475889673491655201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (133515626443004102975465038432019755242218411060460288739312096670014236160391907475889673491655201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (133515626443004102975465038432019755242218411060460288739312096670014236160391907475889673491655201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (254060355086404530692092067304587485494899361218535644449081799068246468345886748209662601761 : Int) * 133515626443004102975465038432019755242218411060460288739312096670014236160391907475889673491655201 = (254060355086404530692092067304587485494899361218535644449081799068246468345886748209662601761 : Int) * 133515626443004102975465038432019755242218411060460288739312096670014236160391907475889673491655201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G011082P03LogP3 * (q11EdgeS005G011082P03LogY ^ 2)) = q11EdgeS005G011082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P03LogY ^ 2) 3 q11EdgeS005G011082P03LogP3 q11EdgeS005G011082P03LogP4 q11EdgeS005G011082P03LogP3_exact hBridge19
theorem q11EdgeS005G011082P03LogP5_exact : (q11EdgeS005G011082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G011082P03LogP5 := by
  have hBridge1 : q11EdgeS005G011082P03LogP5 = N3.frac (32075329461976659530932708183489953304068116701603815172395660684948536972321031803029539539091128867546692862655049) (453852907723958196479709239746739762716681948654934733992437041890781891646292036650985711936069002265548559320134260669001) := by simp only [q11EdgeS005G011082P03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082P03LogP4 = N3.frac (254060355086404530692092067304587485494899361218535644449081799068246468345886748209662601761) (133515626443004102975465038432019755242218411060460288739312096670014236160391907475889673491655201) := by simp only [q11EdgeS005G011082P03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082P03LogY = N3.frac (-355317921203) (1843705334349) := by simp only [q11EdgeS005G011082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1843705334349 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1843705334349 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3399249359906957879253801 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-355317921203 : Int) * (-355317921203 : Int) * (3399249359906957879253801 : Int) = (126250825128021316967209 : Int) * 1843705334349 * 1843705334349 := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082P03LogY * q11EdgeS005G011082P03LogY) = N3.frac (126250825128021316967209) (3399249359906957879253801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P03LogY ^ 2) = (q11EdgeS005G011082P03LogY * q11EdgeS005G011082P03LogY) := pow_two q11EdgeS005G011082P03LogY
  have hBridge10 : (q11EdgeS005G011082P03LogY ^ 2) = N3.frac (126250825128021316967209) (3399249359906957879253801) := hBridge9.trans hBridge8
  have hInt11 : (133515626443004102975465038432019755242218411060460288739312096670014236160391907475889673491655201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3399249359906957879253801 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (453852907723958196479709239746739762716681948654934733992437041890781891646292036650985711936069002265548559320134260669001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (254060355086404530692092067304587485494899361218535644449081799068246468345886748209662601761 : Int) * (126250825128021316967209 : Int) * (453852907723958196479709239746739762716681948654934733992437041890781891646292036650985711936069002265548559320134260669001 : Int) = (32075329461976659530932708183489953304068116701603815172395660684948536972321031803029539539091128867546692862655049 : Int) * 133515626443004102975465038432019755242218411060460288739312096670014236160391907475889673491655201 * 3399249359906957879253801 := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082P03LogP4 * (q11EdgeS005G011082P03LogY ^ 2)) = N3.frac (32075329461976659530932708183489953304068116701603815172395660684948536972321031803029539539091128867546692862655049) (453852907723958196479709239746739762716681948654934733992437041890781891646292036650985711936069002265548559320134260669001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (453852907723958196479709239746739762716681948654934733992437041890781891646292036650985711936069002265548559320134260669001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (453852907723958196479709239746739762716681948654934733992437041890781891646292036650985711936069002265548559320134260669001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (32075329461976659530932708183489953304068116701603815172395660684948536972321031803029539539091128867546692862655049 : Int) * 453852907723958196479709239746739762716681948654934733992437041890781891646292036650985711936069002265548559320134260669001 = (32075329461976659530932708183489953304068116701603815172395660684948536972321031803029539539091128867546692862655049 : Int) * 453852907723958196479709239746739762716681948654934733992437041890781891646292036650985711936069002265548559320134260669001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G011082P03LogP4 * (q11EdgeS005G011082P03LogY ^ 2)) = q11EdgeS005G011082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P03LogY ^ 2) 4 q11EdgeS005G011082P03LogP4 q11EdgeS005G011082P03LogP5 q11EdgeS005G011082P03LogP4_exact hBridge19
theorem q11EdgeS005G011082P03LogP6_exact : (q11EdgeS005G011082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G011082P03LogP6 := by
  have hBridge1 : q11EdgeS005G011082P03LogP6 = N3.frac (4049536810827685316403738675672788881198322633984243187717788203727201697952740100883300428543722057553963369545520599241300884020211288241) (1542759206072576519008939854912633133596645489687605243297550229970877485163777868080718866674130034681834438619834226349533701375958663500932122801) := by simp only [q11EdgeS005G011082P03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082P03LogP5 = N3.frac (32075329461976659530932708183489953304068116701603815172395660684948536972321031803029539539091128867546692862655049) (453852907723958196479709239746739762716681948654934733992437041890781891646292036650985711936069002265548559320134260669001) := by simp only [q11EdgeS005G011082P03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082P03LogY = N3.frac (-355317921203) (1843705334349) := by simp only [q11EdgeS005G011082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1843705334349 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1843705334349 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3399249359906957879253801 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-355317921203 : Int) * (-355317921203 : Int) * (3399249359906957879253801 : Int) = (126250825128021316967209 : Int) * 1843705334349 * 1843705334349 := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082P03LogY * q11EdgeS005G011082P03LogY) = N3.frac (126250825128021316967209) (3399249359906957879253801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P03LogY ^ 2) = (q11EdgeS005G011082P03LogY * q11EdgeS005G011082P03LogY) := pow_two q11EdgeS005G011082P03LogY
  have hBridge10 : (q11EdgeS005G011082P03LogY ^ 2) = N3.frac (126250825128021316967209) (3399249359906957879253801) := hBridge9.trans hBridge8
  have hInt11 : (453852907723958196479709239746739762716681948654934733992437041890781891646292036650985711936069002265548559320134260669001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3399249359906957879253801 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1542759206072576519008939854912633133596645489687605243297550229970877485163777868080718866674130034681834438619834226349533701375958663500932122801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (32075329461976659530932708183489953304068116701603815172395660684948536972321031803029539539091128867546692862655049 : Int) * (126250825128021316967209 : Int) * (1542759206072576519008939854912633133596645489687605243297550229970877485163777868080718866674130034681834438619834226349533701375958663500932122801 : Int) = (4049536810827685316403738675672788881198322633984243187717788203727201697952740100883300428543722057553963369545520599241300884020211288241 : Int) * 453852907723958196479709239746739762716681948654934733992437041890781891646292036650985711936069002265548559320134260669001 * 3399249359906957879253801 := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082P03LogP5 * (q11EdgeS005G011082P03LogY ^ 2)) = N3.frac (4049536810827685316403738675672788881198322633984243187717788203727201697952740100883300428543722057553963369545520599241300884020211288241) (1542759206072576519008939854912633133596645489687605243297550229970877485163777868080718866674130034681834438619834226349533701375958663500932122801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1542759206072576519008939854912633133596645489687605243297550229970877485163777868080718866674130034681834438619834226349533701375958663500932122801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1542759206072576519008939854912633133596645489687605243297550229970877485163777868080718866674130034681834438619834226349533701375958663500932122801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4049536810827685316403738675672788881198322633984243187717788203727201697952740100883300428543722057553963369545520599241300884020211288241 : Int) * 1542759206072576519008939854912633133596645489687605243297550229970877485163777868080718866674130034681834438619834226349533701375958663500932122801 = (4049536810827685316403738675672788881198322633984243187717788203727201697952740100883300428543722057553963369545520599241300884020211288241 : Int) * 1542759206072576519008939854912633133596645489687605243297550229970877485163777868080718866674130034681834438619834226349533701375958663500932122801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G011082P03LogP5 * (q11EdgeS005G011082P03LogY ^ 2)) = q11EdgeS005G011082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P03LogY ^ 2) 5 q11EdgeS005G011082P03LogP5 q11EdgeS005G011082P03LogP6 q11EdgeS005G011082P03LogP5_exact hBridge19
def q11EdgeS005G011082P03LogPositive : QI := ⟨((83240494087 : Rat) / 274877906944), ((332961978661 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G011082P03LogPositive_exact : logPos q11EdgeS005G011082P03LogArgument q11EdgeS005G011082P03LogK = q11EdgeS005G011082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G011082P03LogArgument q11EdgeS005G011082P03LogK q11EdgeS005G011082P03LogDown q11EdgeS005G011082P03LogUp q11EdgeS005G011082P03LogY q11EdgeS005G011082P03LogH0 q11EdgeS005G011082P03LogP6 q11EdgeS005G011082P03LogPositive
    q11EdgeS005G011082P03LogDown_exact q11EdgeS005G011082P03LogUp_exact q11EdgeS005G011082P03LogY_exact q11EdgeS005G011082P03LogH0_exact q11EdgeS005G011082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G011082P03LogDown = N3.frac (744193706573) (1099511627776) := by simp only [q11EdgeS005G011082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G011082P03LogUp = N3.frac (372096853287) (549755813888) := by simp only [q11EdgeS005G011082P03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G011082P03LogY = N3.frac (-355317921203) (1843705334349) := by simp only [q11EdgeS005G011082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G011082P03LogH0 = N3.frac (25278019808949072991058683200491044264264285290274447571096606605170421993412852853451055684690467142276695712438746648778036) (24961909924817700806384008186070686949417507176021410369584037303993004040546062015804214156483795124605170762607384336795055) := by simp only [q11EdgeS005G011082P03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G011082P03LogP6 = N3.frac (4049536810827685316403738675672788881198322633984243187717788203727201697952740100883300428543722057553963369545520599241300884020211288241) (1542759206072576519008939854912633133596645489687605243297550229970877485163777868080718866674130034681834438619834226349533701375958663500932122801) := by simp only [q11EdgeS005G011082P03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (744193706573 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G011082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1843705334349 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-355317921203 : Int) * 1 < (0 : Int) * 1843705334349 := by decide +kernel
  have hBridge16 : q11EdgeS005G011082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G011082P03LogY) = N3.frac (355317921203) (1843705334349) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-355317921203) (1843705334349))
  have hInt18 : (1843705334349 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (24961909924817700806384008186070686949417507176021410369584037303993004040546062015804214156483795124605170762607384336795055 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (46022406483925640518107674726386208886623915918760661201036473157611710067331885221383597583503154496410592477487286845687072501864844195 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-355317921203 : Int) * (25278019808949072991058683200491044264264285290274447571096606605170421993412852853451055684690467142276695712438746648778036 : Int) * (46022406483925640518107674726386208886623915918760661201036473157611710067331885221383597583503154496410592477487286845687072501864844195 : Int) = (-8981733450644039831276884720981016716797042429536848144311258806036633334241726235229955910390012617504731557175518528714594511685097308 : Int) * 1843705334349 * 24961909924817700806384008186070686949417507176021410369584037303993004040546062015804214156483795124605170762607384336795055 := by decide +kernel
  have hBridge22 : (q11EdgeS005G011082P03LogY * q11EdgeS005G011082P03LogH0) = N3.frac (-8981733450644039831276884720981016716797042429536848144311258806036633334241726235229955910390012617504731557175518528714594511685097308) (46022406483925640518107674726386208886623915918760661201036473157611710067331885221383597583503154496410592477487286845687072501864844195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (46022406483925640518107674726386208886623915918760661201036473157611710067331885221383597583503154496410592477487286845687072501864844195 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (46022406483925640518107674726386208886623915918760661201036473157611710067331885221383597583503154496410592477487286845687072501864844195 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-8981733450644039831276884720981016716797042429536848144311258806036633334241726235229955910390012617504731557175518528714594511685097308 : Int) * (46022406483925640518107674726386208886623915918760661201036473157611710067331885221383597583503154496410592477487286845687072501864844195 : Int) = (-17963466901288079662553769441962033433594084859073696288622517612073266668483452470459911820780025235009463114351037057429189023370194616 : Int) * 1 * 46022406483925640518107674726386208886623915918760661201036473157611710067331885221383597583503154496410592477487286845687072501864844195 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G011082P03LogY * q11EdgeS005G011082P03LogH0)) = N3.frac (-17963466901288079662553769441962033433594084859073696288622517612073266668483452470459911820780025235009463114351037057429189023370194616) (46022406483925640518107674726386208886623915918760661201036473157611710067331885221383597583503154496410592477487286845687072501864844195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1843705334349 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1542759206072576519008939854912633133596645489687605243297550229970877485163777868080718866674130034681834438619834226349533701375958663500932122801 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2844393377852037482139264009321727821761778857469309056655035338041078514316799361293728193001699269221774529492244180394720778635605389040389242341972031391549 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (355317921203 : Int) * (4049536810827685316403738675672788881198322633984243187717788203727201697952740100883300428543722057553963369545520599241300884020211288241 : Int) * (2844393377852037482139264009321727821761778857469309056655035338041078514316799361293728193001699269221774529492244180394720778635605389040389242341972031391549 : Int) = (1438873001458319408464823742097307572700880129877784730917098606373384763820859513583590812367874366086292187460523658202833889091507676374626758473923 : Int) * 1843705334349 * 1542759206072576519008939854912633133596645489687605243297550229970877485163777868080718866674130034681834438619834226349533701375958663500932122801 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G011082P03LogY) * q11EdgeS005G011082P03LogP6) = N3.frac (1438873001458319408464823742097307572700880129877784730917098606373384763820859513583590812367874366086292187460523658202833889091507676374626758473923) (2844393377852037482139264009321727821761778857469309056655035338041078514316799361293728193001699269221774529492244180394720778635605389040389242341972031391549) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1843705334349 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1843705334349 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3399249359906957879253801 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-355317921203 : Int) * (-355317921203 : Int) * (3399249359906957879253801 : Int) = (126250825128021316967209 : Int) * 1843705334349 * 1843705334349 := by decide +kernel
  have hBridge37 : (q11EdgeS005G011082P03LogY * q11EdgeS005G011082P03LogY) = N3.frac (126250825128021316967209) (3399249359906957879253801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G011082P03LogY ^ 2) = (q11EdgeS005G011082P03LogY * q11EdgeS005G011082P03LogY) := pow_two q11EdgeS005G011082P03LogY
  have hBridge39 : (q11EdgeS005G011082P03LogY ^ 2) = N3.frac (126250825128021316967209) (3399249359906957879253801) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (3399249359906957879253801 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (3399249359906957879253801 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 3399249359906957879253801 - (126250825128021316967209 : Int) * 1) * (3399249359906957879253801 : Int) = (3272998534778936562286592 : Int) * 1 * 3399249359906957879253801 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G011082P03LogY ^ 2)) = N3.frac (3272998534778936562286592) (3399249359906957879253801) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2844393377852037482139264009321727821761778857469309056655035338041078514316799361293728193001699269221774529492244180394720778635605389040389242341972031391549 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3399249359906957879253801 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (2738750345252531837736774909844996743059798690199782989778815963148455902627874474673078595298030823370538191256864766323701575544558120190907271606789218500608 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3272998534778936562286592 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1438873001458319408464823742097307572700880129877784730917098606373384763820859513583590812367874366086292187460523658202833889091507676374626758473923 : Int) * 3399249359906957879253801 * (2738750345252531837736774909844996743059798690199782989778815963148455902627874474673078595298030823370538191256864766323701575544558120190907271606789218500608 : Int) = (1438873001458319408464823742097307572700880129877784730917098606373384763820859513583590812367874366086292187460523658202833889091507676374626758473923 : Int) * 2844393377852037482139264009321727821761778857469309056655035338041078514316799361293728193001699269221774529492244180394720778635605389040389242341972031391549 * (3272998534778936562286592 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G011082P03LogY) * q11EdgeS005G011082P03LogP6) / ((1 : Rat) - (q11EdgeS005G011082P03LogY ^ 2))) = N3.frac (1438873001458319408464823742097307572700880129877784730917098606373384763820859513583590812367874366086292187460523658202833889091507676374626758473923) (2738750345252531837736774909844996743059798690199782989778815963148455902627874474673078595298030823370538191256864766323701575544558120190907271606789218500608) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (2738750345252531837736774909844996743059798690199782989778815963148455902627874474673078595298030823370538191256864766323701575544558120190907271606789218500608 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (1369375172626265918868387454922498371529899345099891494889407981574227951313937237336539297649015411685269095628432383161850787772279060095453635803394609250304 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (1438873001458319408464823742097307572700880129877784730917098606373384763820859513583590812367874366086292187460523658202833889091507676374626758473923 : Int) * (1369375172626265918868387454922498371529899345099891494889407981574227951313937237336539297649015411685269095628432383161850787772279060095453635803394609250304 : Int) = (1438873001458319408464823742097307572700880129877784730917098606373384763820859513583590812367874366086292187460523658202833889091507676374626758473923 : Int) * 1 * 2738750345252531837736774909844996743059798690199782989778815963148455902627874474673078595298030823370538191256864766323701575544558120190907271606789218500608 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G011082P03LogY) * q11EdgeS005G011082P03LogP6) / ((1 : Rat) - (q11EdgeS005G011082P03LogY ^ 2)))) = N3.frac (1438873001458319408464823742097307572700880129877784730917098606373384763820859513583590812367874366086292187460523658202833889091507676374626758473923) (1369375172626265918868387454922498371529899345099891494889407981574227951313937237336539297649015411685269095628432383161850787772279060095453635803394609250304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G011082P03LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G011082P03LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G011082P03LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G011082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((372096853287 : Int) * 1099511627776 - (744193706573 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G011082P03LogUp - q11EdgeS005G011082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (744193706573 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (744193706573 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (744193706573 : Int) = (1 : Int) * 1099511627776 * (744193706573 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G011082P03LogUp - q11EdgeS005G011082P03LogDown) / q11EdgeS005G011082P03LogDown) = N3.frac (1) (744193706573) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (46022406483925640518107674726386208886623915918760661201036473157611710067331885221383597583503154496410592477487286845687072501864844195 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (1369375172626265918868387454922498371529899345099891494889407981574227951313937237336539297649015411685269095628432383161850787772279060095453635803394609250304 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (75315634494444625537761310020737410434144463980494032218917438986582537322266548053509661370695847642689800259563781073901793327475348305249949969186703508766720 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-17963466901288079662553769441962033433594084859073696288622517612073266668483452470459911820780025235009463114351037057429189023370194616 : Int) * 1369375172626265918868387454922498371529899345099891494889407981574227951313937237336539297649015411685269095628432383161850787772279060095453635803394609250304 - (1438873001458319408464823742097307572700880129877784730917098606373384763820859513583590812367874366086292187460523658202833889091507676374626758473923 : Int) * 46022406483925640518107674726386208886623915918760661201036473157611710067331885221383597583503154496410592477487286845687072501864844195) * (75315634494444625537761310020737410434144463980494032218917438986582537322266548053509661370695847642689800259563781073901793327475348305249949969186703508766720 : Int) = (-29397200502870919381233576530476025889214716920560116843321388442104630779445716278852756025830871287025379291131330749456626802063923993101700266626302219760101 : Int) * 46022406483925640518107674726386208886623915918760661201036473157611710067331885221383597583503154496410592477487286845687072501864844195 * 1369375172626265918868387454922498371529899345099891494889407981574227951313937237336539297649015411685269095628432383161850787772279060095453635803394609250304 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G011082P03LogY * q11EdgeS005G011082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G011082P03LogY) * q11EdgeS005G011082P03LogP6) / ((1 : Rat) - (q11EdgeS005G011082P03LogY ^ 2))))) = N3.frac (-29397200502870919381233576530476025889214716920560116843321388442104630779445716278852756025830871287025379291131330749456626802063923993101700266626302219760101) (75315634494444625537761310020737410434144463980494032218917438986582537322266548053509661370695847642689800259563781073901793327475348305249949969186703508766720) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G011082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (75315634494444625537761310020737410434144463980494032218917438986582537322266548053509661370695847642689800259563781073901793327475348305249949969186703508766720 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (7182658624119246057296877863000622790731855772065547201053375147493604404665617757178274285382828487652759576755884272947482426402602034115786549490614272000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-29397200502870919381233576530476025889214716920560116843321388442104630779445716278852756025830871287025379291131330749456626802063923993101700266626302219760101 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 75315634494444625537761310020737410434144463980494032218917438986582537322266548053509661370695847642689800259563781073901793327475348305249949969186703508766720) * (7182658624119246057296877863000622790731855772065547201053375147493604404665617757178274285382828487652759576755884272947482426402602034115786549490614272000000000000000000000 : Int) = (2175104064849542115912545512945013850285355183809780386093685089837151075062491463193650031050954490015781604617271651892389406842309800379223982227285195527808624068090496299 : Int) * 75315634494444625537761310020737410434144463980494032218917438986582537322266548053509661370695847642689800259563781073901793327475348305249949969186703508766720 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G011082P03LogY * q11EdgeS005G011082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G011082P03LogY) * q11EdgeS005G011082P03LogP6) / ((1 : Rat) - (q11EdgeS005G011082P03LogY ^ 2))))) + ((q11EdgeS005G011082P03LogK : Rat) * L2.lo)) = N3.frac (2175104064849542115912545512945013850285355183809780386093685089837151075062491463193650031050954490015781604617271651892389406842309800379223982227285195527808624068090496299) (7182658624119246057296877863000622790731855772065547201053375147493604404665617757178274285382828487652759576755884272947482426402602034115786549490614272000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (46022406483925640518107674726386208886623915918760661201036473157611710067331885221383597583503154496410592477487286845687072501864844195 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1369375172626265918868387454922498371529899345099891494889407981574227951313937237336539297649015411685269095628432383161850787772279060095453635803394609250304 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (25105211498148208512587103340245803478048154660164677406305812995527512440755516017836553790231949214229933419854593691300597775825116101749983323062234502922240 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-17963466901288079662553769441962033433594084859073696288622517612073266668483452470459911820780025235009463114351037057429189023370194616 : Int) * 1369375172626265918868387454922498371529899345099891494889407981574227951313937237336539297649015411685269095628432383161850787772279060095453635803394609250304 + (1438873001458319408464823742097307572700880129877784730917098606373384763820859513583590812367874366086292187460523658202833889091507676374626758473923 : Int) * 46022406483925640518107674726386208886623915918760661201036473157611710067331885221383597583503154496410592477487286845687072501864844195) * (25105211498148208512587103340245803478048154660164677406305812995527512440755516017836553790231949214229933419854593691300597775825116101749983323062234502922240 : Int) = (-9799066781531629740272813866448471419503627974487767518921689347074594692791130752852736510545293975519733007213063376266341466584065397678618621805786262542857 : Int) * 46022406483925640518107674726386208886623915918760661201036473157611710067331885221383597583503154496410592477487286845687072501864844195 * 1369375172626265918868387454922498371529899345099891494889407981574227951313937237336539297649015411685269095628432383161850787772279060095453635803394609250304 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G011082P03LogY * q11EdgeS005G011082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G011082P03LogY) * q11EdgeS005G011082P03LogP6) / ((1 : Rat) - (q11EdgeS005G011082P03LogY ^ 2))))) = N3.frac (-9799066781531629740272813866448471419503627974487767518921689347074594692791130752852736510545293975519733007213063376266341466584065397678618621805786262542857) (25105211498148208512587103340245803478048154660164677406305812995527512440755516017836553790231949214229933419854593691300597775825116101749983323062234502922240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (25105211498148208512587103340245803478048154660164677406305812995527512440755516017836553790231949214229933419854593691300597775825116101749983323062234502922240 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (744193706573 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (25105211498148208512587103340245803478048154660164677406305812995527512440755516017836553790231949214229933419854593691300597775825116101749983323062234502922240 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-9799066781531629740272813866448471419503627974487767518921689347074594692791130752852736510545293975519733007213063376266341466584065397678618621805786262542857 : Int) * 744193706573 + (1 : Int) * 25105211498148208512587103340245803478048154660164677406305812995527512440755516017836553790231949214229933419854593691300597775825116101749983323062234502922240) * (25105211498148208512587103340245803478048154660164677406305812995527512440755516017836553790231949214229933419854593691300597775825116101749983323062234502922240 : Int) = (-9799066781497894959561273987925399426542529817187121239971710751625457586271216231558942478757967123851770011556543893543561048321367247270854926048190879635977 : Int) * 25105211498148208512587103340245803478048154660164677406305812995527512440755516017836553790231949214229933419854593691300597775825116101749983323062234502922240 * 744193706573 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G011082P03LogY * q11EdgeS005G011082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G011082P03LogY) * q11EdgeS005G011082P03LogP6) / ((1 : Rat) - (q11EdgeS005G011082P03LogY ^ 2))))) + ((q11EdgeS005G011082P03LogUp - q11EdgeS005G011082P03LogDown) / q11EdgeS005G011082P03LogDown)) = N3.frac (-9799066781497894959561273987925399426542529817187121239971710751625457586271216231558942478757967123851770011556543893543561048321367247270854926048190879635977) (25105211498148208512587103340245803478048154660164677406305812995527512440755516017836553790231949214229933419854593691300597775825116101749983323062234502922240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G011082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (25105211498148208512587103340245803478048154660164677406305812995527512440755516017836553790231949214229933419854593691300597775825116101749983323062234502922240 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (2394219541373082019098959287666874263577285257355182400351125049164534801555205919059424761794276162550919858918628090982494142134200678038595516496871424000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-9799066781497894959561273987925399426542529817187121239971710751625457586271216231558942478757967123851770011556543893543561048321367247270854926048190879635977 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 25105211498148208512587103340245803478048154660164677406305812995527512440755516017836553790231949214229933419854593691300597775825116101749983323062234502922240) * (2394219541373082019098959287666874263577285257355182400351125049164534801555205919059424761794276162550919858918628090982494142134200678038595516496871424000000000000000000000 : Int) = (725034693317857400257625689157250107634641480484159257098074595731721156746490971509932164397942003146853797793833329296613521704680266214608794711074286811036889008757505607 : Int) * 25105211498148208512587103340245803478048154660164677406305812995527512440755516017836553790231949214229933419854593691300597775825116101749983323062234502922240 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G011082P03LogY * q11EdgeS005G011082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G011082P03LogY) * q11EdgeS005G011082P03LogP6) / ((1 : Rat) - (q11EdgeS005G011082P03LogY ^ 2))))) + ((q11EdgeS005G011082P03LogUp - q11EdgeS005G011082P03LogDown) / q11EdgeS005G011082P03LogDown)) + ((q11EdgeS005G011082P03LogK : Rat) * L2.hi)) = N3.frac (725034693317857400257625689157250107634641480484159257098074595731721156746490971509932164397942003146853797793833329296613521704680266214608794711074286811036889008757505607) (2394219541373082019098959287666874263577285257355182400351125049164534801555205919059424761794276162550919858918628090982494142134200678038595516496871424000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (7182658624119246057296877863000622790731855772065547201053375147493604404665617757178274285382828487652759576755884272947482426402602034115786549490614272000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (332961976348 : Int) * 7182658624119246057296877863000622790731855772065547201053375147493604404665617757178274285382828487652759576755884272947482426402602034115786549490614272000000000000000000000 ≤ (2175104064849542115912545512945013850285355183809780386093685089837151075062491463193650031050954490015781604617271651892389406842309800379223982227285195527808624068090496299 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (2175104064849542115912545512945013850285355183809780386093685089837151075062491463193650031050954490015781604617271651892389406842309800379223982227285195527808624068090496299 : Int) * 1099511627776 < ((332961976348 : Int)+1) * 7182658624119246057296877863000622790731855772065547201053375147493604404665617757178274285382828487652759576755884272947482426402602034115786549490614272000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G011082P03LogY * q11EdgeS005G011082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G011082P03LogY) * q11EdgeS005G011082P03LogP6) / ((1 : Rat) - (q11EdgeS005G011082P03LogY ^ 2))))) + ((q11EdgeS005G011082P03LogK : Rat) * L2.lo))) = N3.frac (332961976348) 1099511627776 := root129_rdn_cert (332961976348 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2394219541373082019098959287666874263577285257355182400351125049164534801555205919059424761794276162550919858918628090982494142134200678038595516496871424000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((332961978661 : Int)-1) * 2394219541373082019098959287666874263577285257355182400351125049164534801555205919059424761794276162550919858918628090982494142134200678038595516496871424000000000000000000000 < (725034693317857400257625689157250107634641480484159257098074595731721156746490971509932164397942003146853797793833329296613521704680266214608794711074286811036889008757505607 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (725034693317857400257625689157250107634641480484159257098074595731721156746490971509932164397942003146853797793833329296613521704680266214608794711074286811036889008757505607 : Int) * 1099511627776 ≤ (332961978661 : Int) * 2394219541373082019098959287666874263577285257355182400351125049164534801555205919059424761794276162550919858918628090982494142134200678038595516496871424000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G011082P03LogY * q11EdgeS005G011082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G011082P03LogY) * q11EdgeS005G011082P03LogP6) / ((1 : Rat) - (q11EdgeS005G011082P03LogY ^ 2))))) + ((q11EdgeS005G011082P03LogUp - q11EdgeS005G011082P03LogDown) / q11EdgeS005G011082P03LogDown)) + ((q11EdgeS005G011082P03LogK : Rat) * L2.hi))) = N3.frac (332961978661) 1099511627776 := root129_rup_cert (332961978661 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G011082P03LogPositive.lo = N3.frac (83240494087) (274877906944) := by simp only [q11EdgeS005G011082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G011082P03LogPositive.hi = N3.frac (332961978661) (1099511627776) := by simp only [q11EdgeS005G011082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (332961976348 : Int) * 274877906944 = (83240494087 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G011082P03LogY * q11EdgeS005G011082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G011082P03LogY) * q11EdgeS005G011082P03LogP6) / ((1 : Rat) - (q11EdgeS005G011082P03LogY ^ 2))))) + ((q11EdgeS005G011082P03LogK : Rat) * L2.lo))) = q11EdgeS005G011082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (332961978661 : Int) * 1099511627776 = (332961978661 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G011082P03LogY * q11EdgeS005G011082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G011082P03LogY) * q11EdgeS005G011082P03LogP6) / ((1 : Rat) - (q11EdgeS005G011082P03LogY ^ 2))))) + ((q11EdgeS005G011082P03LogUp - q11EdgeS005G011082P03LogDown) / q11EdgeS005G011082P03LogDown)) + ((q11EdgeS005G011082P03LogK : Rat) * L2.hi))) = q11EdgeS005G011082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G011082P03LogValue : QI := ⟨((83240494087 : Rat) / 274877906944), ((332961978661 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G011082P03LogValue_exact : logI q11EdgeS005G011082P03LogArgument = q11EdgeS005G011082P03LogValue := by
  refine q11LogI082_exact q11EdgeS005G011082P03LogArgument q11EdgeS005G011082P03LogK q11EdgeS005G011082P03LogPositive q11EdgeS005G011082P03LogValue q11EdgeS005G011082P03LogK_exact q11EdgeS005G011082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G011082P03LogArgument = N3.frac (48084734504158840330479753634270311185761) (35521480656722189913487082995310626562500) := by simp only [q11EdgeS005G011082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (35521480656722189913487082995310626562500 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 35521480656722189913487082995310626562500 < (48084734504158840330479753634270311185761 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G011082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G011082P03LogPositive.lo = N3.frac (83240494087) (274877906944) := by simp only [q11EdgeS005G011082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G011082P03LogPositive.hi = N3.frac (332961978661) (1099511627776) := by simp only [q11EdgeS005G011082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G011082P03LogValue.lo = N3.frac (83240494087) (274877906944) := by simp only [q11EdgeS005G011082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G011082P03LogValue.hi = N3.frac (332961978661) (1099511627776) := by simp only [q11EdgeS005G011082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (83240494087 : Int) * 274877906944 = (83240494087 : Int) * 274877906944 := by decide +kernel
  have hBridge16 : q11EdgeS005G011082P03LogPositive.lo = q11EdgeS005G011082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (332961978661 : Int) * 1099511627776 = (332961978661 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G011082P03LogPositive.hi = q11EdgeS005G011082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G011082P03AtanMagnitude : Rat := ((53631320961740500431 : Rat) / 212622707903125000000)
def q11EdgeS005G011082P03AtanReduced : Rat := ((53631320961740500431 : Rat) / 212622707903125000000)
def q11EdgeS005G011082P03AtanRatio : Rat := ((1902575943837001724 : Rat) / 904122152574240500431)
def q11EdgeS005G011082P03AtanDown : Rat := ((1156870433 : Rat) / 549755813888)
def q11EdgeS005G011082P03AtanUp : Rat := ((2313740867 : Rat) / 1099511627776)
def q11EdgeS005G011082P03AtanIndex : Nat := 1
theorem q11EdgeS005G011082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G011082P03AtanArgument = q11EdgeS005G011082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS005G011082P03AtanArgument = N3.frac (53631320961740500431) (212622707903125000000) := by simp only [q11EdgeS005G011082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (212622707903125000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 212622707903125000000 ≤ (53631320961740500431 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G011082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G011082P03AtanMagnitude = N3.frac (53631320961740500431) (212622707903125000000) := by simp only [q11EdgeS005G011082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (212622707903125000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (212622707903125000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (53631320961740500431 : Int) * 212622707903125000000 = (53631320961740500431 : Int) * 212622707903125000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G011082P03AtanArgument = q11EdgeS005G011082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G011082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS005G011082P03AtanMagnitude = q11EdgeS005G011082P03AtanReduced := by
  have hBridge1 : q11EdgeS005G011082P03AtanMagnitude = N3.frac (53631320961740500431) (212622707903125000000) := by simp only [q11EdgeS005G011082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (212622707903125000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (53631320961740500431 : Int) * 1 ≤ (1 : Int) * 212622707903125000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G011082P03AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G011082P03AtanReduced = N3.frac (53631320961740500431) (212622707903125000000) := by simp only [q11EdgeS005G011082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (212622707903125000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (212622707903125000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (53631320961740500431 : Int) * 212622707903125000000 = (53631320961740500431 : Int) * 212622707903125000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G011082P03AtanMagnitude = q11EdgeS005G011082P03AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G011082P03AtanIndex_exact : atIdx q11EdgeS005G011082P03AtanReduced = q11EdgeS005G011082P03AtanIndex := by
  have hBridge1 : q11EdgeS005G011082P03AtanReduced = N3.frac (53631320961740500431) (212622707903125000000) := by simp only [q11EdgeS005G011082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (212622707903125000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 212622707903125000000 ≤ (53631320961740500431 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G011082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (212622707903125000000 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (53631320961740500431 : Int) * 8 < (3 : Int) * 212622707903125000000 := by decide +kernel
  have hBridge25 : q11EdgeS005G011082P03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G011082P03AtanIndex]
theorem q11EdgeS005G011082P03AtanRatio_exact : (q11EdgeS005G011082P03AtanReduced - (q11EdgeS005G011082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS005G011082P03AtanReduced * ((q11EdgeS005G011082P03AtanIndex : Rat) / 4)) = q11EdgeS005G011082P03AtanRatio := by
  have hBridge1 : q11EdgeS005G011082P03AtanReduced = N3.frac (53631320961740500431) (212622707903125000000) := by simp only [q11EdgeS005G011082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G011082P03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G011082P03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G011082P03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G011082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (212622707903125000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (212622707903125000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((53631320961740500431 : Int) * 4 - (1 : Int) * 212622707903125000000) * (212622707903125000000 : Int) = (475643985959250431 : Int) * 212622707903125000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G011082P03AtanReduced - ((q11EdgeS005G011082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (475643985959250431) (212622707903125000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (212622707903125000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (53631320961740500431 : Int) * (1 : Int) * (850490831612500000000 : Int) = (53631320961740500431 : Int) * 212622707903125000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G011082P03AtanReduced * ((q11EdgeS005G011082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (53631320961740500431) (850490831612500000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 850490831612500000000 + (53631320961740500431 : Int) * 1) * (850490831612500000000 : Int) = (904122152574240500431 : Int) * 1 * 850490831612500000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G011082P03AtanReduced * ((q11EdgeS005G011082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (904122152574240500431) (850490831612500000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (212622707903125000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (904122152574240500431 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (904122152574240500431 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (475643985959250431 : Int) * 850490831612500000000 * (904122152574240500431 : Int) = (1902575943837001724 : Int) * 212622707903125000000 * (904122152574240500431 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G011082P03AtanReduced - ((q11EdgeS005G011082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G011082P03AtanReduced * ((q11EdgeS005G011082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1902575943837001724) (904122152574240500431) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G011082P03AtanRatio = N3.frac (1902575943837001724) (904122152574240500431) := by simp only [q11EdgeS005G011082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (904122152574240500431 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (904122152574240500431 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (1902575943837001724 : Int) * 904122152574240500431 = (1902575943837001724 : Int) * 904122152574240500431 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G011082P03AtanReduced - ((q11EdgeS005G011082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G011082P03AtanReduced * ((q11EdgeS005G011082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G011082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G011082P03AtanDown_exact : rdn q11EdgeS005G011082P03AtanRatio = q11EdgeS005G011082P03AtanDown := by
  have hBridge1 : q11EdgeS005G011082P03AtanRatio = N3.frac (1902575943837001724) (904122152574240500431) := by simp only [q11EdgeS005G011082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (904122152574240500431 : Nat) := by decide +kernel
  have hInt3 : (2313740866 : Int) * 904122152574240500431 ≤ (1902575943837001724 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (1902575943837001724 : Int) * 1099511627776 < ((2313740866 : Int)+1) * 904122152574240500431 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G011082P03AtanRatio) = N3.frac (2313740866) 1099511627776 := root129_rdn_cert (2313740866 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G011082P03AtanDown = N3.frac (1156870433) (549755813888) := by simp only [q11EdgeS005G011082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (2313740866 : Int) * 549755813888 = (1156870433 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G011082P03AtanRatio) = q11EdgeS005G011082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G011082P03AtanUp_exact : rup q11EdgeS005G011082P03AtanRatio = q11EdgeS005G011082P03AtanUp := by
  have hBridge1 : q11EdgeS005G011082P03AtanRatio = N3.frac (1902575943837001724) (904122152574240500431) := by simp only [q11EdgeS005G011082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (904122152574240500431 : Nat) := by decide +kernel
  have hInt3 : ((2313740867 : Int)-1) * 904122152574240500431 < (1902575943837001724 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (1902575943837001724 : Int) * 1099511627776 ≤ (2313740867 : Int) * 904122152574240500431 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G011082P03AtanRatio) = N3.frac (2313740867) 1099511627776 := root129_rup_cert (2313740867 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G011082P03AtanUp = N3.frac (2313740867) (1099511627776) := by simp only [q11EdgeS005G011082P03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (2313740867 : Int) * 1099511627776 = (2313740867 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G011082P03AtanRatio) = q11EdgeS005G011082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G011082P03AtanH0 : Rat := ((8737775996511936442227910434360734145709160600597792120748398560972464301227875916241609347995907260552338118698439789317 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS005G011082P03AtanH1 : Rat := ((9636947154986048215963037234510094774387427350893630441964113498324926704157961923420072669897787 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS005G011082P03AtanH2 : Rat := ((19131580359775929505216112473161959686170646312426631112208041450141564037 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS005G011082P03AtanH3 : Rat := ((9043010235273441999470447551583935156736765445055 : Rat) / (693 * 2 ^ 156))
def q11EdgeS005G011082P03AtanH4 : Rat := ((3324533958797441483974583 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G011082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G011082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G011082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G011082P03AtanP1 : Rat := ((1338349198749607489 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G011082P03AtanP2 : Rat := ((1791178577793716367997799031564885121 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G011082P03AtanP3 : Rat := ((2397222414407681786599866086253070776230468234126271169 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G011082P03AtanP4 : Rat := ((3208320697547120438773797689808355563057706427416773428039330701927184641 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G011082P03AtanP5 : Rat := ((4293853434893970428437345652859070166768362129695552406319197243255509499392512257579376449 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G011082P03AtanP6 : Rat := ((5746675304138595229399732101853895833384916966637657727848043136283663225605834928391796030665035500120626561 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G011082P03AtanH6_exact : hsum (-q11EdgeS005G011082P03AtanDown ^ 2) 6 0 = q11EdgeS005G011082P03AtanH6 := by
  have hBridge1 : q11EdgeS005G011082P03AtanDown = N3.frac (1156870433) (549755813888) := by simp only [q11EdgeS005G011082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1156870433 : Int) * (1156870433 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1338349198749607489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G011082P03AtanDown * q11EdgeS005G011082P03AtanDown) = N3.frac (1338349198749607489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P03AtanDown ^ 2) = (q11EdgeS005G011082P03AtanDown * q11EdgeS005G011082P03AtanDown) := pow_two q11EdgeS005G011082P03AtanDown
  have hBridge8 : (q11EdgeS005G011082P03AtanDown ^ 2) = N3.frac (1338349198749607489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082P03AtanDown ^ 2)) = N3.frac (-1338349198749607489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1338349198749607489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082P03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G011082P03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G011082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G011082P03AtanH5_exact : hsum (-q11EdgeS005G011082P03AtanDown ^ 2) 5 1 = q11EdgeS005G011082P03AtanH5 := by
  have hBridge1 : q11EdgeS005G011082P03AtanDown = N3.frac (1156870433) (549755813888) := by simp only [q11EdgeS005G011082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1156870433 : Int) * (1156870433 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1338349198749607489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G011082P03AtanDown * q11EdgeS005G011082P03AtanDown) = N3.frac (1338349198749607489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P03AtanDown ^ 2) = (q11EdgeS005G011082P03AtanDown * q11EdgeS005G011082P03AtanDown) := pow_two q11EdgeS005G011082P03AtanDown
  have hBridge8 : (q11EdgeS005G011082P03AtanDown ^ 2) = N3.frac (1338349198749607489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082P03AtanDown ^ 2)) = N3.frac (-1338349198749607489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1338349198749607489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082P03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G011082P03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G011082P03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G011082P03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-1338349198749607489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G011082P03AtanDown ^ 2)) * q11EdgeS005G011082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G011082P03AtanDown ^ 2)) * q11EdgeS005G011082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G011082P03AtanDown ^ 2)) * q11EdgeS005G011082P03AtanH6)) = q11EdgeS005G011082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G011082P03AtanDown ^ 2) 5 0 q11EdgeS005G011082P03AtanH6 q11EdgeS005G011082P03AtanH5 q11EdgeS005G011082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5c15489fc1374818 : q11EdgeS005G011082P03AtanH4 = N3.frac (3324533958797441483974583) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G011082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P03AtanH4_exact : hsum (-q11EdgeS005G011082P03AtanDown ^ 2) 4 2 = q11EdgeS005G011082P03AtanH4 := by
  have hBridge1 : q11EdgeS005G011082P03AtanDown = N3.frac (1156870433) (549755813888) := by simp only [q11EdgeS005G011082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1156870433 : Int) * (1156870433 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1338349198749607489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G011082P03AtanDown * q11EdgeS005G011082P03AtanDown) = N3.frac (1338349198749607489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P03AtanDown ^ 2) = (q11EdgeS005G011082P03AtanDown * q11EdgeS005G011082P03AtanDown) := pow_two q11EdgeS005G011082P03AtanDown
  have hBridge8 : (q11EdgeS005G011082P03AtanDown ^ 2) = N3.frac (1338349198749607489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082P03AtanDown ^ 2)) = N3.frac (-1338349198749607489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1338349198749607489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082P03AtanH4 = N3.frac (3324533958797441483974583) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5c15489fc1374818
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G011082P03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G011082P03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1338349198749607489 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1338349198749607489 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G011082P03AtanDown ^ 2)) * q11EdgeS005G011082P03AtanH5) = N3.frac (-1338349198749607489) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1338349198749607489 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324533958797441483974583 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G011082P03AtanDown ^ 2)) * q11EdgeS005G011082P03AtanH5)) = N3.frac (3324533958797441483974583) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324533958797441483974583 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324533958797441483974583 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G011082P03AtanDown ^ 2)) * q11EdgeS005G011082P03AtanH5)) = q11EdgeS005G011082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G011082P03AtanDown ^ 2) 4 1 q11EdgeS005G011082P03AtanH5 q11EdgeS005G011082P03AtanH4 q11EdgeS005G011082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b559f35cfb5d121e : q11EdgeS005G011082P03AtanH3 = N3.frac (9043010235273441999470447551583935156736765445055) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G011082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P03AtanH3_exact : hsum (-q11EdgeS005G011082P03AtanDown ^ 2) 3 3 = q11EdgeS005G011082P03AtanH3 := by
  have hBridge1 : q11EdgeS005G011082P03AtanDown = N3.frac (1156870433) (549755813888) := by simp only [q11EdgeS005G011082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1156870433 : Int) * (1156870433 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1338349198749607489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G011082P03AtanDown * q11EdgeS005G011082P03AtanDown) = N3.frac (1338349198749607489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P03AtanDown ^ 2) = (q11EdgeS005G011082P03AtanDown * q11EdgeS005G011082P03AtanDown) := pow_two q11EdgeS005G011082P03AtanDown
  have hBridge8 : (q11EdgeS005G011082P03AtanDown ^ 2) = N3.frac (1338349198749607489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082P03AtanDown ^ 2)) = N3.frac (-1338349198749607489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1338349198749607489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082P03AtanH3 = N3.frac (9043010235273441999470447551583935156736765445055) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b559f35cfb5d121e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G011082P03AtanH4 = N3.frac (3324533958797441483974583) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5c15489fc1374818
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1338349198749607489 : Int) * (3324533958797441483974583 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-4449387359972416407478692580861054902452087 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G011082P03AtanDown ^ 2)) * q11EdgeS005G011082P03AtanH4) = N3.frac (-4449387359972416407478692580861054902452087) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-4449387359972416407478692580861054902452087 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9043010235273441999470447551583935156736765445055 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G011082P03AtanDown ^ 2)) * q11EdgeS005G011082P03AtanH4)) = N3.frac (9043010235273441999470447551583935156736765445055) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9043010235273441999470447551583935156736765445055 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9043010235273441999470447551583935156736765445055 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G011082P03AtanDown ^ 2)) * q11EdgeS005G011082P03AtanH4)) = q11EdgeS005G011082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G011082P03AtanDown ^ 2) 3 2 q11EdgeS005G011082P03AtanH4 q11EdgeS005G011082P03AtanH3 q11EdgeS005G011082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_403687f2bad0e51e : q11EdgeS005G011082P03AtanH2 = N3.frac (19131580359775929505216112473161959686170646312426631112208041450141564037) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G011082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P03AtanH2_exact : hsum (-q11EdgeS005G011082P03AtanDown ^ 2) 2 4 = q11EdgeS005G011082P03AtanH2 := by
  have hBridge1 : q11EdgeS005G011082P03AtanDown = N3.frac (1156870433) (549755813888) := by simp only [q11EdgeS005G011082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1156870433 : Int) * (1156870433 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1338349198749607489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G011082P03AtanDown * q11EdgeS005G011082P03AtanDown) = N3.frac (1338349198749607489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P03AtanDown ^ 2) = (q11EdgeS005G011082P03AtanDown * q11EdgeS005G011082P03AtanDown) := pow_two q11EdgeS005G011082P03AtanDown
  have hBridge8 : (q11EdgeS005G011082P03AtanDown ^ 2) = N3.frac (1338349198749607489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082P03AtanDown ^ 2)) = N3.frac (-1338349198749607489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1338349198749607489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082P03AtanH2 = N3.frac (19131580359775929505216112473161959686170646312426631112208041450141564037) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_403687f2bad0e51e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G011082P03AtanH3 = N3.frac (9043010235273441999470447551583935156736765445055) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b559f35cfb5d121e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1338349198749607489 : Int) * (9043010235273441999470447551583935156736765445055 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-12102705502662710606155413990973604765551685936083740495139646016895 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G011082P03AtanDown ^ 2)) * q11EdgeS005G011082P03AtanH3) = N3.frac (-12102705502662710606155413990973604765551685936083740495139646016895) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-12102705502662710606155413990973604765551685936083740495139646016895 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19131580359775929505216112473161959686170646312426631112208041450141564037 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G011082P03AtanDown ^ 2)) * q11EdgeS005G011082P03AtanH3)) = N3.frac (19131580359775929505216112473161959686170646312426631112208041450141564037) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19131580359775929505216112473161959686170646312426631112208041450141564037 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19131580359775929505216112473161959686170646312426631112208041450141564037 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G011082P03AtanDown ^ 2)) * q11EdgeS005G011082P03AtanH3)) = q11EdgeS005G011082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G011082P03AtanDown ^ 2) 2 3 q11EdgeS005G011082P03AtanH3 q11EdgeS005G011082P03AtanH2 q11EdgeS005G011082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_58638637579a2ca6 : q11EdgeS005G011082P03AtanH1 = N3.frac (9636947154986048215963037234510094774387427350893630441964113498324926704157961923420072669897787) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G011082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P03AtanH1_exact : hsum (-q11EdgeS005G011082P03AtanDown ^ 2) 1 5 = q11EdgeS005G011082P03AtanH1 := by
  have hBridge1 : q11EdgeS005G011082P03AtanDown = N3.frac (1156870433) (549755813888) := by simp only [q11EdgeS005G011082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1156870433 : Int) * (1156870433 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1338349198749607489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G011082P03AtanDown * q11EdgeS005G011082P03AtanDown) = N3.frac (1338349198749607489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P03AtanDown ^ 2) = (q11EdgeS005G011082P03AtanDown * q11EdgeS005G011082P03AtanDown) := pow_two q11EdgeS005G011082P03AtanDown
  have hBridge8 : (q11EdgeS005G011082P03AtanDown ^ 2) = N3.frac (1338349198749607489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082P03AtanDown ^ 2)) = N3.frac (-1338349198749607489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1338349198749607489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082P03AtanH1 = N3.frac (9636947154986048215963037234510094774387427350893630441964113498324926704157961923420072669897787) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_58638637579a2ca6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G011082P03AtanH2 = N3.frac (19131580359775929505216112473161959686170646312426631112208041450141564037) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_403687f2bad0e51e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1338349198749607489 : Int) * (19131580359775929505216112473161959686170646312426631112208041450141564037 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-25604735245319842627103872064180167743443332674047445390630716728699266412433128838308273093 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G011082P03AtanDown ^ 2)) * q11EdgeS005G011082P03AtanH2) = N3.frac (-25604735245319842627103872064180167743443332674047445390630716728699266412433128838308273093) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-25604735245319842627103872064180167743443332674047445390630716728699266412433128838308273093 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9636947154986048215963037234510094774387427350893630441964113498324926704157961923420072669897787 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G011082P03AtanDown ^ 2)) * q11EdgeS005G011082P03AtanH2)) = N3.frac (9636947154986048215963037234510094774387427350893630441964113498324926704157961923420072669897787) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9636947154986048215963037234510094774387427350893630441964113498324926704157961923420072669897787 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9636947154986048215963037234510094774387427350893630441964113498324926704157961923420072669897787 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G011082P03AtanDown ^ 2)) * q11EdgeS005G011082P03AtanH2)) = q11EdgeS005G011082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G011082P03AtanDown ^ 2) 1 4 q11EdgeS005G011082P03AtanH2 q11EdgeS005G011082P03AtanH1 q11EdgeS005G011082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a51dda107f90ea6f : q11EdgeS005G011082P03AtanH0 = N3.frac (8737775996511936442227910434360734145709160600597792120748398560972464301227875916241609347995907260552338118698439789317) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G011082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P03AtanH0_exact : hsum (-q11EdgeS005G011082P03AtanDown ^ 2) 0 6 = q11EdgeS005G011082P03AtanH0 := by
  have hBridge1 : q11EdgeS005G011082P03AtanDown = N3.frac (1156870433) (549755813888) := by simp only [q11EdgeS005G011082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1156870433 : Int) * (1156870433 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1338349198749607489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G011082P03AtanDown * q11EdgeS005G011082P03AtanDown) = N3.frac (1338349198749607489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P03AtanDown ^ 2) = (q11EdgeS005G011082P03AtanDown * q11EdgeS005G011082P03AtanDown) := pow_two q11EdgeS005G011082P03AtanDown
  have hBridge8 : (q11EdgeS005G011082P03AtanDown ^ 2) = N3.frac (1338349198749607489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082P03AtanDown ^ 2)) = N3.frac (-1338349198749607489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1338349198749607489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082P03AtanH0 = N3.frac (8737775996511936442227910434360734145709160600597792120748398560972464301227875916241609347995907260552338118698439789317) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a51dda107f90ea6f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G011082P03AtanH1 = N3.frac (9636947154986048215963037234510094774387427350893630441964113498324926704157961923420072669897787) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_58638637579a2ca6
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1338349198749607489 : Int) * (9636947154986048215963037234510094774387427350893630441964113498324926704157961923420072669897787 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-12897600503267887089498247113651705322380020625332335814984353066958819345508945618336687371631952939704431999726843 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G011082P03AtanDown ^ 2)) * q11EdgeS005G011082P03AtanH1) = N3.frac (-12897600503267887089498247113651705322380020625332335814984353066958819345508945618336687371631952939704431999726843) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-12897600503267887089498247113651705322380020625332335814984353066958819345508945618336687371631952939704431999726843 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8737775996511936442227910434360734145709160600597792120748398560972464301227875916241609347995907260552338118698439789317 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G011082P03AtanDown ^ 2)) * q11EdgeS005G011082P03AtanH1)) = N3.frac (8737775996511936442227910434360734145709160600597792120748398560972464301227875916241609347995907260552338118698439789317) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8737775996511936442227910434360734145709160600597792120748398560972464301227875916241609347995907260552338118698439789317 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8737775996511936442227910434360734145709160600597792120748398560972464301227875916241609347995907260552338118698439789317 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G011082P03AtanDown ^ 2)) * q11EdgeS005G011082P03AtanH1)) = q11EdgeS005G011082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G011082P03AtanDown ^ 2) 0 5 q11EdgeS005G011082P03AtanH1 q11EdgeS005G011082P03AtanH0 q11EdgeS005G011082P03AtanH1_exact hBridge33
theorem q11EdgeS005G011082P03AtanP0_exact : (q11EdgeS005G011082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G011082P03AtanP0 := by
  have hBridge1 : q11EdgeS005G011082P03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G011082P03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G011082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_991a843a7ba16640 : q11EdgeS005G011082P03AtanP1 = N3.frac (1338349198749607489) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G011082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P03AtanP1_exact : (q11EdgeS005G011082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G011082P03AtanP1 := by
  have hBridge1 : q11EdgeS005G011082P03AtanP1 = N3.frac (1338349198749607489) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_991a843a7ba16640
  have hBridge2 : q11EdgeS005G011082P03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G011082P03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082P03AtanDown = N3.frac (1156870433) (549755813888) := by simp only [q11EdgeS005G011082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1156870433 : Int) * (1156870433 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1338349198749607489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G011082P03AtanDown * q11EdgeS005G011082P03AtanDown) = N3.frac (1338349198749607489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P03AtanDown ^ 2) = (q11EdgeS005G011082P03AtanDown * q11EdgeS005G011082P03AtanDown) := pow_two q11EdgeS005G011082P03AtanDown
  have hBridge10 : (q11EdgeS005G011082P03AtanDown ^ 2) = N3.frac (1338349198749607489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1338349198749607489 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1338349198749607489 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G011082P03AtanP0 * (q11EdgeS005G011082P03AtanDown ^ 2)) = N3.frac (1338349198749607489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1338349198749607489 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1338349198749607489 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G011082P03AtanP0 * (q11EdgeS005G011082P03AtanDown ^ 2)) = q11EdgeS005G011082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P03AtanDown ^ 2) 0 q11EdgeS005G011082P03AtanP0 q11EdgeS005G011082P03AtanP1 q11EdgeS005G011082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5be131bf3f166887 : q11EdgeS005G011082P03AtanP2 = N3.frac (1791178577793716367997799031564885121) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G011082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P03AtanP2_exact : (q11EdgeS005G011082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G011082P03AtanP2 := by
  have hBridge1 : q11EdgeS005G011082P03AtanP2 = N3.frac (1791178577793716367997799031564885121) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5be131bf3f166887
  have hBridge2 : q11EdgeS005G011082P03AtanP1 = N3.frac (1338349198749607489) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_991a843a7ba16640
  have hBridge3 : q11EdgeS005G011082P03AtanDown = N3.frac (1156870433) (549755813888) := by simp only [q11EdgeS005G011082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1156870433 : Int) * (1156870433 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1338349198749607489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G011082P03AtanDown * q11EdgeS005G011082P03AtanDown) = N3.frac (1338349198749607489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P03AtanDown ^ 2) = (q11EdgeS005G011082P03AtanDown * q11EdgeS005G011082P03AtanDown) := pow_two q11EdgeS005G011082P03AtanDown
  have hBridge10 : (q11EdgeS005G011082P03AtanDown ^ 2) = N3.frac (1338349198749607489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1338349198749607489 : Int) * (1338349198749607489 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (1791178577793716367997799031564885121 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G011082P03AtanP1 * (q11EdgeS005G011082P03AtanDown ^ 2)) = N3.frac (1791178577793716367997799031564885121) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1791178577793716367997799031564885121 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (1791178577793716367997799031564885121 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G011082P03AtanP1 * (q11EdgeS005G011082P03AtanDown ^ 2)) = q11EdgeS005G011082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P03AtanDown ^ 2) 1 q11EdgeS005G011082P03AtanP1 q11EdgeS005G011082P03AtanP2 q11EdgeS005G011082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_68020f52c40ffc3a : q11EdgeS005G011082P03AtanP3 = N3.frac (2397222414407681786599866086253070776230468234126271169) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G011082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P03AtanP3_exact : (q11EdgeS005G011082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G011082P03AtanP3 := by
  have hBridge1 : q11EdgeS005G011082P03AtanP3 = N3.frac (2397222414407681786599866086253070776230468234126271169) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_68020f52c40ffc3a
  have hBridge2 : q11EdgeS005G011082P03AtanP2 = N3.frac (1791178577793716367997799031564885121) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5be131bf3f166887
  have hBridge3 : q11EdgeS005G011082P03AtanDown = N3.frac (1156870433) (549755813888) := by simp only [q11EdgeS005G011082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1156870433 : Int) * (1156870433 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1338349198749607489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G011082P03AtanDown * q11EdgeS005G011082P03AtanDown) = N3.frac (1338349198749607489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P03AtanDown ^ 2) = (q11EdgeS005G011082P03AtanDown * q11EdgeS005G011082P03AtanDown) := pow_two q11EdgeS005G011082P03AtanDown
  have hBridge10 : (q11EdgeS005G011082P03AtanDown ^ 2) = N3.frac (1338349198749607489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1791178577793716367997799031564885121 : Int) * (1338349198749607489 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (2397222414407681786599866086253070776230468234126271169 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G011082P03AtanP2 * (q11EdgeS005G011082P03AtanDown ^ 2)) = N3.frac (2397222414407681786599866086253070776230468234126271169) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2397222414407681786599866086253070776230468234126271169 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (2397222414407681786599866086253070776230468234126271169 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G011082P03AtanP2 * (q11EdgeS005G011082P03AtanDown ^ 2)) = q11EdgeS005G011082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P03AtanDown ^ 2) 2 q11EdgeS005G011082P03AtanP2 q11EdgeS005G011082P03AtanP3 q11EdgeS005G011082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_315f1f7f665bba45 : q11EdgeS005G011082P03AtanP4 = N3.frac (3208320697547120438773797689808355563057706427416773428039330701927184641) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G011082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P03AtanP4_exact : (q11EdgeS005G011082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G011082P03AtanP4 := by
  have hBridge1 : q11EdgeS005G011082P03AtanP4 = N3.frac (3208320697547120438773797689808355563057706427416773428039330701927184641) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_315f1f7f665bba45
  have hBridge2 : q11EdgeS005G011082P03AtanP3 = N3.frac (2397222414407681786599866086253070776230468234126271169) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_68020f52c40ffc3a
  have hBridge3 : q11EdgeS005G011082P03AtanDown = N3.frac (1156870433) (549755813888) := by simp only [q11EdgeS005G011082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1156870433 : Int) * (1156870433 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1338349198749607489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G011082P03AtanDown * q11EdgeS005G011082P03AtanDown) = N3.frac (1338349198749607489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P03AtanDown ^ 2) = (q11EdgeS005G011082P03AtanDown * q11EdgeS005G011082P03AtanDown) := pow_two q11EdgeS005G011082P03AtanDown
  have hBridge10 : (q11EdgeS005G011082P03AtanDown ^ 2) = N3.frac (1338349198749607489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2397222414407681786599866086253070776230468234126271169 : Int) * (1338349198749607489 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (3208320697547120438773797689808355563057706427416773428039330701927184641 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G011082P03AtanP3 * (q11EdgeS005G011082P03AtanDown ^ 2)) = N3.frac (3208320697547120438773797689808355563057706427416773428039330701927184641) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3208320697547120438773797689808355563057706427416773428039330701927184641 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (3208320697547120438773797689808355563057706427416773428039330701927184641 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G011082P03AtanP3 * (q11EdgeS005G011082P03AtanDown ^ 2)) = q11EdgeS005G011082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P03AtanDown ^ 2) 3 q11EdgeS005G011082P03AtanP3 q11EdgeS005G011082P03AtanP4 q11EdgeS005G011082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1d347942d805d19a : q11EdgeS005G011082P03AtanP5 = N3.frac (4293853434893970428437345652859070166768362129695552406319197243255509499392512257579376449) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G011082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P03AtanP5_exact : (q11EdgeS005G011082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G011082P03AtanP5 := by
  have hBridge1 : q11EdgeS005G011082P03AtanP5 = N3.frac (4293853434893970428437345652859070166768362129695552406319197243255509499392512257579376449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1d347942d805d19a
  have hBridge2 : q11EdgeS005G011082P03AtanP4 = N3.frac (3208320697547120438773797689808355563057706427416773428039330701927184641) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_315f1f7f665bba45
  have hBridge3 : q11EdgeS005G011082P03AtanDown = N3.frac (1156870433) (549755813888) := by simp only [q11EdgeS005G011082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1156870433 : Int) * (1156870433 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1338349198749607489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G011082P03AtanDown * q11EdgeS005G011082P03AtanDown) = N3.frac (1338349198749607489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P03AtanDown ^ 2) = (q11EdgeS005G011082P03AtanDown * q11EdgeS005G011082P03AtanDown) := pow_two q11EdgeS005G011082P03AtanDown
  have hBridge10 : (q11EdgeS005G011082P03AtanDown ^ 2) = N3.frac (1338349198749607489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3208320697547120438773797689808355563057706427416773428039330701927184641 : Int) * (1338349198749607489 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (4293853434893970428437345652859070166768362129695552406319197243255509499392512257579376449 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G011082P03AtanP4 * (q11EdgeS005G011082P03AtanDown ^ 2)) = N3.frac (4293853434893970428437345652859070166768362129695552406319197243255509499392512257579376449) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4293853434893970428437345652859070166768362129695552406319197243255509499392512257579376449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (4293853434893970428437345652859070166768362129695552406319197243255509499392512257579376449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G011082P03AtanP4 * (q11EdgeS005G011082P03AtanDown ^ 2)) = q11EdgeS005G011082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P03AtanDown ^ 2) 4 q11EdgeS005G011082P03AtanP4 q11EdgeS005G011082P03AtanP5 q11EdgeS005G011082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_287a7c3310649843 : q11EdgeS005G011082P03AtanP6 = N3.frac (5746675304138595229399732101853895833384916966637657727848043136283663225605834928391796030665035500120626561) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G011082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P03AtanP6_exact : (q11EdgeS005G011082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G011082P03AtanP6 := by
  have hBridge1 : q11EdgeS005G011082P03AtanP6 = N3.frac (5746675304138595229399732101853895833384916966637657727848043136283663225605834928391796030665035500120626561) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_287a7c3310649843
  have hBridge2 : q11EdgeS005G011082P03AtanP5 = N3.frac (4293853434893970428437345652859070166768362129695552406319197243255509499392512257579376449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1d347942d805d19a
  have hBridge3 : q11EdgeS005G011082P03AtanDown = N3.frac (1156870433) (549755813888) := by simp only [q11EdgeS005G011082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1156870433 : Int) * (1156870433 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1338349198749607489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G011082P03AtanDown * q11EdgeS005G011082P03AtanDown) = N3.frac (1338349198749607489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P03AtanDown ^ 2) = (q11EdgeS005G011082P03AtanDown * q11EdgeS005G011082P03AtanDown) := pow_two q11EdgeS005G011082P03AtanDown
  have hBridge10 : (q11EdgeS005G011082P03AtanDown ^ 2) = N3.frac (1338349198749607489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4293853434893970428437345652859070166768362129695552406319197243255509499392512257579376449 : Int) * (1338349198749607489 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (5746675304138595229399732101853895833384916966637657727848043136283663225605834928391796030665035500120626561 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G011082P03AtanP5 * (q11EdgeS005G011082P03AtanDown ^ 2)) = N3.frac (5746675304138595229399732101853895833384916966637657727848043136283663225605834928391796030665035500120626561) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5746675304138595229399732101853895833384916966637657727848043136283663225605834928391796030665035500120626561 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (5746675304138595229399732101853895833384916966637657727848043136283663225605834928391796030665035500120626561 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G011082P03AtanP5 * (q11EdgeS005G011082P03AtanDown ^ 2)) = q11EdgeS005G011082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P03AtanDown ^ 2) 5 q11EdgeS005G011082P03AtanP5 q11EdgeS005G011082P03AtanP6 q11EdgeS005G011082P03AtanP5_exact hBridge19
def q11EdgeS005G011082P03AtanSeries : QI := ⟨((39716287202820159714844114590031167246625313353779612202974264867185054044188357698814809178099067176899009437736507546515393658848044746977736269196908247 : Rat) / (45045 * 2 ^ 507)), ((39716287219985584940550153416030242519541357733980373244991452655303208089848769814856362288923498918013894850017348416540521884838564131833573401773517097 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS005G011082P03AtanShifted : QI := ⟨((444730932103235256952508217045304437977755890684663919244311523396179155800512786195461318083886197488648873454451284915678174406474190006351248694266647331173342439627047 : Rat) / (4295825958251953125 * 2 ^ 507)), ((444730932104872279472902848248838143991417326921327943332006305641329214215628407399176593076518192161828729959591479920741586218468853330220958291928678235724115963193049 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G011082P03AtanPositive : QI := ⟨((444730932103235256952508217045304437977755890684663919244311523396179155800512786195461318083886197488648873454451284915678174406474190006351248694266647331173342439627047 : Rat) / (4295825958251953125 * 2 ^ 507)), ((444730932104872279472902848248838143991417326921327943332006305641329214215628407399176593076518192161828729959591479920741586218468853330220958291928678235724115963193049 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G011082P03AtanValue : QI := ⟨((271670626115 : Rat) / 1099511627776), ((271670626117 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_0e05a70e099767bb : q11EdgeS005G011082P03AtanSeries.lo = N3.frac (39716287202820159714844114590031167246625313353779612202974264867185054044188357698814809178099067176899009437736507546515393658848044746977736269196908247) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G011082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9112f53ab981cbf2 : q11EdgeS005G011082P03AtanSeries.hi = N3.frac (39716287219985584940550153416030242519541357733980373244991452655303208089848769814856362288923498918013894850017348416540521884838564131833573401773517097) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G011082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P03AtanSeries_exact : atser q11EdgeS005G011082P03AtanRatio = q11EdgeS005G011082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G011082P03AtanRatio q11EdgeS005G011082P03AtanDown q11EdgeS005G011082P03AtanUp q11EdgeS005G011082P03AtanH0 q11EdgeS005G011082P03AtanP6 q11EdgeS005G011082P03AtanSeries
    q11EdgeS005G011082P03AtanDown_exact q11EdgeS005G011082P03AtanUp_exact q11EdgeS005G011082P03AtanH0_exact q11EdgeS005G011082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G011082P03AtanDown = N3.frac (1156870433) (549755813888) := by simp only [q11EdgeS005G011082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G011082P03AtanUp = N3.frac (2313740867) (1099511627776) := by simp only [q11EdgeS005G011082P03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G011082P03AtanH0 = N3.frac (8737775996511936442227910434360734145709160600597792120748398560972464301227875916241609347995907260552338118698439789317) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a51dda107f90ea6f
  have hBridge7 : q11EdgeS005G011082P03AtanP6 = N3.frac (5746675304138595229399732101853895833384916966637657727848043136283663225605834928391796030665035500120626561) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_287a7c3310649843
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 549755813888 ≤ (1156870433 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G011082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (1156870433 : Int) * (8737775996511936442227910434360734145709160600597792120748398560972464301227875916241609347995907260552338118698439789317 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (10108474700541770401588682228884120589344441716080107829574188127288791677238535242892702339032872914743027218541069435491586564261 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G011082P03AtanDown * q11EdgeS005G011082P03AtanH0) = N3.frac (10108474700541770401588682228884120589344441716080107829574188127288791677238535242892702339032872914743027218541069435491586564261) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (1156870433 : Int) * (5746675304138595229399732101853895833384916966637657727848043136283663225605834928391796030665035500120626561 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (6648158747409223355047402406755716575504904746863153649721361821275159486632798940935141067643140896984920801855370913 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G011082P03AtanDown * q11EdgeS005G011082P03AtanP6) = N3.frac (6648158747409223355047402406755716575504904746863153649721361821275159486632798940935141067643140896984920801855370913) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (6648158747409223355047402406755716575504904746863153649721361821275159486632798940935141067643140896984920801855370913 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (6648158747409223355047402406755716575504904746863153649721361821275159486632798940935141067643140896984920801855370913 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G011082P03AtanDown * q11EdgeS005G011082P03AtanP6) / (13 : Rat)) = N3.frac (6648158747409223355047402406755716575504904746863153649721361821275159486632798940935141067643140896984920801855370913) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((10108474700541770401588682228884120589344441716080107829574188127288791677238535242892702339032872914743027218541069435491586564261 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (6648158747409223355047402406755716575504904746863153649721361821275159486632798940935141067643140896984920801855370913 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (39716287202820159714844114590031167246625313353779612202974264867185054044188357698814809178099067176899009437736507546515393658848044746977736269196908247 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G011082P03AtanDown * q11EdgeS005G011082P03AtanH0) - ((q11EdgeS005G011082P03AtanDown * q11EdgeS005G011082P03AtanP6) / (13 : Rat))) = N3.frac (39716287202820159714844114590031167246625313353779612202974264867185054044188357698814809178099067176899009437736507546515393658848044746977736269196908247) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((10108474700541770401588682228884120589344441716080107829574188127288791677238535242892702339032872914743027218541069435491586564261 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (6648158747409223355047402406755716575504904746863153649721361821275159486632798940935141067643140896984920801855370913 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (39716287202820159714844114590031213318365432899697462681472943684300922293178253460469601747136488613754251803033168227042992425814460852478893126917335337 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G011082P03AtanDown * q11EdgeS005G011082P03AtanH0) + ((q11EdgeS005G011082P03AtanDown * q11EdgeS005G011082P03AtanP6) / (13 : Rat))) = N3.frac (39716287202820159714844114590031213318365432899697462681472943684300922293178253460469601747136488613754251803033168227042992425814460852478893126917335337) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((2313740867 : Int) * 549755813888 - (1156870433 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge43 : (q11EdgeS005G011082P03AtanUp - q11EdgeS005G011082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((39716287202820159714844114590031213318365432899697462681472943684300922293178253460469601747136488613754251803033168227042992425814460852478893126917335337 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (39716287219985584940550153416030242519541357733980373244991452655303208089848769814856362288923498918013894850017348416540521884838564131833573401773517097 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G011082P03AtanDown * q11EdgeS005G011082P03AtanH0) + ((q11EdgeS005G011082P03AtanDown * q11EdgeS005G011082P03AtanP6) / (13 : Rat))) + (q11EdgeS005G011082P03AtanUp - q11EdgeS005G011082P03AtanDown)) = N3.frac (39716287219985584940550153416030242519541357733980373244991452655303208089848769814856362288923498918013894850017348416540521884838564131833573401773517097) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G011082P03AtanSeries.lo = N3.frac (39716287202820159714844114590031167246625313353779612202974264867185054044188357698814809178099067176899009437736507546515393658848044746977736269196908247) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0e05a70e099767bb
  have hBridge52 : q11EdgeS005G011082P03AtanSeries.hi = N3.frac (39716287219985584940550153416030242519541357733980373244991452655303208089848769814856362288923498918013894850017348416540521884838564131833573401773517097) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9112f53ab981cbf2
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (39716287202820159714844114590031167246625313353779612202974264867185054044188357698814809178099067176899009437736507546515393658848044746977736269196908247 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (39716287202820159714844114590031167246625313353779612202974264867185054044188357698814809178099067176899009437736507546515393658848044746977736269196908247 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G011082P03AtanDown * q11EdgeS005G011082P03AtanH0) - ((q11EdgeS005G011082P03AtanDown * q11EdgeS005G011082P03AtanP6) / (13 : Rat))) = q11EdgeS005G011082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (39716287219985584940550153416030242519541357733980373244991452655303208089848769814856362288923498918013894850017348416540521884838564131833573401773517097 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (39716287219985584940550153416030242519541357733980373244991452655303208089848769814856362288923498918013894850017348416540521884838564131833573401773517097 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G011082P03AtanDown * q11EdgeS005G011082P03AtanH0) + ((q11EdgeS005G011082P03AtanDown * q11EdgeS005G011082P03AtanP6) / (13 : Rat))) + (q11EdgeS005G011082P03AtanUp - q11EdgeS005G011082P03AtanDown)) = q11EdgeS005G011082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_1eff5aa4856de682 : q11EdgeS005G011082P03AtanShifted.lo = N3.frac (444730932103235256952508217045304437977755890684663919244311523396179155800512786195461318083886197488648873454451284915678174406474190006351248694266647331173342439627047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G011082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ec0c84d76653f043 : q11EdgeS005G011082P03AtanShifted.hi = N3.frac (444730932104872279472902848248838143991417326921327943332006305641329214215628407399176593076518192161828729959591479920741586218468853330220958291928678235724115963193049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G011082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P03AtanShifted_exact : atanS q11EdgeS005G011082P03AtanReduced = q11EdgeS005G011082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G011082P03AtanReduced q11EdgeS005G011082P03AtanRatio q11EdgeS005G011082P03AtanIndex q11EdgeS005G011082P03AtanSeries q11EdgeS005G011082P03AtanShifted
    q11EdgeS005G011082P03AtanIndex_exact q11EdgeS005G011082P03AtanRatio_exact q11EdgeS005G011082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G011082P03AtanSeries.lo = N3.frac (39716287202820159714844114590031167246625313353779612202974264867185054044188357698814809178099067176899009437736507546515393658848044746977736269196908247) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0e05a70e099767bb
  have hBridge9 : q11EdgeS005G011082P03AtanSeries.hi = N3.frac (39716287219985584940550153416030242519541357733980373244991452655303208089848769814856362288923498918013894850017348416540521884838564131833573401773517097) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9112f53ab981cbf2
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (39716287202820159714844114590031167246625313353779612202974264867185054044188357698814809178099067176899009437736507546515393658848044746977736269196908247 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (444730932103235256952508217045304437977755890684663919244311523396179155800512786195461318083886197488648873454451284915678174406474190006351248694266647331173342439627047 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G011082P03AtanSeries.lo) = N3.frac (444730932103235256952508217045304437977755890684663919244311523396179155800512786195461318083886197488648873454451284915678174406474190006351248694266647331173342439627047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (39716287219985584940550153416030242519541357733980373244991452655303208089848769814856362288923498918013894850017348416540521884838564131833573401773517097 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (444730932104872279472902848248838143991417326921327943332006305641329214215628407399176593076518192161828729959591479920741586218468853330220958291928678235724115963193049 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G011082P03AtanSeries.hi) = N3.frac (444730932104872279472902848248838143991417326921327943332006305641329214215628407399176593076518192161828729959591479920741586218468853330220958291928678235724115963193049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G011082P03AtanShifted.lo = N3.frac (444730932103235256952508217045304437977755890684663919244311523396179155800512786195461318083886197488648873454451284915678174406474190006351248694266647331173342439627047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1eff5aa4856de682
  have hBridge21 : q11EdgeS005G011082P03AtanShifted.hi = N3.frac (444730932104872279472902848248838143991417326921327943332006305641329214215628407399176593076518192161828729959591479920741586218468853330220958291928678235724115963193049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ec0c84d76653f043
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (444730932103235256952508217045304437977755890684663919244311523396179155800512786195461318083886197488648873454451284915678174406474190006351248694266647331173342439627047 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (444730932103235256952508217045304437977755890684663919244311523396179155800512786195461318083886197488648873454451284915678174406474190006351248694266647331173342439627047 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G011082P03AtanSeries.lo) = q11EdgeS005G011082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (444730932104872279472902848248838143991417326921327943332006305641329214215628407399176593076518192161828729959591479920741586218468853330220958291928678235724115963193049 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (444730932104872279472902848248838143991417326921327943332006305641329214215628407399176593076518192161828729959591479920741586218468853330220958291928678235724115963193049 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G011082P03AtanSeries.hi) = q11EdgeS005G011082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G011082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_06684f756fd99fca : q11EdgeS005G011082P03AtanPositive.lo = N3.frac (444730932103235256952508217045304437977755890684663919244311523396179155800512786195461318083886197488648873454451284915678174406474190006351248694266647331173342439627047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G011082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7debdb2d44274dd0 : q11EdgeS005G011082P03AtanPositive.hi = N3.frac (444730932104872279472902848248838143991417326921327943332006305641329214215628407399176593076518192161828729959591479920741586218468853330220958291928678235724115963193049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G011082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P03AtanPositive_exact : atanP q11EdgeS005G011082P03AtanMagnitude = q11EdgeS005G011082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G011082P03AtanMagnitude q11EdgeS005G011082P03AtanReduced q11EdgeS005G011082P03AtanShifted q11EdgeS005G011082P03AtanPositive
    q11EdgeS005G011082P03AtanReduced_exact q11EdgeS005G011082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G011082P03AtanMagnitude = N3.frac (53631320961740500431) (212622707903125000000) := by simp only [q11EdgeS005G011082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (212622707903125000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (53631320961740500431 : Int) * 1 ≤ (1 : Int) * 212622707903125000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G011082P03AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G011082P03AtanShifted.lo = N3.frac (444730932103235256952508217045304437977755890684663919244311523396179155800512786195461318083886197488648873454451284915678174406474190006351248694266647331173342439627047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1eff5aa4856de682
  have hBridge10 : q11EdgeS005G011082P03AtanShifted.hi = N3.frac (444730932104872279472902848248838143991417326921327943332006305641329214215628407399176593076518192161828729959591479920741586218468853330220958291928678235724115963193049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ec0c84d76653f043
  have hBridge11 : q11EdgeS005G011082P03AtanPositive.lo = N3.frac (444730932103235256952508217045304437977755890684663919244311523396179155800512786195461318083886197488648873454451284915678174406474190006351248694266647331173342439627047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_06684f756fd99fca
  have hBridge12 : q11EdgeS005G011082P03AtanPositive.hi = N3.frac (444730932104872279472902848248838143991417326921327943332006305641329214215628407399176593076518192161828729959591479920741586218468853330220958291928678235724115963193049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7debdb2d44274dd0
  have hInt13 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (444730932103235256952508217045304437977755890684663919244311523396179155800512786195461318083886197488648873454451284915678174406474190006351248694266647331173342439627047 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (444730932103235256952508217045304437977755890684663919244311523396179155800512786195461318083886197488648873454451284915678174406474190006351248694266647331173342439627047 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G011082P03AtanShifted.lo = q11EdgeS005G011082P03AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (444730932104872279472902848248838143991417326921327943332006305641329214215628407399176593076518192161828729959591479920741586218468853330220958291928678235724115963193049 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (444730932104872279472902848248838143991417326921327943332006305641329214215628407399176593076518192161828729959591479920741586218468853330220958291928678235724115963193049 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G011082P03AtanShifted.hi = q11EdgeS005G011082P03AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G011082P03AtanValue_exact : atanI q11EdgeS005G011082P03AtanArgument = q11EdgeS005G011082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G011082P03AtanArgument q11EdgeS005G011082P03AtanMagnitude q11EdgeS005G011082P03AtanPositive q11EdgeS005G011082P03AtanValue
    q11EdgeS005G011082P03AtanMagnitude_exact q11EdgeS005G011082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G011082P03AtanArgument = N3.frac (53631320961740500431) (212622707903125000000) := by simp only [q11EdgeS005G011082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (212622707903125000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 212622707903125000000 ≤ (53631320961740500431 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G011082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G011082P03AtanPositive.lo = N3.frac (444730932103235256952508217045304437977755890684663919244311523396179155800512786195461318083886197488648873454451284915678174406474190006351248694266647331173342439627047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_06684f756fd99fca
  have hBridge10 : q11EdgeS005G011082P03AtanPositive.hi = N3.frac (444730932104872279472902848248838143991417326921327943332006305641329214215628407399176593076518192161828729959591479920741586218468853330220958291928678235724115963193049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7debdb2d44274dd0
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (271670626115 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (444730932103235256952508217045304437977755890684663919244311523396179155800512786195461318083886197488648873454451284915678174406474190006351248694266647331173342439627047 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1367905890119372872020359336513259801935948369027047158088338963975266864785445133129262676361998943699487155938782010222319676967194899613040248810287893812997453326057472 rfl
  have hInt13 : (444730932103235256952508217045304437977755890684663919244311523396179155800512786195461318083886197488648873454451284915678174406474190006351248694266647331173342439627047 : Int) * 1099511627776 < ((271670626115 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 432019402027620664780716467851964853967355353678151248189430319177691470896300049057222935317937003063961216699474134780246135058066422775719315707088106187002546673942527 rfl
  have hBridge14 : (rdn q11EdgeS005G011082P03AtanPositive.lo) = N3.frac (271670626115) 1099511627776 := root129_rdn_cert (271670626115 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((271670626117 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (444730932104872279472902848248838143991417326921327943332006305641329214215628407399176593076518192161828729959591479920741586218468853330220958291928678235724115963193049 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1367905894077450447707830594510760996365137343001612149637374290207571922046102456927047934327808152916837104403862348726231817595004652290070328065550576748975408518529023 rfl
  have hInt17 : (444730932104872279472902848248838143991417326921327943332006305641329214215628407399176593076518192161828729959591479920741586218468853330220958291928678235724115963193049 : Int) * 1099511627776 ≤ (271670626117 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 432019398069543089093245209854463659538166379703586256640394992945386413635642725259437677352127793846611268234393796276333994430256670098689236451825423251024591481470976 rfl
  have hBridge18 : (rup q11EdgeS005G011082P03AtanPositive.hi) = N3.frac (271670626117) 1099511627776 := root129_rup_cert (271670626117 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G011082P03AtanValue.lo = N3.frac (271670626115) (1099511627776) := by simp only [q11EdgeS005G011082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G011082P03AtanValue.hi = N3.frac (271670626117) (1099511627776) := by simp only [q11EdgeS005G011082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (271670626115 : Int) * 1099511627776 = (271670626115 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G011082P03AtanPositive.lo) = q11EdgeS005G011082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (271670626117 : Int) * 1099511627776 = (271670626117 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G011082P03AtanPositive.hi) = q11EdgeS005G011082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G011082P03 : EV := ⟨⟨((20490316233 : Rat) / 549755813888), ((20490316399 : Rat) / 549755813888)⟩, ⟨((83240494087 : Rat) / 549755813888), ((332961978661 : Rat) / 2199023255552)⟩, ⟨((271670626115 : Rat) / 1099511627776), ((271670626117 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G011082P03AtU_exact : edge q11EdgeS005G011082P03U q11EdgeS005G011082Y = q11EdgeS005G011082P03 := by
  refine q11Edge082_exact q11EdgeS005G011082P03U q11EdgeS005G011082Y q11EdgeS005G011082P03LogArgument q11EdgeS005G011082P03AtanArgument q11EdgeS005G011082P03LogValue q11EdgeS005G011082P03AtanValue q11EdgeS005G011082P03
    q11EdgeS005G011082P03LogArgument_exact q11EdgeS005G011082P03AtanArgument_exact q11EdgeS005G011082P03LogValue_exact q11EdgeS005G011082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G011082P03U = N3.frac (53631320961740500431) (188471431937899251250) := by simp only [q11EdgeS005G011082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G011082Y = N3.frac (170098166322500000) (150777145550319401) := by simp only [q11EdgeS005G011082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (188471431937899251250 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 188471431937899251250 ≤ (53631320961740500431 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G011082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (150777145550319401 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 150777145550319401 ≤ (170098166322500000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G011082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G011082P03LogValue.lo = N3.frac (83240494087) (274877906944) := by simp only [q11EdgeS005G011082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G011082P03LogValue.hi = N3.frac (332961978661) (1099511627776) := by simp only [q11EdgeS005G011082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (83240494087 : Int) * (549755813888 : Int) = (83240494087 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P03LogValue.lo) = N3.frac (83240494087) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (332961978661 : Int) * (2199023255552 : Int) = (332961978661 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P03LogValue.hi) = N3.frac (332961978661) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G011082P03AtanValue.lo = N3.frac (271670626115) (1099511627776) := by simp only [q11EdgeS005G011082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G011082P03AtanValue.hi = N3.frac (271670626117) (1099511627776) := by simp only [q11EdgeS005G011082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((83240494087 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-466515319801 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P03LogValue.lo) - (1 : Rat)) = N3.frac (-466515319801) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (188471431937899251250 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (103613265459656599943889551360000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (53631320961740500431 : Int) * (-466515319801 : Int) * (103613265459656599943889551360000 : Int) = (-25019832849816444444141743334231 : Int) * 188471431937899251250 * 549755813888 := by decide +kernel
  have hBridge47 : (q11EdgeS005G011082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P03LogValue.lo) - (1 : Rat))) = N3.frac (-25019832849816444444141743334231) (103613265459656599943889551360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (150777145550319401 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (5180663272982829997194477568 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (170098166322500000 : Int) * (271670626115 : Int) * (5180663272982829997194477568 : Int) = (1444083604557718187877734375 : Int) * 150777145550319401 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G011082Y * q11EdgeS005G011082P03AtanValue.lo) = N3.frac (1444083604557718187877734375) (5180663272982829997194477568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (103613265459656599943889551360000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (5180663272982829997194477568 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (103613265459656599943889551360000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-25019832849816444444141743334231 : Int) * 5180663272982829997194477568 + (1444083604557718187877734375 : Int) * 103613265459656599943889551360000) * (103613265459656599943889551360000 : Int) = (3861839241337919313412944165769 : Int) * 103613265459656599943889551360000 * 5180663272982829997194477568 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G011082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G011082Y * q11EdgeS005G011082P03AtanValue.lo)) = N3.frac (3861839241337919313412944165769) (103613265459656599943889551360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((332961978661 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1866061276891 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P03LogValue.hi) - (1 : Rat)) = N3.frac (-1866061276891) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (188471431937899251250 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (414453061838626399775558205440000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (53631320961740500431 : Int) * (-1866061276891 : Int) * (414453061838626399775558205440000 : Int) = (-100079331275216532392061195840021 : Int) * 188471431937899251250 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G011082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P03LogValue.hi) - (1 : Rat))) = N3.frac (-100079331275216532392061195840021) (414453061838626399775558205440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (150777145550319401 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (5180663272982829997194477568 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (170098166322500000 : Int) * (271670626117 : Int) * (5180663272982829997194477568 : Int) = (1444083604568349323272890625 : Int) * 150777145550319401 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G011082Y * q11EdgeS005G011082P03AtanValue.hi) = N3.frac (1444083604568349323272890625) (5180663272982829997194477568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (414453061838626399775558205440000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (5180663272982829997194477568 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (414453061838626399775558205440000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-100079331275216532392061195840021 : Int) * 5180663272982829997194477568 + (1444083604568349323272890625 : Int) * 414453061838626399775558205440000) * (414453061838626399775558205440000 : Int) = (15447357090251413469770054159979 : Int) * 414453061838626399775558205440000 * 5180663272982829997194477568 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G011082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G011082Y * q11EdgeS005G011082P03AtanValue.hi)) = N3.frac (15447357090251413469770054159979) (414453061838626399775558205440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (103613265459656599943889551360000 : Nat) := by decide +kernel
  have hInt79 : (40980632466 : Int) * 103613265459656599943889551360000 ≤ (3861839241337919313412944165769 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (3861839241337919313412944165769 : Int) * 1099511627776 < ((40980632466 : Int)+1) * 103613265459656599943889551360000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G011082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G011082Y * q11EdgeS005G011082P03AtanValue.lo))) = N3.frac (40980632466) 1099511627776 := root129_rdn_cert (40980632466 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (414453061838626399775558205440000 : Nat) := by decide +kernel
  have hInt83 : ((40980632798 : Int)-1) * 414453061838626399775558205440000 < (15447357090251413469770054159979 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (15447357090251413469770054159979 : Int) * 1099511627776 ≤ (40980632798 : Int) * 414453061838626399775558205440000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G011082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G011082Y * q11EdgeS005G011082P03AtanValue.hi))) = N3.frac (40980632798) 1099511627776 := root129_rup_cert (40980632798 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G011082P03.g.lo = N3.frac (20490316233) (549755813888) := by simp only [q11EdgeS005G011082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (40980632466 : Int) * 549755813888 = (20490316233 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G011082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G011082Y * q11EdgeS005G011082P03AtanValue.lo))) = q11EdgeS005G011082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G011082P03.g.hi = N3.frac (20490316399) (549755813888) := by simp only [q11EdgeS005G011082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (40980632798 : Int) * 549755813888 = (20490316399 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G011082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G011082Y * q11EdgeS005G011082P03AtanValue.hi))) = q11EdgeS005G011082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G011082P03.l.lo = N3.frac (83240494087) (549755813888) := by simp only [q11EdgeS005G011082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (83240494087 : Int) * 549755813888 = (83240494087 : Int) * 549755813888 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P03LogValue.lo) = q11EdgeS005G011082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G011082P03.l.hi = N3.frac (332961978661) (2199023255552) := by simp only [q11EdgeS005G011082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (332961978661 : Int) * 2199023255552 = (332961978661 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P03LogValue.hi) = q11EdgeS005G011082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G011082P03.a.lo = N3.frac (271670626115) (1099511627776) := by simp only [q11EdgeS005G011082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (271670626115 : Int) * 1099511627776 = (271670626115 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G011082P03AtanValue.lo = q11EdgeS005G011082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G011082P03.a.hi = N3.frac (271670626117) (1099511627776) := by simp only [q11EdgeS005G011082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (271670626117 : Int) * 1099511627776 = (271670626117 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G011082P03AtanValue.hi = q11EdgeS005G011082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G011082P03_exact : edge (q11EdgeS005G011082X - pinnedEdge 3) q11EdgeS005G011082Y = q11EdgeS005G011082P03 := by
  rw [q11EdgeS005G011082P03U_exact]
  exact q11EdgeS005G011082P03AtU_exact

end Li2Lean.P0.Q11Data
end
