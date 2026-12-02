/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G013.Coordinates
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

def q11EdgeS005G013082P03U : Rat := ((8638384678205211639 : Rat) / 53270393539466961250)
def q11EdgeS005G013082P03LogArgument : Rat := ((3530313928819718751026247002550781066321 : Rat) / 2837734827849683363631144780309001562500)
def q11EdgeS005G013082P03AtanArgument : Rat := ((8638384678205211639 : Rat) / 58785136207812500000)
theorem q11EdgeS005G013082P03U_exact : q11EdgeS005G013082X - pinnedEdge 3 = q11EdgeS005G013082P03U := by
  have hBridge1 : q11EdgeS005G013082X = N3.frac (167729522561488249681) (213081574157867845000) := by simp only [q11EdgeS005G013082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (53270393539466961250 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((167729522561488249681 : Int) * 32 - (20 : Int) * 213081574157867845000) * (53270393539466961250 : Int) = (8638384678205211639 : Int) * 213081574157867845000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G013082X - pinnedEdge 3) = N3.frac (8638384678205211639) (53270393539466961250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G013082P03U = N3.frac (8638384678205211639) (53270393539466961250) := by simp only [q11EdgeS005G013082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (53270393539466961250 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (53270393539466961250 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (8638384678205211639 : Int) * 53270393539466961250 = (8638384678205211639 : Int) * 53270393539466961250 := by decide +kernel
  have hBridge12 : (q11EdgeS005G013082X - pinnedEdge 3) = q11EdgeS005G013082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G013082P03LogArgument_exact : q11EdgeS005G013082P03U ^ 2 + q11EdgeS005G013082Y ^ 2 = q11EdgeS005G013082P03LogArgument := by
  have hBridge1 : q11EdgeS005G013082P03U = N3.frac (8638384678205211639) (53270393539466961250) := by simp only [q11EdgeS005G013082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (53270393539466961250 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (53270393539466961250 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2837734827849683363631144780309001562500 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8638384678205211639 : Int) * (8638384678205211639 : Int) * (2837734827849683363631144780309001562500 : Int) = (74621689848650557840211846300781066321 : Int) * 53270393539466961250 * 53270393539466961250 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082P03U * q11EdgeS005G013082P03U) = N3.frac (74621689848650557840211846300781066321) (2837734827849683363631144780309001562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P03U ^ 2) = (q11EdgeS005G013082P03U * q11EdgeS005G013082P03U) := pow_two q11EdgeS005G013082P03U
  have hBridge8 : (q11EdgeS005G013082P03U ^ 2) = N3.frac (74621689848650557840211846300781066321) (2837734827849683363631144780309001562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082Y = N3.frac (47028108966250000) (42616314831573569) := by simp only [q11EdgeS005G013082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1816150289823797352723932659397761 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (47028108966250000 : Int) * (47028108966250000 : Int) * (1816150289823797352723932659397761 : Int) = (2211643032941483643639062500000000 : Int) * 42616314831573569 * 42616314831573569 := by decide +kernel
  have hBridge14 : (q11EdgeS005G013082Y * q11EdgeS005G013082Y) = N3.frac (2211643032941483643639062500000000) (1816150289823797352723932659397761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G013082Y ^ 2) = (q11EdgeS005G013082Y * q11EdgeS005G013082Y) := pow_two q11EdgeS005G013082Y
  have hBridge16 : (q11EdgeS005G013082Y ^ 2) = N3.frac (2211643032941483643639062500000000) (1816150289823797352723932659397761) := hBridge15.trans hBridge14
  have hInt17 : (2837734827849683363631144780309001562500 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1816150289823797352723932659397761 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2837734827849683363631144780309001562500 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((74621689848650557840211846300781066321 : Int) * 1816150289823797352723932659397761 + (2211643032941483643639062500000000 : Int) * 2837734827849683363631144780309001562500) * (2837734827849683363631144780309001562500 : Int) = (3530313928819718751026247002550781066321 : Int) * 2837734827849683363631144780309001562500 * 1816150289823797352723932659397761 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G013082P03U ^ 2) + (q11EdgeS005G013082Y ^ 2)) = N3.frac (3530313928819718751026247002550781066321) (2837734827849683363631144780309001562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G013082P03LogArgument = N3.frac (3530313928819718751026247002550781066321) (2837734827849683363631144780309001562500) := by simp only [q11EdgeS005G013082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2837734827849683363631144780309001562500 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2837734827849683363631144780309001562500 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3530313928819718751026247002550781066321 : Int) * 2837734827849683363631144780309001562500 = (3530313928819718751026247002550781066321 : Int) * 2837734827849683363631144780309001562500 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G013082P03U ^ 2) + (q11EdgeS005G013082Y ^ 2)) = q11EdgeS005G013082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G013082P03AtanArgument_exact : q11EdgeS005G013082P03U / q11EdgeS005G013082Y = q11EdgeS005G013082P03AtanArgument := by
  have hBridge1 : q11EdgeS005G013082P03U = N3.frac (8638384678205211639) (53270393539466961250) := by simp only [q11EdgeS005G013082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082Y = N3.frac (47028108966250000) (42616314831573569) := by simp only [q11EdgeS005G013082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (53270393539466961250 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (58785136207812500000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (47028108966250000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8638384678205211639 : Int) * 42616314831573569 * (58785136207812500000 : Int) = (8638384678205211639 : Int) * 53270393539466961250 * (47028108966250000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082P03U / q11EdgeS005G013082Y) = N3.frac (8638384678205211639) (58785136207812500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G013082P03AtanArgument = N3.frac (8638384678205211639) (58785136207812500000) := by simp only [q11EdgeS005G013082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (58785136207812500000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (58785136207812500000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (8638384678205211639 : Int) * 58785136207812500000 = (8638384678205211639 : Int) * 58785136207812500000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G013082P03U / q11EdgeS005G013082Y) = q11EdgeS005G013082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G013082P03LogK : Int := 0
def q11EdgeS005G013082P03LogDown : Rat := ((341964757977 : Rat) / 274877906944)
def q11EdgeS005G013082P03LogUp : Rat := ((1367859031909 : Rat) / 1099511627776)
def q11EdgeS005G013082P03LogY : Rat := ((67086851033 : Rat) / 616842664921)
theorem q11EdgeS005G013082P03LogK_exact : logRed q11EdgeS005G013082P03LogArgument = q11EdgeS005G013082P03LogK := by
  have hBridge1 : q11EdgeS005G013082P03LogArgument = N3.frac (3530313928819718751026247002550781066321) (2837734827849683363631144780309001562500) := by simp only [q11EdgeS005G013082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2837734827849683363631144780309001562500 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-205212937984287946068615133574178381919 : Int) * 3530313928819718751026247002550781066321 + (255297318914367677711938318236133136132 : Int) * 2837734827849683363631144780309001562500 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G013082P03LogArgument.num = (3530313928819718751026247002550781066321 : Int) ∧ q11EdgeS005G013082P03LogArgument.den = (2837734827849683363631144780309001562500 : Nat) := N3.canonical hInt2 (-205212937984287946068615133574178381919) (255297318914367677711938318236133136132) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 131 ≤ 3530313928819718751026247002550781066321 := by decide +kernel
  have hInt6 : (3530313928819718751026247002550781066321 : Nat) < 2 ^ (131 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 3530313928819718751026247002550781066321 = 131 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 131 ≤ 2837734827849683363631144780309001562500 := by decide +kernel
  have hInt9 : (2837734827849683363631144780309001562500 : Nat) < 2 ^ (131 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 2837734827849683363631144780309001562500 = 131 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (2837734827849683363631144780309001562500 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2837734827849683363631144780309001562500 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3530313928819718751026247002550781066321 : Int) * 1 * (2837734827849683363631144780309001562500 : Int) = (3530313928819718751026247002550781066321 : Int) * 2837734827849683363631144780309001562500 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G013082P03LogArgument / pow2z (0 : Int)) = N3.frac (3530313928819718751026247002550781066321) (2837734827849683363631144780309001562500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (2837734827849683363631144780309001562500 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (3530313928819718751026247002550781066321 : Int) * 3 ≤ (4 : Int) * 2837734827849683363631144780309001562500 := by decide +kernel
  have hBridge42 : (q11EdgeS005G013082P03LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (2837734827849683363631144780309001562500 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 2837734827849683363631144780309001562500 ≤ (3530313928819718751026247002550781066321 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G013082P03LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (131 : Int) - 131 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G013082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G013082P03LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3530313928819718751026247002550781066321 : Int) - (Nat.log2 2837734827849683363631144780309001562500 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G013082P03LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G013082P03LogDown_exact : rdn (q11EdgeS005G013082P03LogArgument / pow2z q11EdgeS005G013082P03LogK) = q11EdgeS005G013082P03LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G013082P03LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G013082P03LogK]
  have hBridge8 : pow2z q11EdgeS005G013082P03LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082P03LogArgument = N3.frac (3530313928819718751026247002550781066321) (2837734827849683363631144780309001562500) := by simp only [q11EdgeS005G013082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (2837734827849683363631144780309001562500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2837734827849683363631144780309001562500 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3530313928819718751026247002550781066321 : Int) * 1 * (2837734827849683363631144780309001562500 : Int) = (3530313928819718751026247002550781066321 : Int) * 2837734827849683363631144780309001562500 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082P03LogArgument / pow2z q11EdgeS005G013082P03LogK) = N3.frac (3530313928819718751026247002550781066321) (2837734827849683363631144780309001562500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2837734827849683363631144780309001562500 : Nat) := by decide +kernel
  have hInt17 : (1367859031908 : Int) * 2837734827849683363631144780309001562500 ≤ (3530313928819718751026247002550781066321 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (3530313928819718751026247002550781066321 : Int) * 1099511627776 < ((1367859031908 : Int)+1) * 2837734827849683363631144780309001562500 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G013082P03LogArgument / pow2z q11EdgeS005G013082P03LogK)) = N3.frac (1367859031908) 1099511627776 := root129_rdn_cert (1367859031908 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G013082P03LogDown = N3.frac (341964757977) (274877906944) := by simp only [q11EdgeS005G013082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1367859031908 : Int) * 274877906944 = (341964757977 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G013082P03LogArgument / pow2z q11EdgeS005G013082P03LogK)) = q11EdgeS005G013082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G013082P03LogUp_exact : rup (q11EdgeS005G013082P03LogArgument / pow2z q11EdgeS005G013082P03LogK) = q11EdgeS005G013082P03LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G013082P03LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G013082P03LogK]
  have hBridge8 : pow2z q11EdgeS005G013082P03LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082P03LogArgument = N3.frac (3530313928819718751026247002550781066321) (2837734827849683363631144780309001562500) := by simp only [q11EdgeS005G013082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (2837734827849683363631144780309001562500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2837734827849683363631144780309001562500 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3530313928819718751026247002550781066321 : Int) * 1 * (2837734827849683363631144780309001562500 : Int) = (3530313928819718751026247002550781066321 : Int) * 2837734827849683363631144780309001562500 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082P03LogArgument / pow2z q11EdgeS005G013082P03LogK) = N3.frac (3530313928819718751026247002550781066321) (2837734827849683363631144780309001562500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2837734827849683363631144780309001562500 : Nat) := by decide +kernel
  have hInt17 : ((1367859031909 : Int)-1) * 2837734827849683363631144780309001562500 < (3530313928819718751026247002550781066321 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (3530313928819718751026247002550781066321 : Int) * 1099511627776 ≤ (1367859031909 : Int) * 2837734827849683363631144780309001562500 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G013082P03LogArgument / pow2z q11EdgeS005G013082P03LogK)) = N3.frac (1367859031909) 1099511627776 := root129_rup_cert (1367859031909 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G013082P03LogUp = N3.frac (1367859031909) (1099511627776) := by simp only [q11EdgeS005G013082P03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1367859031909 : Int) * 1099511627776 = (1367859031909 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G013082P03LogArgument / pow2z q11EdgeS005G013082P03LogK)) = q11EdgeS005G013082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G013082P03LogY_exact : logCoordinate q11EdgeS005G013082P03LogDown = q11EdgeS005G013082P03LogY := by
  have hBridge1 : q11EdgeS005G013082P03LogDown = N3.frac (341964757977) (274877906944) := by simp only [q11EdgeS005G013082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((341964757977 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (67086851033 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G013082P03LogDown - (1 : Rat)) = N3.frac (67086851033) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((341964757977 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (616842664921 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G013082P03LogDown + (1 : Rat)) = N3.frac (616842664921) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (616842664921 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (616842664921 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (67086851033 : Int) * 274877906944 * (616842664921 : Int) = (67086851033 : Int) * 274877906944 * (616842664921 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G013082P03LogDown - (1 : Rat)) / (q11EdgeS005G013082P03LogDown + (1 : Rat))) = N3.frac (67086851033) (616842664921) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G013082P03LogDown = ((q11EdgeS005G013082P03LogDown - (1 : Rat)) / (q11EdgeS005G013082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G013082P03LogDown = N3.frac (67086851033) (616842664921) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G013082P03LogY = N3.frac (67086851033) (616842664921) := by simp only [q11EdgeS005G013082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (616842664921 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (616842664921 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (67086851033 : Int) * 616842664921 = (67086851033 : Int) * 616842664921 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G013082P03LogDown = q11EdgeS005G013082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G013082P03LogH0 : Rat := ((3963422986756683163061139864865618464780110253414317816096530723521979330657727331982562921689284993115651161145508632564 : Rat) / 3947746403505004068185272953905952266057698292856206228453778603807928335238631022817251276570610672325970885950496114495)
def q11EdgeS005G013082P03LogH1 : Rat := ((3483185460333660182533697713434730607139079367295259581193265276557673515894678002276422461442821 : Rat) / 10375294598874790124343402611848916209710697611320264491626442821204027507319764872194151413147695)
def q11EdgeS005G013082P03LogH2 : Rat := ((5500083693996417240549961951076690890333133711558221169636875982890547104 : Rat) / 27267895910909147053910006723932440172615741530912931273635384292810532895)
def q11EdgeS005G013082P03LogH3 : Rat := ((2066570716232281124653871985709170467030761301945 : Rat) / 14332858509652596318062679403244347450800767798019)
def q11EdgeS005G013082P03LogH4 : Rat := ((4225949416168967321802452 : Rat) / 37668992453417267309687859)
def q11EdgeS005G013082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G013082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G013082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G013082P03LogP1 : Rat := ((4500645581523933167089 : Rat) / 380494873266841083936241)
def q11EdgeS005G013082P03LogP2 : Rat := ((20255810650490902547671390930993909992733921 : Rat) / 144776348582349457758208882861054014654553210081)
def q11EdgeS005G013082P03LogP3 : Rat := ((91164224704317307057945683258084747599223135170517589207211125969 : Rat) / 55086658405877064755373750957439273075991397032147335906334109682445521)
def q11EdgeS005G013082P03LogP4 : Rat := ((410297865108540680606709571551989976477488348312181835834097271999129402895015904034241 : Rat) / 20960191108837959847158389114846295373152924467313665639649379436775813146100535095341720026561)
def q11EdgeS005G013082P03LogP5 : Rat := ((1846605273709456359447492859689135947236146246206443070358494333275253636680420881925953997312705379030294449 : Rat) / 7975245259606068824616713038193842961732723823951931774654098189510966333815416207711618740546688226921153304950497201)
def q11EdgeS005G013082P03LogP6 : Rat := ((8310915865939257991477551518102719654814253263300078117291150076439314731226278867715905480439668935087389901354788207340786188961 : Rat) / 3034539934325786277182446656777116676546278062770993948760517609898897135203745435333155807607932469607667347583831939544257898883467132961441)
theorem q11EdgeS005G013082P03LogH6_exact : hsum (q11EdgeS005G013082P03LogY ^ 2) 6 0 = q11EdgeS005G013082P03LogH6 := by
  have hBridge1 : q11EdgeS005G013082P03LogY = N3.frac (67086851033) (616842664921) := by simp only [q11EdgeS005G013082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (616842664921 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (616842664921 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (380494873266841083936241 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (67086851033 : Int) * (67086851033 : Int) * (380494873266841083936241 : Int) = (4500645581523933167089 : Int) * 616842664921 * 616842664921 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082P03LogY * q11EdgeS005G013082P03LogY) = N3.frac (4500645581523933167089) (380494873266841083936241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P03LogY ^ 2) = (q11EdgeS005G013082P03LogY * q11EdgeS005G013082P03LogY) := pow_two q11EdgeS005G013082P03LogY
  have hBridge8 : (q11EdgeS005G013082P03LogY ^ 2) = N3.frac (4500645581523933167089) (380494873266841083936241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082P03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G013082P03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G013082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G013082P03LogH5_exact : hsum (q11EdgeS005G013082P03LogY ^ 2) 5 1 = q11EdgeS005G013082P03LogH5 := by
  have hBridge1 : q11EdgeS005G013082P03LogY = N3.frac (67086851033) (616842664921) := by simp only [q11EdgeS005G013082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (616842664921 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (616842664921 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (380494873266841083936241 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (67086851033 : Int) * (67086851033 : Int) * (380494873266841083936241 : Int) = (4500645581523933167089 : Int) * 616842664921 * 616842664921 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082P03LogY * q11EdgeS005G013082P03LogY) = N3.frac (4500645581523933167089) (380494873266841083936241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P03LogY ^ 2) = (q11EdgeS005G013082P03LogY * q11EdgeS005G013082P03LogY) := pow_two q11EdgeS005G013082P03LogY
  have hBridge8 : (q11EdgeS005G013082P03LogY ^ 2) = N3.frac (4500645581523933167089) (380494873266841083936241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082P03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G013082P03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G013082P03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G013082P03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (380494873266841083936241 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4500645581523933167089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 380494873266841083936241 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G013082P03LogY ^ 2) * q11EdgeS005G013082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G013082P03LogY ^ 2) * q11EdgeS005G013082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G013082P03LogY ^ 2) * q11EdgeS005G013082P03LogH6)) = q11EdgeS005G013082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G013082P03LogY ^ 2) 5 0 q11EdgeS005G013082P03LogH6 q11EdgeS005G013082P03LogH5 q11EdgeS005G013082P03LogH6_exact hBridge32
theorem q11EdgeS005G013082P03LogH4_exact : hsum (q11EdgeS005G013082P03LogY ^ 2) 4 2 = q11EdgeS005G013082P03LogH4 := by
  have hBridge1 : q11EdgeS005G013082P03LogY = N3.frac (67086851033) (616842664921) := by simp only [q11EdgeS005G013082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (616842664921 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (616842664921 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (380494873266841083936241 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (67086851033 : Int) * (67086851033 : Int) * (380494873266841083936241 : Int) = (4500645581523933167089 : Int) * 616842664921 * 616842664921 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082P03LogY * q11EdgeS005G013082P03LogY) = N3.frac (4500645581523933167089) (380494873266841083936241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P03LogY ^ 2) = (q11EdgeS005G013082P03LogY * q11EdgeS005G013082P03LogY) := pow_two q11EdgeS005G013082P03LogY
  have hBridge8 : (q11EdgeS005G013082P03LogY ^ 2) = N3.frac (4500645581523933167089) (380494873266841083936241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082P03LogH4 = N3.frac (4225949416168967321802452) (37668992453417267309687859) := by simp only [q11EdgeS005G013082P03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G013082P03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G013082P03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (380494873266841083936241 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4185443605935251923298651 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4500645581523933167089 : Int) * (1 : Int) * (4185443605935251923298651 : Int) = (4500645581523933167089 : Int) * 380494873266841083936241 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G013082P03LogY ^ 2) * q11EdgeS005G013082P03LogH5) = N3.frac (4500645581523933167089) (4185443605935251923298651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4185443605935251923298651 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (37668992453417267309687859 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4185443605935251923298651 + (4500645581523933167089 : Int) * 9) * (37668992453417267309687859 : Int) = (4225949416168967321802452 : Int) * 9 * 4185443605935251923298651 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G013082P03LogY ^ 2) * q11EdgeS005G013082P03LogH5)) = N3.frac (4225949416168967321802452) (37668992453417267309687859) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37668992453417267309687859 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (37668992453417267309687859 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4225949416168967321802452 : Int) * 37668992453417267309687859 = (4225949416168967321802452 : Int) * 37668992453417267309687859 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G013082P03LogY ^ 2) * q11EdgeS005G013082P03LogH5)) = q11EdgeS005G013082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G013082P03LogY ^ 2) 4 1 q11EdgeS005G013082P03LogH5 q11EdgeS005G013082P03LogH4 q11EdgeS005G013082P03LogH5_exact hBridge32
theorem q11EdgeS005G013082P03LogH3_exact : hsum (q11EdgeS005G013082P03LogY ^ 2) 3 3 = q11EdgeS005G013082P03LogH3 := by
  have hBridge1 : q11EdgeS005G013082P03LogY = N3.frac (67086851033) (616842664921) := by simp only [q11EdgeS005G013082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (616842664921 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (616842664921 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (380494873266841083936241 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (67086851033 : Int) * (67086851033 : Int) * (380494873266841083936241 : Int) = (4500645581523933167089 : Int) * 616842664921 * 616842664921 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082P03LogY * q11EdgeS005G013082P03LogY) = N3.frac (4500645581523933167089) (380494873266841083936241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P03LogY ^ 2) = (q11EdgeS005G013082P03LogY * q11EdgeS005G013082P03LogY) := pow_two q11EdgeS005G013082P03LogY
  have hBridge8 : (q11EdgeS005G013082P03LogY ^ 2) = N3.frac (4500645581523933167089) (380494873266841083936241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082P03LogH3 = N3.frac (2066570716232281124653871985709170467030761301945) (14332858509652596318062679403244347450800767798019) := by simp only [q11EdgeS005G013082P03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G013082P03LogH4 = N3.frac (4225949416168967321802452) (37668992453417267309687859) := by simp only [q11EdgeS005G013082P03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (380494873266841083936241 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (37668992453417267309687859 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (14332858509652596318062679403244347450800767798019 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4500645581523933167089 : Int) * (4225949416168967321802452 : Int) * (14332858509652596318062679403244347450800767798019 : Int) = (19019500567624507787774928102835116916365902228 : Int) * 380494873266841083936241 * 37668992453417267309687859 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G013082P03LogY ^ 2) * q11EdgeS005G013082P03LogH4) = N3.frac (19019500567624507787774928102835116916365902228) (14332858509652596318062679403244347450800767798019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (14332858509652596318062679403244347450800767798019 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (14332858509652596318062679403244347450800767798019 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 14332858509652596318062679403244347450800767798019 + (19019500567624507787774928102835116916365902228 : Int) * 7) * (14332858509652596318062679403244347450800767798019 : Int) = (2066570716232281124653871985709170467030761301945 : Int) * 7 * 14332858509652596318062679403244347450800767798019 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G013082P03LogY ^ 2) * q11EdgeS005G013082P03LogH4)) = N3.frac (2066570716232281124653871985709170467030761301945) (14332858509652596318062679403244347450800767798019) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14332858509652596318062679403244347450800767798019 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (14332858509652596318062679403244347450800767798019 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2066570716232281124653871985709170467030761301945 : Int) * 14332858509652596318062679403244347450800767798019 = (2066570716232281124653871985709170467030761301945 : Int) * 14332858509652596318062679403244347450800767798019 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G013082P03LogY ^ 2) * q11EdgeS005G013082P03LogH4)) = q11EdgeS005G013082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G013082P03LogY ^ 2) 3 2 q11EdgeS005G013082P03LogH4 q11EdgeS005G013082P03LogH3 q11EdgeS005G013082P03LogH4_exact hBridge32
theorem q11EdgeS005G013082P03LogH2_exact : hsum (q11EdgeS005G013082P03LogY ^ 2) 2 4 = q11EdgeS005G013082P03LogH2 := by
  have hBridge1 : q11EdgeS005G013082P03LogY = N3.frac (67086851033) (616842664921) := by simp only [q11EdgeS005G013082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (616842664921 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (616842664921 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (380494873266841083936241 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (67086851033 : Int) * (67086851033 : Int) * (380494873266841083936241 : Int) = (4500645581523933167089 : Int) * 616842664921 * 616842664921 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082P03LogY * q11EdgeS005G013082P03LogY) = N3.frac (4500645581523933167089) (380494873266841083936241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P03LogY ^ 2) = (q11EdgeS005G013082P03LogY * q11EdgeS005G013082P03LogY) := pow_two q11EdgeS005G013082P03LogY
  have hBridge8 : (q11EdgeS005G013082P03LogY ^ 2) = N3.frac (4500645581523933167089) (380494873266841083936241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082P03LogH2 = N3.frac (5500083693996417240549961951076690890333133711558221169636875982890547104) (27267895910909147053910006723932440172615741530912931273635384292810532895) := by simp only [q11EdgeS005G013082P03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G013082P03LogH3 = N3.frac (2066570716232281124653871985709170467030761301945) (14332858509652596318062679403244347450800767798019) := by simp only [q11EdgeS005G013082P03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (380494873266841083936241 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (14332858509652596318062679403244347450800767798019 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5453579182181829410782001344786488034523148306182586254727076858562106579 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4500645581523933167089 : Int) * (2066570716232281124653871985709170467030761301945 : Int) * (5453579182181829410782001344786488034523148306182586254727076858562106579 : Int) = (9300902362917565953592121258040571161997081075126982981959824865688105 : Int) * 380494873266841083936241 * 14332858509652596318062679403244347450800767798019 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G013082P03LogY ^ 2) * q11EdgeS005G013082P03LogH3) = N3.frac (9300902362917565953592121258040571161997081075126982981959824865688105) (5453579182181829410782001344786488034523148306182586254727076858562106579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5453579182181829410782001344786488034523148306182586254727076858562106579 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (27267895910909147053910006723932440172615741530912931273635384292810532895 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 5453579182181829410782001344786488034523148306182586254727076858562106579 + (9300902362917565953592121258040571161997081075126982981959824865688105 : Int) * 5) * (27267895910909147053910006723932440172615741530912931273635384292810532895 : Int) = (5500083693996417240549961951076690890333133711558221169636875982890547104 : Int) * 5 * 5453579182181829410782001344786488034523148306182586254727076858562106579 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G013082P03LogY ^ 2) * q11EdgeS005G013082P03LogH3)) = N3.frac (5500083693996417240549961951076690890333133711558221169636875982890547104) (27267895910909147053910006723932440172615741530912931273635384292810532895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (27267895910909147053910006723932440172615741530912931273635384292810532895 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (27267895910909147053910006723932440172615741530912931273635384292810532895 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5500083693996417240549961951076690890333133711558221169636875982890547104 : Int) * 27267895910909147053910006723932440172615741530912931273635384292810532895 = (5500083693996417240549961951076690890333133711558221169636875982890547104 : Int) * 27267895910909147053910006723932440172615741530912931273635384292810532895 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G013082P03LogY ^ 2) * q11EdgeS005G013082P03LogH3)) = q11EdgeS005G013082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G013082P03LogY ^ 2) 2 3 q11EdgeS005G013082P03LogH3 q11EdgeS005G013082P03LogH2 q11EdgeS005G013082P03LogH3_exact hBridge32
theorem q11EdgeS005G013082P03LogH1_exact : hsum (q11EdgeS005G013082P03LogY ^ 2) 1 5 = q11EdgeS005G013082P03LogH1 := by
  have hBridge1 : q11EdgeS005G013082P03LogY = N3.frac (67086851033) (616842664921) := by simp only [q11EdgeS005G013082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (616842664921 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (616842664921 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (380494873266841083936241 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (67086851033 : Int) * (67086851033 : Int) * (380494873266841083936241 : Int) = (4500645581523933167089 : Int) * 616842664921 * 616842664921 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082P03LogY * q11EdgeS005G013082P03LogY) = N3.frac (4500645581523933167089) (380494873266841083936241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P03LogY ^ 2) = (q11EdgeS005G013082P03LogY * q11EdgeS005G013082P03LogY) := pow_two q11EdgeS005G013082P03LogY
  have hBridge8 : (q11EdgeS005G013082P03LogY ^ 2) = N3.frac (4500645581523933167089) (380494873266841083936241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082P03LogH1 = N3.frac (3483185460333660182533697713434730607139079367295259581193265276557673515894678002276422461442821) (10375294598874790124343402611848916209710697611320264491626442821204027507319764872194151413147695) := by simp only [q11EdgeS005G013082P03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G013082P03LogH2 = N3.frac (5500083693996417240549961951076690890333133711558221169636875982890547104) (27267895910909147053910006723932440172615741530912931273635384292810532895) := by simp only [q11EdgeS005G013082P03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (380494873266841083936241 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (27267895910909147053910006723932440172615741530912931273635384292810532895 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (10375294598874790124343402611848916209710697611320264491626442821204027507319764872194151413147695 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4500645581523933167089 : Int) * (5500083693996417240549961951076690890333133711558221169636875982890547104 : Int) * (10375294598874790124343402611848916209710697611320264491626442821204027507319764872194151413147695 : Int) = (24753927375396807752563509485091870568846830188504750651117669489664346788089711545038657060256 : Int) * 380494873266841083936241 * 27267895910909147053910006723932440172615741530912931273635384292810532895 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G013082P03LogY ^ 2) * q11EdgeS005G013082P03LogH2) = N3.frac (24753927375396807752563509485091870568846830188504750651117669489664346788089711545038657060256) (10375294598874790124343402611848916209710697611320264491626442821204027507319764872194151413147695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (10375294598874790124343402611848916209710697611320264491626442821204027507319764872194151413147695 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (10375294598874790124343402611848916209710697611320264491626442821204027507319764872194151413147695 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 10375294598874790124343402611848916209710697611320264491626442821204027507319764872194151413147695 + (24753927375396807752563509485091870568846830188504750651117669489664346788089711545038657060256 : Int) * 3) * (10375294598874790124343402611848916209710697611320264491626442821204027507319764872194151413147695 : Int) = (3483185460333660182533697713434730607139079367295259581193265276557673515894678002276422461442821 : Int) * 3 * 10375294598874790124343402611848916209710697611320264491626442821204027507319764872194151413147695 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G013082P03LogY ^ 2) * q11EdgeS005G013082P03LogH2)) = N3.frac (3483185460333660182533697713434730607139079367295259581193265276557673515894678002276422461442821) (10375294598874790124343402611848916209710697611320264491626442821204027507319764872194151413147695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10375294598874790124343402611848916209710697611320264491626442821204027507319764872194151413147695 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (10375294598874790124343402611848916209710697611320264491626442821204027507319764872194151413147695 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3483185460333660182533697713434730607139079367295259581193265276557673515894678002276422461442821 : Int) * 10375294598874790124343402611848916209710697611320264491626442821204027507319764872194151413147695 = (3483185460333660182533697713434730607139079367295259581193265276557673515894678002276422461442821 : Int) * 10375294598874790124343402611848916209710697611320264491626442821204027507319764872194151413147695 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G013082P03LogY ^ 2) * q11EdgeS005G013082P03LogH2)) = q11EdgeS005G013082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G013082P03LogY ^ 2) 1 4 q11EdgeS005G013082P03LogH2 q11EdgeS005G013082P03LogH1 q11EdgeS005G013082P03LogH2_exact hBridge32
theorem q11EdgeS005G013082P03LogH0_exact : hsum (q11EdgeS005G013082P03LogY ^ 2) 0 6 = q11EdgeS005G013082P03LogH0 := by
  have hBridge1 : q11EdgeS005G013082P03LogY = N3.frac (67086851033) (616842664921) := by simp only [q11EdgeS005G013082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (616842664921 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (616842664921 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (380494873266841083936241 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (67086851033 : Int) * (67086851033 : Int) * (380494873266841083936241 : Int) = (4500645581523933167089 : Int) * 616842664921 * 616842664921 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082P03LogY * q11EdgeS005G013082P03LogY) = N3.frac (4500645581523933167089) (380494873266841083936241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P03LogY ^ 2) = (q11EdgeS005G013082P03LogY * q11EdgeS005G013082P03LogY) := pow_two q11EdgeS005G013082P03LogY
  have hBridge8 : (q11EdgeS005G013082P03LogY ^ 2) = N3.frac (4500645581523933167089) (380494873266841083936241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082P03LogH0 = N3.frac (3963422986756683163061139864865618464780110253414317816096530723521979330657727331982562921689284993115651161145508632564) (3947746403505004068185272953905952266057698292856206228453778603807928335238631022817251276570610672325970885950496114495) := by simp only [q11EdgeS005G013082P03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G013082P03LogH1 = N3.frac (3483185460333660182533697713434730607139079367295259581193265276557673515894678002276422461442821) (10375294598874790124343402611848916209710697611320264491626442821204027507319764872194151413147695) := by simp only [q11EdgeS005G013082P03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (380494873266841083936241 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (10375294598874790124343402611848916209710697611320264491626442821204027507319764872194151413147695 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3947746403505004068185272953905952266057698292856206228453778603807928335238631022817251276570610672325970885950496114495 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4500645581523933167089 : Int) * (3483185460333660182533697713434730607139079367295259581193265276557673515894678002276422461442821 : Int) * (3947746403505004068185272953905952266057698292856206228453778603807928335238631022817251276570610672325970885950496114495 : Int) = (15676583251679094875866910959666198722411960558111587642752119714050995419096309165311645118674320789680275195012518069 : Int) * 380494873266841083936241 * 10375294598874790124343402611848916209710697611320264491626442821204027507319764872194151413147695 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G013082P03LogY ^ 2) * q11EdgeS005G013082P03LogH1) = N3.frac (15676583251679094875866910959666198722411960558111587642752119714050995419096309165311645118674320789680275195012518069) (3947746403505004068185272953905952266057698292856206228453778603807928335238631022817251276570610672325970885950496114495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3947746403505004068185272953905952266057698292856206228453778603807928335238631022817251276570610672325970885950496114495 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3947746403505004068185272953905952266057698292856206228453778603807928335238631022817251276570610672325970885950496114495 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3947746403505004068185272953905952266057698292856206228453778603807928335238631022817251276570610672325970885950496114495 + (15676583251679094875866910959666198722411960558111587642752119714050995419096309165311645118674320789680275195012518069 : Int) * 1) * (3947746403505004068185272953905952266057698292856206228453778603807928335238631022817251276570610672325970885950496114495 : Int) = (3963422986756683163061139864865618464780110253414317816096530723521979330657727331982562921689284993115651161145508632564 : Int) * 1 * 3947746403505004068185272953905952266057698292856206228453778603807928335238631022817251276570610672325970885950496114495 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G013082P03LogY ^ 2) * q11EdgeS005G013082P03LogH1)) = N3.frac (3963422986756683163061139864865618464780110253414317816096530723521979330657727331982562921689284993115651161145508632564) (3947746403505004068185272953905952266057698292856206228453778603807928335238631022817251276570610672325970885950496114495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3947746403505004068185272953905952266057698292856206228453778603807928335238631022817251276570610672325970885950496114495 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3947746403505004068185272953905952266057698292856206228453778603807928335238631022817251276570610672325970885950496114495 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3963422986756683163061139864865618464780110253414317816096530723521979330657727331982562921689284993115651161145508632564 : Int) * 3947746403505004068185272953905952266057698292856206228453778603807928335238631022817251276570610672325970885950496114495 = (3963422986756683163061139864865618464780110253414317816096530723521979330657727331982562921689284993115651161145508632564 : Int) * 3947746403505004068185272953905952266057698292856206228453778603807928335238631022817251276570610672325970885950496114495 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G013082P03LogY ^ 2) * q11EdgeS005G013082P03LogH1)) = q11EdgeS005G013082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G013082P03LogY ^ 2) 0 5 q11EdgeS005G013082P03LogH1 q11EdgeS005G013082P03LogH0 q11EdgeS005G013082P03LogH1_exact hBridge32
theorem q11EdgeS005G013082P03LogP0_exact : (q11EdgeS005G013082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G013082P03LogP0 := by
  have hBridge1 : q11EdgeS005G013082P03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G013082P03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G013082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G013082P03LogP1_exact : (q11EdgeS005G013082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G013082P03LogP1 := by
  have hBridge1 : q11EdgeS005G013082P03LogP1 = N3.frac (4500645581523933167089) (380494873266841083936241) := by simp only [q11EdgeS005G013082P03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082P03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G013082P03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082P03LogY = N3.frac (67086851033) (616842664921) := by simp only [q11EdgeS005G013082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (616842664921 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (616842664921 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (380494873266841083936241 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (67086851033 : Int) * (67086851033 : Int) * (380494873266841083936241 : Int) = (4500645581523933167089 : Int) * 616842664921 * 616842664921 := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082P03LogY * q11EdgeS005G013082P03LogY) = N3.frac (4500645581523933167089) (380494873266841083936241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P03LogY ^ 2) = (q11EdgeS005G013082P03LogY * q11EdgeS005G013082P03LogY) := pow_two q11EdgeS005G013082P03LogY
  have hBridge10 : (q11EdgeS005G013082P03LogY ^ 2) = N3.frac (4500645581523933167089) (380494873266841083936241) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (380494873266841083936241 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (380494873266841083936241 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (4500645581523933167089 : Int) * (380494873266841083936241 : Int) = (4500645581523933167089 : Int) * 1 * 380494873266841083936241 := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082P03LogP0 * (q11EdgeS005G013082P03LogY ^ 2)) = N3.frac (4500645581523933167089) (380494873266841083936241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (380494873266841083936241 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (380494873266841083936241 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4500645581523933167089 : Int) * 380494873266841083936241 = (4500645581523933167089 : Int) * 380494873266841083936241 := by decide +kernel
  have hBridge19 : (q11EdgeS005G013082P03LogP0 * (q11EdgeS005G013082P03LogY ^ 2)) = q11EdgeS005G013082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P03LogY ^ 2) 0 q11EdgeS005G013082P03LogP0 q11EdgeS005G013082P03LogP1 q11EdgeS005G013082P03LogP0_exact hBridge19
theorem q11EdgeS005G013082P03LogP2_exact : (q11EdgeS005G013082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G013082P03LogP2 := by
  have hBridge1 : q11EdgeS005G013082P03LogP2 = N3.frac (20255810650490902547671390930993909992733921) (144776348582349457758208882861054014654553210081) := by simp only [q11EdgeS005G013082P03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082P03LogP1 = N3.frac (4500645581523933167089) (380494873266841083936241) := by simp only [q11EdgeS005G013082P03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082P03LogY = N3.frac (67086851033) (616842664921) := by simp only [q11EdgeS005G013082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (616842664921 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (616842664921 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (380494873266841083936241 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (67086851033 : Int) * (67086851033 : Int) * (380494873266841083936241 : Int) = (4500645581523933167089 : Int) * 616842664921 * 616842664921 := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082P03LogY * q11EdgeS005G013082P03LogY) = N3.frac (4500645581523933167089) (380494873266841083936241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P03LogY ^ 2) = (q11EdgeS005G013082P03LogY * q11EdgeS005G013082P03LogY) := pow_two q11EdgeS005G013082P03LogY
  have hBridge10 : (q11EdgeS005G013082P03LogY ^ 2) = N3.frac (4500645581523933167089) (380494873266841083936241) := hBridge9.trans hBridge8
  have hInt11 : (380494873266841083936241 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (380494873266841083936241 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (144776348582349457758208882861054014654553210081 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4500645581523933167089 : Int) * (4500645581523933167089 : Int) * (144776348582349457758208882861054014654553210081 : Int) = (20255810650490902547671390930993909992733921 : Int) * 380494873266841083936241 * 380494873266841083936241 := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082P03LogP1 * (q11EdgeS005G013082P03LogY ^ 2)) = N3.frac (20255810650490902547671390930993909992733921) (144776348582349457758208882861054014654553210081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (144776348582349457758208882861054014654553210081 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (144776348582349457758208882861054014654553210081 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (20255810650490902547671390930993909992733921 : Int) * 144776348582349457758208882861054014654553210081 = (20255810650490902547671390930993909992733921 : Int) * 144776348582349457758208882861054014654553210081 := by decide +kernel
  have hBridge19 : (q11EdgeS005G013082P03LogP1 * (q11EdgeS005G013082P03LogY ^ 2)) = q11EdgeS005G013082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P03LogY ^ 2) 1 q11EdgeS005G013082P03LogP1 q11EdgeS005G013082P03LogP2 q11EdgeS005G013082P03LogP1_exact hBridge19
theorem q11EdgeS005G013082P03LogP3_exact : (q11EdgeS005G013082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G013082P03LogP3 := by
  have hBridge1 : q11EdgeS005G013082P03LogP3 = N3.frac (91164224704317307057945683258084747599223135170517589207211125969) (55086658405877064755373750957439273075991397032147335906334109682445521) := by simp only [q11EdgeS005G013082P03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082P03LogP2 = N3.frac (20255810650490902547671390930993909992733921) (144776348582349457758208882861054014654553210081) := by simp only [q11EdgeS005G013082P03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082P03LogY = N3.frac (67086851033) (616842664921) := by simp only [q11EdgeS005G013082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (616842664921 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (616842664921 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (380494873266841083936241 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (67086851033 : Int) * (67086851033 : Int) * (380494873266841083936241 : Int) = (4500645581523933167089 : Int) * 616842664921 * 616842664921 := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082P03LogY * q11EdgeS005G013082P03LogY) = N3.frac (4500645581523933167089) (380494873266841083936241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P03LogY ^ 2) = (q11EdgeS005G013082P03LogY * q11EdgeS005G013082P03LogY) := pow_two q11EdgeS005G013082P03LogY
  have hBridge10 : (q11EdgeS005G013082P03LogY ^ 2) = N3.frac (4500645581523933167089) (380494873266841083936241) := hBridge9.trans hBridge8
  have hInt11 : (144776348582349457758208882861054014654553210081 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (380494873266841083936241 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (55086658405877064755373750957439273075991397032147335906334109682445521 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (20255810650490902547671390930993909992733921 : Int) * (4500645581523933167089 : Int) * (55086658405877064755373750957439273075991397032147335906334109682445521 : Int) = (91164224704317307057945683258084747599223135170517589207211125969 : Int) * 144776348582349457758208882861054014654553210081 * 380494873266841083936241 := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082P03LogP2 * (q11EdgeS005G013082P03LogY ^ 2)) = N3.frac (91164224704317307057945683258084747599223135170517589207211125969) (55086658405877064755373750957439273075991397032147335906334109682445521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (55086658405877064755373750957439273075991397032147335906334109682445521 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (55086658405877064755373750957439273075991397032147335906334109682445521 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (91164224704317307057945683258084747599223135170517589207211125969 : Int) * 55086658405877064755373750957439273075991397032147335906334109682445521 = (91164224704317307057945683258084747599223135170517589207211125969 : Int) * 55086658405877064755373750957439273075991397032147335906334109682445521 := by decide +kernel
  have hBridge19 : (q11EdgeS005G013082P03LogP2 * (q11EdgeS005G013082P03LogY ^ 2)) = q11EdgeS005G013082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P03LogY ^ 2) 2 q11EdgeS005G013082P03LogP2 q11EdgeS005G013082P03LogP3 q11EdgeS005G013082P03LogP2_exact hBridge19
theorem q11EdgeS005G013082P03LogP4_exact : (q11EdgeS005G013082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G013082P03LogP4 := by
  have hBridge1 : q11EdgeS005G013082P03LogP4 = N3.frac (410297865108540680606709571551989976477488348312181835834097271999129402895015904034241) (20960191108837959847158389114846295373152924467313665639649379436775813146100535095341720026561) := by simp only [q11EdgeS005G013082P03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082P03LogP3 = N3.frac (91164224704317307057945683258084747599223135170517589207211125969) (55086658405877064755373750957439273075991397032147335906334109682445521) := by simp only [q11EdgeS005G013082P03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082P03LogY = N3.frac (67086851033) (616842664921) := by simp only [q11EdgeS005G013082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (616842664921 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (616842664921 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (380494873266841083936241 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (67086851033 : Int) * (67086851033 : Int) * (380494873266841083936241 : Int) = (4500645581523933167089 : Int) * 616842664921 * 616842664921 := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082P03LogY * q11EdgeS005G013082P03LogY) = N3.frac (4500645581523933167089) (380494873266841083936241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P03LogY ^ 2) = (q11EdgeS005G013082P03LogY * q11EdgeS005G013082P03LogY) := pow_two q11EdgeS005G013082P03LogY
  have hBridge10 : (q11EdgeS005G013082P03LogY ^ 2) = N3.frac (4500645581523933167089) (380494873266841083936241) := hBridge9.trans hBridge8
  have hInt11 : (55086658405877064755373750957439273075991397032147335906334109682445521 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (380494873266841083936241 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (20960191108837959847158389114846295373152924467313665639649379436775813146100535095341720026561 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (91164224704317307057945683258084747599223135170517589207211125969 : Int) * (4500645581523933167089 : Int) * (20960191108837959847158389114846295373152924467313665639649379436775813146100535095341720026561 : Int) = (410297865108540680606709571551989976477488348312181835834097271999129402895015904034241 : Int) * 55086658405877064755373750957439273075991397032147335906334109682445521 * 380494873266841083936241 := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082P03LogP3 * (q11EdgeS005G013082P03LogY ^ 2)) = N3.frac (410297865108540680606709571551989976477488348312181835834097271999129402895015904034241) (20960191108837959847158389114846295373152924467313665639649379436775813146100535095341720026561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20960191108837959847158389114846295373152924467313665639649379436775813146100535095341720026561 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (20960191108837959847158389114846295373152924467313665639649379436775813146100535095341720026561 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (410297865108540680606709571551989976477488348312181835834097271999129402895015904034241 : Int) * 20960191108837959847158389114846295373152924467313665639649379436775813146100535095341720026561 = (410297865108540680606709571551989976477488348312181835834097271999129402895015904034241 : Int) * 20960191108837959847158389114846295373152924467313665639649379436775813146100535095341720026561 := by decide +kernel
  have hBridge19 : (q11EdgeS005G013082P03LogP3 * (q11EdgeS005G013082P03LogY ^ 2)) = q11EdgeS005G013082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P03LogY ^ 2) 3 q11EdgeS005G013082P03LogP3 q11EdgeS005G013082P03LogP4 q11EdgeS005G013082P03LogP3_exact hBridge19
theorem q11EdgeS005G013082P03LogP5_exact : (q11EdgeS005G013082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G013082P03LogP5 := by
  have hBridge1 : q11EdgeS005G013082P03LogP5 = N3.frac (1846605273709456359447492859689135947236146246206443070358494333275253636680420881925953997312705379030294449) (7975245259606068824616713038193842961732723823951931774654098189510966333815416207711618740546688226921153304950497201) := by simp only [q11EdgeS005G013082P03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082P03LogP4 = N3.frac (410297865108540680606709571551989976477488348312181835834097271999129402895015904034241) (20960191108837959847158389114846295373152924467313665639649379436775813146100535095341720026561) := by simp only [q11EdgeS005G013082P03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082P03LogY = N3.frac (67086851033) (616842664921) := by simp only [q11EdgeS005G013082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (616842664921 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (616842664921 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (380494873266841083936241 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (67086851033 : Int) * (67086851033 : Int) * (380494873266841083936241 : Int) = (4500645581523933167089 : Int) * 616842664921 * 616842664921 := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082P03LogY * q11EdgeS005G013082P03LogY) = N3.frac (4500645581523933167089) (380494873266841083936241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P03LogY ^ 2) = (q11EdgeS005G013082P03LogY * q11EdgeS005G013082P03LogY) := pow_two q11EdgeS005G013082P03LogY
  have hBridge10 : (q11EdgeS005G013082P03LogY ^ 2) = N3.frac (4500645581523933167089) (380494873266841083936241) := hBridge9.trans hBridge8
  have hInt11 : (20960191108837959847158389114846295373152924467313665639649379436775813146100535095341720026561 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (380494873266841083936241 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (7975245259606068824616713038193842961732723823951931774654098189510966333815416207711618740546688226921153304950497201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (410297865108540680606709571551989976477488348312181835834097271999129402895015904034241 : Int) * (4500645581523933167089 : Int) * (7975245259606068824616713038193842961732723823951931774654098189510966333815416207711618740546688226921153304950497201 : Int) = (1846605273709456359447492859689135947236146246206443070358494333275253636680420881925953997312705379030294449 : Int) * 20960191108837959847158389114846295373152924467313665639649379436775813146100535095341720026561 * 380494873266841083936241 := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082P03LogP4 * (q11EdgeS005G013082P03LogY ^ 2)) = N3.frac (1846605273709456359447492859689135947236146246206443070358494333275253636680420881925953997312705379030294449) (7975245259606068824616713038193842961732723823951931774654098189510966333815416207711618740546688226921153304950497201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7975245259606068824616713038193842961732723823951931774654098189510966333815416207711618740546688226921153304950497201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (7975245259606068824616713038193842961732723823951931774654098189510966333815416207711618740546688226921153304950497201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1846605273709456359447492859689135947236146246206443070358494333275253636680420881925953997312705379030294449 : Int) * 7975245259606068824616713038193842961732723823951931774654098189510966333815416207711618740546688226921153304950497201 = (1846605273709456359447492859689135947236146246206443070358494333275253636680420881925953997312705379030294449 : Int) * 7975245259606068824616713038193842961732723823951931774654098189510966333815416207711618740546688226921153304950497201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G013082P03LogP4 * (q11EdgeS005G013082P03LogY ^ 2)) = q11EdgeS005G013082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P03LogY ^ 2) 4 q11EdgeS005G013082P03LogP4 q11EdgeS005G013082P03LogP5 q11EdgeS005G013082P03LogP4_exact hBridge19
theorem q11EdgeS005G013082P03LogP6_exact : (q11EdgeS005G013082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G013082P03LogP6 := by
  have hBridge1 : q11EdgeS005G013082P03LogP6 = N3.frac (8310915865939257991477551518102719654814253263300078117291150076439314731226278867715905480439668935087389901354788207340786188961) (3034539934325786277182446656777116676546278062770993948760517609898897135203745435333155807607932469607667347583831939544257898883467132961441) := by simp only [q11EdgeS005G013082P03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082P03LogP5 = N3.frac (1846605273709456359447492859689135947236146246206443070358494333275253636680420881925953997312705379030294449) (7975245259606068824616713038193842961732723823951931774654098189510966333815416207711618740546688226921153304950497201) := by simp only [q11EdgeS005G013082P03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082P03LogY = N3.frac (67086851033) (616842664921) := by simp only [q11EdgeS005G013082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (616842664921 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (616842664921 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (380494873266841083936241 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (67086851033 : Int) * (67086851033 : Int) * (380494873266841083936241 : Int) = (4500645581523933167089 : Int) * 616842664921 * 616842664921 := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082P03LogY * q11EdgeS005G013082P03LogY) = N3.frac (4500645581523933167089) (380494873266841083936241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P03LogY ^ 2) = (q11EdgeS005G013082P03LogY * q11EdgeS005G013082P03LogY) := pow_two q11EdgeS005G013082P03LogY
  have hBridge10 : (q11EdgeS005G013082P03LogY ^ 2) = N3.frac (4500645581523933167089) (380494873266841083936241) := hBridge9.trans hBridge8
  have hInt11 : (7975245259606068824616713038193842961732723823951931774654098189510966333815416207711618740546688226921153304950497201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (380494873266841083936241 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3034539934325786277182446656777116676546278062770993948760517609898897135203745435333155807607932469607667347583831939544257898883467132961441 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1846605273709456359447492859689135947236146246206443070358494333275253636680420881925953997312705379030294449 : Int) * (4500645581523933167089 : Int) * (3034539934325786277182446656777116676546278062770993948760517609898897135203745435333155807607932469607667347583831939544257898883467132961441 : Int) = (8310915865939257991477551518102719654814253263300078117291150076439314731226278867715905480439668935087389901354788207340786188961 : Int) * 7975245259606068824616713038193842961732723823951931774654098189510966333815416207711618740546688226921153304950497201 * 380494873266841083936241 := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082P03LogP5 * (q11EdgeS005G013082P03LogY ^ 2)) = N3.frac (8310915865939257991477551518102719654814253263300078117291150076439314731226278867715905480439668935087389901354788207340786188961) (3034539934325786277182446656777116676546278062770993948760517609898897135203745435333155807607932469607667347583831939544257898883467132961441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3034539934325786277182446656777116676546278062770993948760517609898897135203745435333155807607932469607667347583831939544257898883467132961441 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3034539934325786277182446656777116676546278062770993948760517609898897135203745435333155807607932469607667347583831939544257898883467132961441 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8310915865939257991477551518102719654814253263300078117291150076439314731226278867715905480439668935087389901354788207340786188961 : Int) * 3034539934325786277182446656777116676546278062770993948760517609898897135203745435333155807607932469607667347583831939544257898883467132961441 = (8310915865939257991477551518102719654814253263300078117291150076439314731226278867715905480439668935087389901354788207340786188961 : Int) * 3034539934325786277182446656777116676546278062770993948760517609898897135203745435333155807607932469607667347583831939544257898883467132961441 := by decide +kernel
  have hBridge19 : (q11EdgeS005G013082P03LogP5 * (q11EdgeS005G013082P03LogY ^ 2)) = q11EdgeS005G013082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P03LogY ^ 2) 5 q11EdgeS005G013082P03LogP5 q11EdgeS005G013082P03LogP6 q11EdgeS005G013082P03LogP5_exact hBridge19
def q11EdgeS005G013082P03LogPositive : QI := ⟨((240112075577 : Rat) / 1099511627776), ((240112075581 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G013082P03LogPositive_exact : logPos q11EdgeS005G013082P03LogArgument q11EdgeS005G013082P03LogK = q11EdgeS005G013082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G013082P03LogArgument q11EdgeS005G013082P03LogK q11EdgeS005G013082P03LogDown q11EdgeS005G013082P03LogUp q11EdgeS005G013082P03LogY q11EdgeS005G013082P03LogH0 q11EdgeS005G013082P03LogP6 q11EdgeS005G013082P03LogPositive
    q11EdgeS005G013082P03LogDown_exact q11EdgeS005G013082P03LogUp_exact q11EdgeS005G013082P03LogY_exact q11EdgeS005G013082P03LogH0_exact q11EdgeS005G013082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G013082P03LogDown = N3.frac (341964757977) (274877906944) := by simp only [q11EdgeS005G013082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G013082P03LogUp = N3.frac (1367859031909) (1099511627776) := by simp only [q11EdgeS005G013082P03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G013082P03LogY = N3.frac (67086851033) (616842664921) := by simp only [q11EdgeS005G013082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G013082P03LogH0 = N3.frac (3963422986756683163061139864865618464780110253414317816096530723521979330657727331982562921689284993115651161145508632564) (3947746403505004068185272953905952266057698292856206228453778603807928335238631022817251276570610672325970885950496114495) := by simp only [q11EdgeS005G013082P03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G013082P03LogP6 = N3.frac (8310915865939257991477551518102719654814253263300078117291150076439314731226278867715905480439668935087389901354788207340786188961) (3034539934325786277182446656777116676546278062770993948760517609898897135203745435333155807607932469607667347583831939544257898883467132961441) := by simp only [q11EdgeS005G013082P03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 274877906944 < (341964757977 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G013082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (616842664921 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 616842664921 ≤ (67086851033 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G013082P03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (616842664921 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3947746403505004068185272953905952266057698292856206228453778603807928335238631022817251276570610672325970885950496114495 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2435138411970320084378350161253133191799249429712814546613387331245013152736784232582417234611904696945915386888363381347151736129895 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (67086851033 : Int) * (3963422986756683163061139864865618464780110253414317816096530723521979330657727331982562921689284993115651161145508632564 : Int) * (2435138411970320084378350161253133191799249429712814546613387331245013152736784232582417234611904696945915386888363381347151736129895 : Int) = (265893567493313535177461938385417496510117413672122218957785846197026736457140003431046735280918307045432119988562215269836600838612 : Int) * 616842664921 * 3947746403505004068185272953905952266057698292856206228453778603807928335238631022817251276570610672325970885950496114495 := by decide +kernel
  have hBridge21 : (q11EdgeS005G013082P03LogY * q11EdgeS005G013082P03LogH0) = N3.frac (265893567493313535177461938385417496510117413672122218957785846197026736457140003431046735280918307045432119988562215269836600838612) (2435138411970320084378350161253133191799249429712814546613387331245013152736784232582417234611904696945915386888363381347151736129895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (2435138411970320084378350161253133191799249429712814546613387331245013152736784232582417234611904696945915386888363381347151736129895 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2435138411970320084378350161253133191799249429712814546613387331245013152736784232582417234611904696945915386888363381347151736129895 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (265893567493313535177461938385417496510117413672122218957785846197026736457140003431046735280918307045432119988562215269836600838612 : Int) * (2435138411970320084378350161253133191799249429712814546613387331245013152736784232582417234611904696945915386888363381347151736129895 : Int) = (531787134986627070354923876770834993020234827344244437915571692394053472914280006862093470561836614090864239977124430539673201677224 : Int) * 1 * 2435138411970320084378350161253133191799249429712814546613387331245013152736784232582417234611904696945915386888363381347151736129895 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G013082P03LogY * q11EdgeS005G013082P03LogH0)) = N3.frac (531787134986627070354923876770834993020234827344244437915571692394053472914280006862093470561836614090864239977124430539673201677224) (2435138411970320084378350161253133191799249429712814546613387331245013152736784232582417234611904696945915386888363381347151736129895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (616842664921 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (3034539934325786277182446656777116676546278062770993948760517609898897135203745435333155807607932469607667347583831939544257898883467132961441 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1871833699898714330625911971089323675891356938623541225093402607317385198257930778631393101833785030891798366018086484041476204570582016724050705176311161 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (67086851033 : Int) * (8310915865939257991477551518102719654814253263300078117291150076439314731226278867715905480439668935087389901354788207340786188961 : Int) * (1871833699898714330625911971089323675891356938623541225093402607317385198257930778631393101833785030891798366018086484041476204570582016724050705176311161 : Int) = (557553174646063199500809282258540156274684989960146466631974486667330870438379803813372863930964365192045473148977241347136440123930396046713 : Int) * 616842664921 * 3034539934325786277182446656777116676546278062770993948760517609898897135203745435333155807607932469607667347583831939544257898883467132961441 := by decide +kernel
  have hBridge31 : (q11EdgeS005G013082P03LogY * q11EdgeS005G013082P03LogP6) = N3.frac (557553174646063199500809282258540156274684989960146466631974486667330870438379803813372863930964365192045473148977241347136440123930396046713) (1871833699898714330625911971089323675891356938623541225093402607317385198257930778631393101833785030891798366018086484041476204570582016724050705176311161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (616842664921 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (616842664921 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (380494873266841083936241 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (67086851033 : Int) * (67086851033 : Int) * (380494873266841083936241 : Int) = (4500645581523933167089 : Int) * 616842664921 * 616842664921 := by decide +kernel
  have hBridge36 : (q11EdgeS005G013082P03LogY * q11EdgeS005G013082P03LogY) = N3.frac (4500645581523933167089) (380494873266841083936241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G013082P03LogY ^ 2) = (q11EdgeS005G013082P03LogY * q11EdgeS005G013082P03LogY) := pow_two q11EdgeS005G013082P03LogY
  have hBridge38 : (q11EdgeS005G013082P03LogY ^ 2) = N3.frac (4500645581523933167089) (380494873266841083936241) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (380494873266841083936241 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (380494873266841083936241 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 380494873266841083936241 - (4500645581523933167089 : Int) * 1) * (380494873266841083936241 : Int) = (375994227685317150769152 : Int) * 1 * 380494873266841083936241 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G013082P03LogY ^ 2)) = N3.frac (375994227685317150769152) (380494873266841083936241) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1871833699898714330625911971089323675891356938623541225093402607317385198257930778631393101833785030891798366018086484041476204570582016724050705176311161 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (380494873266841083936241 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1849692902051778111693797513279642936425082786479788746458472158361941737009734505340335775376774013980185819230909663461724864652564650561982067367739392 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (375994227685317150769152 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (557553174646063199500809282258540156274684989960146466631974486667330870438379803813372863930964365192045473148977241347136440123930396046713 : Int) * 380494873266841083936241 * (1849692902051778111693797513279642936425082786479788746458472158361941737009734505340335775376774013980185819230909663461724864652564650561982067367739392 : Int) = (557553174646063199500809282258540156274684989960146466631974486667330870438379803813372863930964365192045473148977241347136440123930396046713 : Int) * 1871833699898714330625911971089323675891356938623541225093402607317385198257930778631393101833785030891798366018086484041476204570582016724050705176311161 * (375994227685317150769152 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G013082P03LogY * q11EdgeS005G013082P03LogP6) / ((1 : Rat) - (q11EdgeS005G013082P03LogY ^ 2))) = N3.frac (557553174646063199500809282258540156274684989960146466631974486667330870438379803813372863930964365192045473148977241347136440123930396046713) (1849692902051778111693797513279642936425082786479788746458472158361941737009734505340335775376774013980185819230909663461724864652564650561982067367739392) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (1849692902051778111693797513279642936425082786479788746458472158361941737009734505340335775376774013980185819230909663461724864652564650561982067367739392 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (924846451025889055846898756639821468212541393239894373229236079180970868504867252670167887688387006990092909615454831730862432326282325280991033683869696 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (557553174646063199500809282258540156274684989960146466631974486667330870438379803813372863930964365192045473148977241347136440123930396046713 : Int) * (924846451025889055846898756639821468212541393239894373229236079180970868504867252670167887688387006990092909615454831730862432326282325280991033683869696 : Int) = (557553174646063199500809282258540156274684989960146466631974486667330870438379803813372863930964365192045473148977241347136440123930396046713 : Int) * 1 * 1849692902051778111693797513279642936425082786479788746458472158361941737009734505340335775376774013980185819230909663461724864652564650561982067367739392 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G013082P03LogY * q11EdgeS005G013082P03LogP6) / ((1 : Rat) - (q11EdgeS005G013082P03LogY ^ 2)))) = N3.frac (557553174646063199500809282258540156274684989960146466631974486667330870438379803813372863930964365192045473148977241347136440123930396046713) (924846451025889055846898756639821468212541393239894373229236079180970868504867252670167887688387006990092909615454831730862432326282325280991033683869696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G013082P03LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G013082P03LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G013082P03LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G013082P03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1367859031909 : Int) * 274877906944 - (341964757977 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge70 : (q11EdgeS005G013082P03LogUp - q11EdgeS005G013082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1367859031908 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (341964757977 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 274877906944 * (1367859031908 : Int) = (1 : Int) * 1099511627776 * (341964757977 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G013082P03LogUp - q11EdgeS005G013082P03LogDown) / q11EdgeS005G013082P03LogDown) = N3.frac (1) (1367859031908) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (2435138411970320084378350161253133191799249429712814546613387331245013152736784232582417234611904696945915386888363381347151736129895 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (924846451025889055846898756639821468212541393239894373229236079180970868504867252670167887688387006990092909615454831730862432326282325280991033683869696 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (152599664419271694214738294845570542255069329884582571582823953064860193303303096690577701468583856153365330086550047235592301333836583671363520557838499840 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((531787134986627070354923876770834993020234827344244437915571692394053472914280006862093470561836614090864239977124430539673201677224 : Int) * 924846451025889055846898756639821468212541393239894373229236079180970868504867252670167887688387006990092909615454831730862432326282325280991033683869696 - (557553174646063199500809282258540156274684989960146466631974486667330870438379803813372863930964365192045473148977241347136440123930396046713 : Int) * 2435138411970320084378350161253133191799249429712814546613387331245013152736784232582417234611904696945915386888363381347151736129895) * (152599664419271694214738294845570542255069329884582571582823953064860193303303096690577701468583856153365330086550047235592301333836583671363520557838499840 : Int) = (33324815518622061196200051090084610378154647452334035491808941626658348494512782038903519910590735066189972859096658384069587111336047802231067152658991363 : Int) * 2435138411970320084378350161253133191799249429712814546613387331245013152736784232582417234611904696945915386888363381347151736129895 * 924846451025889055846898756639821468212541393239894373229236079180970868504867252670167887688387006990092909615454831730862432326282325280991033683869696 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G013082P03LogY * q11EdgeS005G013082P03LogH0)) - ((2 : Rat) * ((q11EdgeS005G013082P03LogY * q11EdgeS005G013082P03LogP6) / ((1 : Rat) - (q11EdgeS005G013082P03LogY ^ 2))))) = N3.frac (33324815518622061196200051090084610378154647452334035491808941626658348494512782038903519910590735066189972859096658384069587111336047802231067152658991363) (152599664419271694214738294845570542255069329884582571582823953064860193303303096690577701468583856153365330086550047235592301333836583671363520557838499840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G013082P03LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (152599664419271694214738294845570542255069329884582571582823953064860193303303096690577701468583856153365330086550047235592301333836583671363520557838499840 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (152599664419271694214738294845570542255069329884582571582823953064860193303303096690577701468583856153365330086550047235592301333836583671363520557838499840 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((33324815518622061196200051090084610378154647452334035491808941626658348494512782038903519910590735066189972859096658384069587111336047802231067152658991363 : Int) * 1 + (0 : Int) * 152599664419271694214738294845570542255069329884582571582823953064860193303303096690577701468583856153365330086550047235592301333836583671363520557838499840) * (152599664419271694214738294845570542255069329884582571582823953064860193303303096690577701468583856153365330086550047235592301333836583671363520557838499840 : Int) = (33324815518622061196200051090084610378154647452334035491808941626658348494512782038903519910590735066189972859096658384069587111336047802231067152658991363 : Int) * 152599664419271694214738294845570542255069329884582571582823953064860193303303096690577701468583856153365330086550047235592301333836583671363520557838499840 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G013082P03LogY * q11EdgeS005G013082P03LogH0)) - ((2 : Rat) * ((q11EdgeS005G013082P03LogY * q11EdgeS005G013082P03LogP6) / ((1 : Rat) - (q11EdgeS005G013082P03LogY ^ 2))))) + ((q11EdgeS005G013082P03LogK : Rat) * L2.lo)) = N3.frac (33324815518622061196200051090084610378154647452334035491808941626658348494512782038903519910590735066189972859096658384069587111336047802231067152658991363) (152599664419271694214738294845570542255069329884582571582823953064860193303303096690577701468583856153365330086550047235592301333836583671363520557838499840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (2435138411970320084378350161253133191799249429712814546613387331245013152736784232582417234611904696945915386888363381347151736129895 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (924846451025889055846898756639821468212541393239894373229236079180970868504867252670167887688387006990092909615454831730862432326282325280991033683869696 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (152599664419271694214738294845570542255069329884582571582823953064860193303303096690577701468583856153365330086550047235592301333836583671363520557838499840 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((531787134986627070354923876770834993020234827344244437915571692394053472914280006862093470561836614090864239977124430539673201677224 : Int) * 924846451025889055846898756639821468212541393239894373229236079180970868504867252670167887688387006990092909615454831730862432326282325280991033683869696 + (557553174646063199500809282258540156274684989960146466631974486667330870438379803813372863930964365192045473148977241347136440123930396046713 : Int) * 2435138411970320084378350161253133191799249429712814546613387331245013152736784232582417234611904696945915386888363381347151736129895) * (152599664419271694214738294845570542255069329884582571582823953064860193303303096690577701468583856153365330086550047235592301333836583671363520557838499840 : Int) = (33324815518806053743833251945919877441299965703904681538495789960646900075113001226148185245849148111287191099610033390208749600980602827471964183354406653 : Int) * 2435138411970320084378350161253133191799249429712814546613387331245013152736784232582417234611904696945915386888363381347151736129895 * 924846451025889055846898756639821468212541393239894373229236079180970868504867252670167887688387006990092909615454831730862432326282325280991033683869696 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G013082P03LogY * q11EdgeS005G013082P03LogH0)) + ((2 : Rat) * ((q11EdgeS005G013082P03LogY * q11EdgeS005G013082P03LogP6) / ((1 : Rat) - (q11EdgeS005G013082P03LogY ^ 2))))) = N3.frac (33324815518806053743833251945919877441299965703904681538495789960646900075113001226148185245849148111287191099610033390208749600980602827471964183354406653) (152599664419271694214738294845570542255069329884582571582823953064860193303303096690577701468583856153365330086550047235592301333836583671363520557838499840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (152599664419271694214738294845570542255069329884582571582823953064860193303303096690577701468583856153365330086550047235592301333836583671363520557838499840 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1367859031908 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (152599664419271694214738294845570542255069329884582571582823953064860193303303096690577701468583856153365330086550047235592301333836583671363520557838499840 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((33324815518806053743833251945919877441299965703904681538495789960646900075113001226148185245849148111287191099610033390208749600980602827471964183354406653 : Int) * 1367859031908 + (1 : Int) * 152599664419271694214738294845570542255069329884582571582823953064860193303303096690577701468583856153365330086550047235592301333836583671363520557838499840) * (152599664419271694214738294845570542255069329884582571582823953064860193303303096690577701468583856153365330086550047235592301333836583671363520557838499840 : Int) = (33324815518917614702133474875893818501918830060558653503274063978244954113976767097658524885050747467524896592150316031995082485523002754185857736772155133 : Int) * 152599664419271694214738294845570542255069329884582571582823953064860193303303096690577701468583856153365330086550047235592301333836583671363520557838499840 * 1367859031908 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G013082P03LogY * q11EdgeS005G013082P03LogH0)) + ((2 : Rat) * ((q11EdgeS005G013082P03LogY * q11EdgeS005G013082P03LogP6) / ((1 : Rat) - (q11EdgeS005G013082P03LogY ^ 2))))) + ((q11EdgeS005G013082P03LogUp - q11EdgeS005G013082P03LogDown) / q11EdgeS005G013082P03LogDown)) = N3.frac (33324815518917614702133474875893818501918830060558653503274063978244954113976767097658524885050747467524896592150316031995082485523002754185857736772155133) (152599664419271694214738294845570542255069329884582571582823953064860193303303096690577701468583856153365330086550047235592301333836583671363520557838499840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G013082P03LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (152599664419271694214738294845570542255069329884582571582823953064860193303303096690577701468583856153365330086550047235592301333836583671363520557838499840 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (152599664419271694214738294845570542255069329884582571582823953064860193303303096690577701468583856153365330086550047235592301333836583671363520557838499840 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((33324815518917614702133474875893818501918830060558653503274063978244954113976767097658524885050747467524896592150316031995082485523002754185857736772155133 : Int) * 1 + (0 : Int) * 152599664419271694214738294845570542255069329884582571582823953064860193303303096690577701468583856153365330086550047235592301333836583671363520557838499840) * (152599664419271694214738294845570542255069329884582571582823953064860193303303096690577701468583856153365330086550047235592301333836583671363520557838499840 : Int) = (33324815518917614702133474875893818501918830060558653503274063978244954113976767097658524885050747467524896592150316031995082485523002754185857736772155133 : Int) * 152599664419271694214738294845570542255069329884582571582823953064860193303303096690577701468583856153365330086550047235592301333836583671363520557838499840 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G013082P03LogY * q11EdgeS005G013082P03LogH0)) + ((2 : Rat) * ((q11EdgeS005G013082P03LogY * q11EdgeS005G013082P03LogP6) / ((1 : Rat) - (q11EdgeS005G013082P03LogY ^ 2))))) + ((q11EdgeS005G013082P03LogUp - q11EdgeS005G013082P03LogDown) / q11EdgeS005G013082P03LogDown)) + ((q11EdgeS005G013082P03LogK : Rat) * L2.hi)) = N3.frac (33324815518917614702133474875893818501918830060558653503274063978244954113976767097658524885050747467524896592150316031995082485523002754185857736772155133) (152599664419271694214738294845570542255069329884582571582823953064860193303303096690577701468583856153365330086550047235592301333836583671363520557838499840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (152599664419271694214738294845570542255069329884582571582823953064860193303303096690577701468583856153365330086550047235592301333836583671363520557838499840 : Nat) := by decide +kernel
  have hInt113 : (240112075577 : Int) * 152599664419271694214738294845570542255069329884582571582823953064860193303303096690577701468583856153365330086550047235592301333836583671363520557838499840 ≤ (33324815518622061196200051090084610378154647452334035491808941626658348494512782038903519910590735066189972859096658384069587111336047802231067152658991363 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (33324815518622061196200051090084610378154647452334035491808941626658348494512782038903519910590735066189972859096658384069587111336047802231067152658991363 : Int) * 1099511627776 < ((240112075577 : Int)+1) * 152599664419271694214738294845570542255069329884582571582823953064860193303303096690577701468583856153365330086550047235592301333836583671363520557838499840 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G013082P03LogY * q11EdgeS005G013082P03LogH0)) - ((2 : Rat) * ((q11EdgeS005G013082P03LogY * q11EdgeS005G013082P03LogP6) / ((1 : Rat) - (q11EdgeS005G013082P03LogY ^ 2))))) + ((q11EdgeS005G013082P03LogK : Rat) * L2.lo))) = N3.frac (240112075577) 1099511627776 := root129_rdn_cert (240112075577 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (152599664419271694214738294845570542255069329884582571582823953064860193303303096690577701468583856153365330086550047235592301333836583671363520557838499840 : Nat) := by decide +kernel
  have hInt117 : ((240112075581 : Int)-1) * 152599664419271694214738294845570542255069329884582571582823953064860193303303096690577701468583856153365330086550047235592301333836583671363520557838499840 < (33324815518917614702133474875893818501918830060558653503274063978244954113976767097658524885050747467524896592150316031995082485523002754185857736772155133 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (33324815518917614702133474875893818501918830060558653503274063978244954113976767097658524885050747467524896592150316031995082485523002754185857736772155133 : Int) * 1099511627776 ≤ (240112075581 : Int) * 152599664419271694214738294845570542255069329884582571582823953064860193303303096690577701468583856153365330086550047235592301333836583671363520557838499840 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G013082P03LogY * q11EdgeS005G013082P03LogH0)) + ((2 : Rat) * ((q11EdgeS005G013082P03LogY * q11EdgeS005G013082P03LogP6) / ((1 : Rat) - (q11EdgeS005G013082P03LogY ^ 2))))) + ((q11EdgeS005G013082P03LogUp - q11EdgeS005G013082P03LogDown) / q11EdgeS005G013082P03LogDown)) + ((q11EdgeS005G013082P03LogK : Rat) * L2.hi))) = N3.frac (240112075581) 1099511627776 := root129_rup_cert (240112075581 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G013082P03LogPositive.lo = N3.frac (240112075577) (1099511627776) := by simp only [q11EdgeS005G013082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G013082P03LogPositive.hi = N3.frac (240112075581) (1099511627776) := by simp only [q11EdgeS005G013082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (240112075577 : Int) * 1099511627776 = (240112075577 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G013082P03LogY * q11EdgeS005G013082P03LogH0)) - ((2 : Rat) * ((q11EdgeS005G013082P03LogY * q11EdgeS005G013082P03LogP6) / ((1 : Rat) - (q11EdgeS005G013082P03LogY ^ 2))))) + ((q11EdgeS005G013082P03LogK : Rat) * L2.lo))) = q11EdgeS005G013082P03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (240112075581 : Int) * 1099511627776 = (240112075581 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G013082P03LogY * q11EdgeS005G013082P03LogH0)) + ((2 : Rat) * ((q11EdgeS005G013082P03LogY * q11EdgeS005G013082P03LogP6) / ((1 : Rat) - (q11EdgeS005G013082P03LogY ^ 2))))) + ((q11EdgeS005G013082P03LogUp - q11EdgeS005G013082P03LogDown) / q11EdgeS005G013082P03LogDown)) + ((q11EdgeS005G013082P03LogK : Rat) * L2.hi))) = q11EdgeS005G013082P03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G013082P03LogValue : QI := ⟨((240112075577 : Rat) / 1099511627776), ((240112075581 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G013082P03LogValue_exact : logI q11EdgeS005G013082P03LogArgument = q11EdgeS005G013082P03LogValue := by
  refine q11LogI082_exact q11EdgeS005G013082P03LogArgument q11EdgeS005G013082P03LogK q11EdgeS005G013082P03LogPositive q11EdgeS005G013082P03LogValue q11EdgeS005G013082P03LogK_exact q11EdgeS005G013082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G013082P03LogArgument = N3.frac (3530313928819718751026247002550781066321) (2837734827849683363631144780309001562500) := by simp only [q11EdgeS005G013082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (2837734827849683363631144780309001562500 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 2837734827849683363631144780309001562500 < (3530313928819718751026247002550781066321 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G013082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G013082P03LogPositive.lo = N3.frac (240112075577) (1099511627776) := by simp only [q11EdgeS005G013082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G013082P03LogPositive.hi = N3.frac (240112075581) (1099511627776) := by simp only [q11EdgeS005G013082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G013082P03LogValue.lo = N3.frac (240112075577) (1099511627776) := by simp only [q11EdgeS005G013082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G013082P03LogValue.hi = N3.frac (240112075581) (1099511627776) := by simp only [q11EdgeS005G013082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (240112075577 : Int) * 1099511627776 = (240112075577 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G013082P03LogPositive.lo = q11EdgeS005G013082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (240112075581 : Int) * 1099511627776 = (240112075581 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G013082P03LogPositive.hi = q11EdgeS005G013082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G013082P03AtanMagnitude : Rat := ((8638384678205211639 : Rat) / 58785136207812500000)
def q11EdgeS005G013082P03AtanReduced : Rat := ((8638384678205211639 : Rat) / 58785136207812500000)
def q11EdgeS005G013082P03AtanRatio : Rat := ((-24231597494991653444 : Rat) / 243778929509455211639)
def q11EdgeS005G013082P03AtanDown : Rat := ((-54645664535 : Rat) / 549755813888)
def q11EdgeS005G013082P03AtanUp : Rat := ((-109291329069 : Rat) / 1099511627776)
def q11EdgeS005G013082P03AtanIndex : Nat := 1
theorem q11EdgeS005G013082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G013082P03AtanArgument = q11EdgeS005G013082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS005G013082P03AtanArgument = N3.frac (8638384678205211639) (58785136207812500000) := by simp only [q11EdgeS005G013082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (58785136207812500000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 58785136207812500000 ≤ (8638384678205211639 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G013082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G013082P03AtanMagnitude = N3.frac (8638384678205211639) (58785136207812500000) := by simp only [q11EdgeS005G013082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (58785136207812500000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (58785136207812500000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (8638384678205211639 : Int) * 58785136207812500000 = (8638384678205211639 : Int) * 58785136207812500000 := by decide +kernel
  have hBridge11 : q11EdgeS005G013082P03AtanArgument = q11EdgeS005G013082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G013082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS005G013082P03AtanMagnitude = q11EdgeS005G013082P03AtanReduced := by
  have hBridge1 : q11EdgeS005G013082P03AtanMagnitude = N3.frac (8638384678205211639) (58785136207812500000) := by simp only [q11EdgeS005G013082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (58785136207812500000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (8638384678205211639 : Int) * 1 ≤ (1 : Int) * 58785136207812500000 := by decide +kernel
  have hBridge6 : q11EdgeS005G013082P03AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G013082P03AtanReduced = N3.frac (8638384678205211639) (58785136207812500000) := by simp only [q11EdgeS005G013082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (58785136207812500000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (58785136207812500000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (8638384678205211639 : Int) * 58785136207812500000 = (8638384678205211639 : Int) * 58785136207812500000 := by decide +kernel
  have hBridge11 : q11EdgeS005G013082P03AtanMagnitude = q11EdgeS005G013082P03AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G013082P03AtanIndex_exact : atIdx q11EdgeS005G013082P03AtanReduced = q11EdgeS005G013082P03AtanIndex := by
  have hBridge1 : q11EdgeS005G013082P03AtanReduced = N3.frac (8638384678205211639) (58785136207812500000) := by simp only [q11EdgeS005G013082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (58785136207812500000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 58785136207812500000 ≤ (8638384678205211639 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G013082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (58785136207812500000 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (8638384678205211639 : Int) * 8 < (3 : Int) * 58785136207812500000 := by decide +kernel
  have hBridge25 : q11EdgeS005G013082P03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G013082P03AtanIndex]
theorem q11EdgeS005G013082P03AtanRatio_exact : (q11EdgeS005G013082P03AtanReduced - (q11EdgeS005G013082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS005G013082P03AtanReduced * ((q11EdgeS005G013082P03AtanIndex : Rat) / 4)) = q11EdgeS005G013082P03AtanRatio := by
  have hBridge1 : q11EdgeS005G013082P03AtanReduced = N3.frac (8638384678205211639) (58785136207812500000) := by simp only [q11EdgeS005G013082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G013082P03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G013082P03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G013082P03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G013082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (58785136207812500000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (58785136207812500000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((8638384678205211639 : Int) * 4 - (1 : Int) * 58785136207812500000) * (58785136207812500000 : Int) = (-6057899373747913361 : Int) * 58785136207812500000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G013082P03AtanReduced - ((q11EdgeS005G013082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-6057899373747913361) (58785136207812500000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (58785136207812500000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (235140544831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (8638384678205211639 : Int) * (1 : Int) * (235140544831250000000 : Int) = (8638384678205211639 : Int) * 58785136207812500000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G013082P03AtanReduced * ((q11EdgeS005G013082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (8638384678205211639) (235140544831250000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (235140544831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (235140544831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 235140544831250000000 + (8638384678205211639 : Int) * 1) * (235140544831250000000 : Int) = (243778929509455211639 : Int) * 1 * 235140544831250000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G013082P03AtanReduced * ((q11EdgeS005G013082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (243778929509455211639) (235140544831250000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (58785136207812500000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (235140544831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (243778929509455211639 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (243778929509455211639 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-6057899373747913361 : Int) * 235140544831250000000 * (243778929509455211639 : Int) = (-24231597494991653444 : Int) * 58785136207812500000 * (243778929509455211639 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G013082P03AtanReduced - ((q11EdgeS005G013082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G013082P03AtanReduced * ((q11EdgeS005G013082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-24231597494991653444) (243778929509455211639) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G013082P03AtanRatio = N3.frac (-24231597494991653444) (243778929509455211639) := by simp only [q11EdgeS005G013082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (243778929509455211639 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (243778929509455211639 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-24231597494991653444 : Int) * 243778929509455211639 = (-24231597494991653444 : Int) * 243778929509455211639 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G013082P03AtanReduced - ((q11EdgeS005G013082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G013082P03AtanReduced * ((q11EdgeS005G013082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G013082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G013082P03AtanDown_exact : rdn q11EdgeS005G013082P03AtanRatio = q11EdgeS005G013082P03AtanDown := by
  have hBridge1 : q11EdgeS005G013082P03AtanRatio = N3.frac (-24231597494991653444) (243778929509455211639) := by simp only [q11EdgeS005G013082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (243778929509455211639 : Nat) := by decide +kernel
  have hInt3 : (-109291329070 : Int) * 243778929509455211639 ≤ (-24231597494991653444 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-24231597494991653444 : Int) * 1099511627776 < ((-109291329070 : Int)+1) * 243778929509455211639 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G013082P03AtanRatio) = N3.frac (-109291329070) 1099511627776 := root129_rdn_cert (-109291329070 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G013082P03AtanDown = N3.frac (-54645664535) (549755813888) := by simp only [q11EdgeS005G013082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-109291329070 : Int) * 549755813888 = (-54645664535 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G013082P03AtanRatio) = q11EdgeS005G013082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G013082P03AtanUp_exact : rup q11EdgeS005G013082P03AtanRatio = q11EdgeS005G013082P03AtanUp := by
  have hBridge1 : q11EdgeS005G013082P03AtanRatio = N3.frac (-24231597494991653444) (243778929509455211639) := by simp only [q11EdgeS005G013082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (243778929509455211639 : Nat) := by decide +kernel
  have hInt3 : ((-109291329069 : Int)-1) * 243778929509455211639 < (-24231597494991653444 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-24231597494991653444 : Int) * 1099511627776 ≤ (-109291329069 : Int) * 243778929509455211639 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G013082P03AtanRatio) = N3.frac (-109291329069) 1099511627776 := root129_rup_cert (-109291329069 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G013082P03AtanUp = N3.frac (-109291329069) (1099511627776) := by simp only [q11EdgeS005G013082P03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-109291329069 : Int) * 1099511627776 = (-109291329069 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G013082P03AtanRatio) = q11EdgeS005G013082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G013082P03AtanH0 : Rat := ((22621248998792893933123231202673831359248874407132903610181923306002357683019196574206832382082119297308412832795888341 : Rat) / (9 * 2 ^ 390))
def q11EdgeS005G013082P03AtanH1 : Rat := ((24883747923540082591149105021688073646918009673442736525575044010621505587453213611620056664443 : Rat) / (9 * 2 ^ 312))
def q11EdgeS005G013082P03AtanH2 : Rat := ((246722736887386229183477078273607697063971002435639036011071455831094281 : Rat) / (45 * 2 ^ 234))
def q11EdgeS005G013082P03AtanH3 : Rat := ((815828185206776358230483255257485410092439778749 : Rat) / (63 * 2 ^ 156))
def q11EdgeS005G013082P03AtanH4 : Rat := ((299788242369816765413269 : Rat) / (9 * 2 ^ 78))
def q11EdgeS005G013082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G013082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G013082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G013082P03AtanP1 : Rat := ((2986148652471756766225 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G013082P03AtanP2 : Rat := ((8917083774658888767291880203879069300750625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G013082P03AtanP3 : Rat := ((26627737697675407057957083728668561919133144866192286815147640625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G013082P03AtanP4 : Rat := ((79514383044284815747812708183587134904266219646492250023139833790275942787188437890625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G013082P03AtanP5 : Rat := ((237441767779814207062747066135946169748565381229458205671980730015777186671876440296772698006490510244140625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G013082P03AtanP6 : Rat := ((709036414896203987765423579114044615124641863363470849139517528923193566995334037317218871729654491731743185416113516504150390625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G013082P03AtanH6_exact : hsum (-q11EdgeS005G013082P03AtanDown ^ 2) 6 0 = q11EdgeS005G013082P03AtanH6 := by
  have hBridge1 : q11EdgeS005G013082P03AtanDown = N3.frac (-54645664535) (549755813888) := by simp only [q11EdgeS005G013082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-54645664535 : Int) * (-54645664535 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2986148652471756766225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G013082P03AtanDown * q11EdgeS005G013082P03AtanDown) = N3.frac (2986148652471756766225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P03AtanDown ^ 2) = (q11EdgeS005G013082P03AtanDown * q11EdgeS005G013082P03AtanDown) := pow_two q11EdgeS005G013082P03AtanDown
  have hBridge8 : (q11EdgeS005G013082P03AtanDown ^ 2) = N3.frac (2986148652471756766225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082P03AtanDown ^ 2)) = N3.frac (-2986148652471756766225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2986148652471756766225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082P03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G013082P03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G013082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G013082P03AtanH5_exact : hsum (-q11EdgeS005G013082P03AtanDown ^ 2) 5 1 = q11EdgeS005G013082P03AtanH5 := by
  have hBridge1 : q11EdgeS005G013082P03AtanDown = N3.frac (-54645664535) (549755813888) := by simp only [q11EdgeS005G013082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-54645664535 : Int) * (-54645664535 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2986148652471756766225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G013082P03AtanDown * q11EdgeS005G013082P03AtanDown) = N3.frac (2986148652471756766225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P03AtanDown ^ 2) = (q11EdgeS005G013082P03AtanDown * q11EdgeS005G013082P03AtanDown) := pow_two q11EdgeS005G013082P03AtanDown
  have hBridge8 : (q11EdgeS005G013082P03AtanDown ^ 2) = N3.frac (2986148652471756766225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082P03AtanDown ^ 2)) = N3.frac (-2986148652471756766225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2986148652471756766225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082P03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G013082P03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G013082P03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G013082P03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-2986148652471756766225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G013082P03AtanDown ^ 2)) * q11EdgeS005G013082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G013082P03AtanDown ^ 2)) * q11EdgeS005G013082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G013082P03AtanDown ^ 2)) * q11EdgeS005G013082P03AtanH6)) = q11EdgeS005G013082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G013082P03AtanDown ^ 2) 5 0 q11EdgeS005G013082P03AtanH6 q11EdgeS005G013082P03AtanH5 q11EdgeS005G013082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_15edbd2015468a09 : q11EdgeS005G013082P03AtanH4 = N3.frac (299788242369816765413269) (((9 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G013082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P03AtanH4_exact : hsum (-q11EdgeS005G013082P03AtanDown ^ 2) 4 2 = q11EdgeS005G013082P03AtanH4 := by
  have hBridge1 : q11EdgeS005G013082P03AtanDown = N3.frac (-54645664535) (549755813888) := by simp only [q11EdgeS005G013082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-54645664535 : Int) * (-54645664535 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2986148652471756766225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G013082P03AtanDown * q11EdgeS005G013082P03AtanDown) = N3.frac (2986148652471756766225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P03AtanDown ^ 2) = (q11EdgeS005G013082P03AtanDown * q11EdgeS005G013082P03AtanDown) := pow_two q11EdgeS005G013082P03AtanDown
  have hBridge8 : (q11EdgeS005G013082P03AtanDown ^ 2) = N3.frac (2986148652471756766225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082P03AtanDown ^ 2)) = N3.frac (-2986148652471756766225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2986148652471756766225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082P03AtanH4 = N3.frac (299788242369816765413269) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_15edbd2015468a09
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G013082P03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G013082P03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-2986148652471756766225 : Int) * (1 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (-271468059315614251475 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G013082P03AtanDown ^ 2)) * q11EdgeS005G013082P03AtanH5) = N3.frac (-271468059315614251475) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 78 : Nat) : Int) + (-271468059315614251475 : Int) * 9) * (((9 * 2 ^ 78 : Nat) : Int) : Int) = (299788242369816765413269 : Int) * 9 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G013082P03AtanDown ^ 2)) * q11EdgeS005G013082P03AtanH5)) = N3.frac (299788242369816765413269) (((9 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (299788242369816765413269 : Int) * ((9 * 2 ^ 78 : Nat) : Int) = (299788242369816765413269 : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G013082P03AtanDown ^ 2)) * q11EdgeS005G013082P03AtanH5)) = q11EdgeS005G013082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G013082P03AtanDown ^ 2) 4 1 q11EdgeS005G013082P03AtanH5 q11EdgeS005G013082P03AtanH4 q11EdgeS005G013082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_af07b9b0363a01e4 : q11EdgeS005G013082P03AtanH3 = N3.frac (815828185206776358230483255257485410092439778749) (((63 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G013082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P03AtanH3_exact : hsum (-q11EdgeS005G013082P03AtanDown ^ 2) 3 3 = q11EdgeS005G013082P03AtanH3 := by
  have hBridge1 : q11EdgeS005G013082P03AtanDown = N3.frac (-54645664535) (549755813888) := by simp only [q11EdgeS005G013082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-54645664535 : Int) * (-54645664535 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2986148652471756766225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G013082P03AtanDown * q11EdgeS005G013082P03AtanDown) = N3.frac (2986148652471756766225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P03AtanDown ^ 2) = (q11EdgeS005G013082P03AtanDown * q11EdgeS005G013082P03AtanDown) := pow_two q11EdgeS005G013082P03AtanDown
  have hBridge8 : (q11EdgeS005G013082P03AtanDown ^ 2) = N3.frac (2986148652471756766225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082P03AtanDown ^ 2)) = N3.frac (-2986148652471756766225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2986148652471756766225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082P03AtanH3 = N3.frac (815828185206776358230483255257485410092439778749) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_af07b9b0363a01e4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G013082P03AtanH4 = N3.frac (299788242369816765413269) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_15edbd2015468a09
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-2986148652471756766225 : Int) * (299788242369816765413269 : Int) * (((9 * 2 ^ 156 : Nat) : Int) : Int) = (-895212255979504751298494735060541209146039525 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G013082P03AtanDown ^ 2)) * q11EdgeS005G013082P03AtanH4) = N3.frac (-895212255979504751298494735060541209146039525) (((9 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 156 : Nat) : Int) + (-895212255979504751298494735060541209146039525 : Int) * 7) * (((63 * 2 ^ 156 : Nat) : Int) : Int) = (815828185206776358230483255257485410092439778749 : Int) * 7 * ((9 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G013082P03AtanDown ^ 2)) * q11EdgeS005G013082P03AtanH4)) = N3.frac (815828185206776358230483255257485410092439778749) (((63 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (815828185206776358230483255257485410092439778749 : Int) * ((63 * 2 ^ 156 : Nat) : Int) = (815828185206776358230483255257485410092439778749 : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G013082P03AtanDown ^ 2)) * q11EdgeS005G013082P03AtanH4)) = q11EdgeS005G013082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G013082P03AtanDown ^ 2) 3 2 q11EdgeS005G013082P03AtanH4 q11EdgeS005G013082P03AtanH3 q11EdgeS005G013082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_fcd881ef26163201 : q11EdgeS005G013082P03AtanH2 = N3.frac (246722736887386229183477078273607697063971002435639036011071455831094281) (((45 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G013082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P03AtanH2_exact : hsum (-q11EdgeS005G013082P03AtanDown ^ 2) 2 4 = q11EdgeS005G013082P03AtanH2 := by
  have hBridge1 : q11EdgeS005G013082P03AtanDown = N3.frac (-54645664535) (549755813888) := by simp only [q11EdgeS005G013082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-54645664535 : Int) * (-54645664535 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2986148652471756766225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G013082P03AtanDown * q11EdgeS005G013082P03AtanDown) = N3.frac (2986148652471756766225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P03AtanDown ^ 2) = (q11EdgeS005G013082P03AtanDown * q11EdgeS005G013082P03AtanDown) := pow_two q11EdgeS005G013082P03AtanDown
  have hBridge8 : (q11EdgeS005G013082P03AtanDown ^ 2) = N3.frac (2986148652471756766225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082P03AtanDown ^ 2)) = N3.frac (-2986148652471756766225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2986148652471756766225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082P03AtanH2 = N3.frac (246722736887386229183477078273607697063971002435639036011071455831094281) (((45 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_fcd881ef26163201
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G013082P03AtanH3 = N3.frac (815828185206776358230483255257485410092439778749) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_af07b9b0363a01e4
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((9 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-2986148652471756766225 : Int) * (815828185206776358230483255257485410092439778749 : Int) * (((9 * 2 ^ 234 : Nat) : Int) : Int) = (-348026319414813432834826553673043844853784112498975994955883245136075 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G013082P03AtanDown ^ 2)) * q11EdgeS005G013082P03AtanH3) = N3.frac (-348026319414813432834826553673043844853784112498975994955883245136075) (((9 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((9 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((45 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 234 : Nat) : Int) + (-348026319414813432834826553673043844853784112498975994955883245136075 : Int) * 5) * (((45 * 2 ^ 234 : Nat) : Int) : Int) = (246722736887386229183477078273607697063971002435639036011071455831094281 : Int) * 5 * ((9 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G013082P03AtanDown ^ 2)) * q11EdgeS005G013082P03AtanH3)) = N3.frac (246722736887386229183477078273607697063971002435639036011071455831094281) (((45 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((45 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt31 : (((45 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt32 : (246722736887386229183477078273607697063971002435639036011071455831094281 : Int) * ((45 * 2 ^ 234 : Nat) : Int) = (246722736887386229183477078273607697063971002435639036011071455831094281 : Int) * ((45 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G013082P03AtanDown ^ 2)) * q11EdgeS005G013082P03AtanH3)) = q11EdgeS005G013082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G013082P03AtanDown ^ 2) 2 3 q11EdgeS005G013082P03AtanH3 q11EdgeS005G013082P03AtanH2 q11EdgeS005G013082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_989855075ec1a5f1 : q11EdgeS005G013082P03AtanH1 = N3.frac (24883747923540082591149105021688073646918009673442736525575044010621505587453213611620056664443) (((9 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G013082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P03AtanH1_exact : hsum (-q11EdgeS005G013082P03AtanDown ^ 2) 1 5 = q11EdgeS005G013082P03AtanH1 := by
  have hBridge1 : q11EdgeS005G013082P03AtanDown = N3.frac (-54645664535) (549755813888) := by simp only [q11EdgeS005G013082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-54645664535 : Int) * (-54645664535 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2986148652471756766225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G013082P03AtanDown * q11EdgeS005G013082P03AtanDown) = N3.frac (2986148652471756766225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P03AtanDown ^ 2) = (q11EdgeS005G013082P03AtanDown * q11EdgeS005G013082P03AtanDown) := pow_two q11EdgeS005G013082P03AtanDown
  have hBridge8 : (q11EdgeS005G013082P03AtanDown ^ 2) = N3.frac (2986148652471756766225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082P03AtanDown ^ 2)) = N3.frac (-2986148652471756766225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2986148652471756766225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082P03AtanH1 = N3.frac (24883747923540082591149105021688073646918009673442736525575044010621505587453213611620056664443) (((9 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_989855075ec1a5f1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G013082P03AtanH2 = N3.frac (246722736887386229183477078273607697063971002435639036011071455831094281) (((45 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_fcd881ef26163201
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((45 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt22 : (((9 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-2986148652471756766225 : Int) * (246722736887386229183477078273607697063971002435639036011071455831094281 : Int) * (((9 * 2 ^ 312 : Nat) : Int) : Int) = (-147350153658082436917555597486365196082433947924288122241849831045131824038667833961530291845 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((45 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G013082P03AtanDown ^ 2)) * q11EdgeS005G013082P03AtanH2) = N3.frac (-147350153658082436917555597486365196082433947924288122241849831045131824038667833961530291845) (((9 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((9 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((9 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 312 : Nat) : Int) + (-147350153658082436917555597486365196082433947924288122241849831045131824038667833961530291845 : Int) * 3) * (((9 * 2 ^ 312 : Nat) : Int) : Int) = (24883747923540082591149105021688073646918009673442736525575044010621505587453213611620056664443 : Int) * 3 * ((9 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G013082P03AtanDown ^ 2)) * q11EdgeS005G013082P03AtanH2)) = N3.frac (24883747923540082591149105021688073646918009673442736525575044010621505587453213611620056664443) (((9 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (24883747923540082591149105021688073646918009673442736525575044010621505587453213611620056664443 : Int) * ((9 * 2 ^ 312 : Nat) : Int) = (24883747923540082591149105021688073646918009673442736525575044010621505587453213611620056664443 : Int) * ((9 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G013082P03AtanDown ^ 2)) * q11EdgeS005G013082P03AtanH2)) = q11EdgeS005G013082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G013082P03AtanDown ^ 2) 1 4 q11EdgeS005G013082P03AtanH2 q11EdgeS005G013082P03AtanH1 q11EdgeS005G013082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_34d38a2a6ec0215c : q11EdgeS005G013082P03AtanH0 = N3.frac (22621248998792893933123231202673831359248874407132903610181923306002357683019196574206832382082119297308412832795888341) (((9 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G013082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P03AtanH0_exact : hsum (-q11EdgeS005G013082P03AtanDown ^ 2) 0 6 = q11EdgeS005G013082P03AtanH0 := by
  have hBridge1 : q11EdgeS005G013082P03AtanDown = N3.frac (-54645664535) (549755813888) := by simp only [q11EdgeS005G013082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-54645664535 : Int) * (-54645664535 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2986148652471756766225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G013082P03AtanDown * q11EdgeS005G013082P03AtanDown) = N3.frac (2986148652471756766225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P03AtanDown ^ 2) = (q11EdgeS005G013082P03AtanDown * q11EdgeS005G013082P03AtanDown) := pow_two q11EdgeS005G013082P03AtanDown
  have hBridge8 : (q11EdgeS005G013082P03AtanDown ^ 2) = N3.frac (2986148652471756766225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082P03AtanDown ^ 2)) = N3.frac (-2986148652471756766225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2986148652471756766225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082P03AtanH0 = N3.frac (22621248998792893933123231202673831359248874407132903610181923306002357683019196574206832382082119297308412832795888341) (((9 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_34d38a2a6ec0215c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G013082P03AtanH1 = N3.frac (24883747923540082591149105021688073646918009673442736525575044010621505587453213611620056664443) (((9 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_989855075ec1a5f1
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-2986148652471756766225 : Int) * (24883747923540082591149105021688073646918009673442736525575044010621505587453213611620056664443 : Int) * (((9 * 2 ^ 390 : Nat) : Int) : Int) = (-74306570330326093149495895008890192477055412655193670556293694843178057363196737967784980731592111796204889620837675 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((9 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G013082P03AtanDown ^ 2)) * q11EdgeS005G013082P03AtanH1) = N3.frac (-74306570330326093149495895008890192477055412655193670556293694843178057363196737967784980731592111796204889620837675) (((9 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((9 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((9 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 390 : Nat) : Int) + (-74306570330326093149495895008890192477055412655193670556293694843178057363196737967784980731592111796204889620837675 : Int) * 1) * (((9 * 2 ^ 390 : Nat) : Int) : Int) = (22621248998792893933123231202673831359248874407132903610181923306002357683019196574206832382082119297308412832795888341 : Int) * 1 * ((9 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G013082P03AtanDown ^ 2)) * q11EdgeS005G013082P03AtanH1)) = N3.frac (22621248998792893933123231202673831359248874407132903610181923306002357683019196574206832382082119297308412832795888341) (((9 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (22621248998792893933123231202673831359248874407132903610181923306002357683019196574206832382082119297308412832795888341 : Int) * ((9 * 2 ^ 390 : Nat) : Int) = (22621248998792893933123231202673831359248874407132903610181923306002357683019196574206832382082119297308412832795888341 : Int) * ((9 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G013082P03AtanDown ^ 2)) * q11EdgeS005G013082P03AtanH1)) = q11EdgeS005G013082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G013082P03AtanDown ^ 2) 0 5 q11EdgeS005G013082P03AtanH1 q11EdgeS005G013082P03AtanH0 q11EdgeS005G013082P03AtanH1_exact hBridge33
theorem q11EdgeS005G013082P03AtanP0_exact : (q11EdgeS005G013082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G013082P03AtanP0 := by
  have hBridge1 : q11EdgeS005G013082P03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G013082P03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G013082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c92f47b88f62cd6f : q11EdgeS005G013082P03AtanP1 = N3.frac (2986148652471756766225) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G013082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P03AtanP1_exact : (q11EdgeS005G013082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G013082P03AtanP1 := by
  have hBridge1 : q11EdgeS005G013082P03AtanP1 = N3.frac (2986148652471756766225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c92f47b88f62cd6f
  have hBridge2 : q11EdgeS005G013082P03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G013082P03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082P03AtanDown = N3.frac (-54645664535) (549755813888) := by simp only [q11EdgeS005G013082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-54645664535 : Int) * (-54645664535 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2986148652471756766225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G013082P03AtanDown * q11EdgeS005G013082P03AtanDown) = N3.frac (2986148652471756766225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P03AtanDown ^ 2) = (q11EdgeS005G013082P03AtanDown * q11EdgeS005G013082P03AtanDown) := pow_two q11EdgeS005G013082P03AtanDown
  have hBridge10 : (q11EdgeS005G013082P03AtanDown ^ 2) = N3.frac (2986148652471756766225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2986148652471756766225 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2986148652471756766225 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G013082P03AtanP0 * (q11EdgeS005G013082P03AtanDown ^ 2)) = N3.frac (2986148652471756766225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2986148652471756766225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2986148652471756766225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G013082P03AtanP0 * (q11EdgeS005G013082P03AtanDown ^ 2)) = q11EdgeS005G013082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P03AtanDown ^ 2) 0 q11EdgeS005G013082P03AtanP0 q11EdgeS005G013082P03AtanP1 q11EdgeS005G013082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7dd0dbcf14a47bf7 : q11EdgeS005G013082P03AtanP2 = N3.frac (8917083774658888767291880203879069300750625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G013082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P03AtanP2_exact : (q11EdgeS005G013082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G013082P03AtanP2 := by
  have hBridge1 : q11EdgeS005G013082P03AtanP2 = N3.frac (8917083774658888767291880203879069300750625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7dd0dbcf14a47bf7
  have hBridge2 : q11EdgeS005G013082P03AtanP1 = N3.frac (2986148652471756766225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c92f47b88f62cd6f
  have hBridge3 : q11EdgeS005G013082P03AtanDown = N3.frac (-54645664535) (549755813888) := by simp only [q11EdgeS005G013082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-54645664535 : Int) * (-54645664535 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2986148652471756766225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G013082P03AtanDown * q11EdgeS005G013082P03AtanDown) = N3.frac (2986148652471756766225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P03AtanDown ^ 2) = (q11EdgeS005G013082P03AtanDown * q11EdgeS005G013082P03AtanDown) := pow_two q11EdgeS005G013082P03AtanDown
  have hBridge10 : (q11EdgeS005G013082P03AtanDown ^ 2) = N3.frac (2986148652471756766225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2986148652471756766225 : Int) * (2986148652471756766225 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (8917083774658888767291880203879069300750625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G013082P03AtanP1 * (q11EdgeS005G013082P03AtanDown ^ 2)) = N3.frac (8917083774658888767291880203879069300750625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8917083774658888767291880203879069300750625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (8917083774658888767291880203879069300750625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G013082P03AtanP1 * (q11EdgeS005G013082P03AtanDown ^ 2)) = q11EdgeS005G013082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P03AtanDown ^ 2) 1 q11EdgeS005G013082P03AtanP1 q11EdgeS005G013082P03AtanP2 q11EdgeS005G013082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_04827e1f53fa461b : q11EdgeS005G013082P03AtanP3 = N3.frac (26627737697675407057957083728668561919133144866192286815147640625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G013082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P03AtanP3_exact : (q11EdgeS005G013082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G013082P03AtanP3 := by
  have hBridge1 : q11EdgeS005G013082P03AtanP3 = N3.frac (26627737697675407057957083728668561919133144866192286815147640625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_04827e1f53fa461b
  have hBridge2 : q11EdgeS005G013082P03AtanP2 = N3.frac (8917083774658888767291880203879069300750625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7dd0dbcf14a47bf7
  have hBridge3 : q11EdgeS005G013082P03AtanDown = N3.frac (-54645664535) (549755813888) := by simp only [q11EdgeS005G013082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-54645664535 : Int) * (-54645664535 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2986148652471756766225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G013082P03AtanDown * q11EdgeS005G013082P03AtanDown) = N3.frac (2986148652471756766225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P03AtanDown ^ 2) = (q11EdgeS005G013082P03AtanDown * q11EdgeS005G013082P03AtanDown) := pow_two q11EdgeS005G013082P03AtanDown
  have hBridge10 : (q11EdgeS005G013082P03AtanDown ^ 2) = N3.frac (2986148652471756766225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8917083774658888767291880203879069300750625 : Int) * (2986148652471756766225 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (26627737697675407057957083728668561919133144866192286815147640625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G013082P03AtanP2 * (q11EdgeS005G013082P03AtanDown ^ 2)) = N3.frac (26627737697675407057957083728668561919133144866192286815147640625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26627737697675407057957083728668561919133144866192286815147640625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (26627737697675407057957083728668561919133144866192286815147640625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G013082P03AtanP2 * (q11EdgeS005G013082P03AtanDown ^ 2)) = q11EdgeS005G013082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P03AtanDown ^ 2) 2 q11EdgeS005G013082P03AtanP2 q11EdgeS005G013082P03AtanP3 q11EdgeS005G013082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_05c4817cca7aa8c6 : q11EdgeS005G013082P03AtanP4 = N3.frac (79514383044284815747812708183587134904266219646492250023139833790275942787188437890625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G013082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P03AtanP4_exact : (q11EdgeS005G013082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G013082P03AtanP4 := by
  have hBridge1 : q11EdgeS005G013082P03AtanP4 = N3.frac (79514383044284815747812708183587134904266219646492250023139833790275942787188437890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_05c4817cca7aa8c6
  have hBridge2 : q11EdgeS005G013082P03AtanP3 = N3.frac (26627737697675407057957083728668561919133144866192286815147640625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_04827e1f53fa461b
  have hBridge3 : q11EdgeS005G013082P03AtanDown = N3.frac (-54645664535) (549755813888) := by simp only [q11EdgeS005G013082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-54645664535 : Int) * (-54645664535 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2986148652471756766225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G013082P03AtanDown * q11EdgeS005G013082P03AtanDown) = N3.frac (2986148652471756766225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P03AtanDown ^ 2) = (q11EdgeS005G013082P03AtanDown * q11EdgeS005G013082P03AtanDown) := pow_two q11EdgeS005G013082P03AtanDown
  have hBridge10 : (q11EdgeS005G013082P03AtanDown ^ 2) = N3.frac (2986148652471756766225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (26627737697675407057957083728668561919133144866192286815147640625 : Int) * (2986148652471756766225 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (79514383044284815747812708183587134904266219646492250023139833790275942787188437890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G013082P03AtanP3 * (q11EdgeS005G013082P03AtanDown ^ 2)) = N3.frac (79514383044284815747812708183587134904266219646492250023139833790275942787188437890625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (79514383044284815747812708183587134904266219646492250023139833790275942787188437890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (79514383044284815747812708183587134904266219646492250023139833790275942787188437890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G013082P03AtanP3 * (q11EdgeS005G013082P03AtanDown ^ 2)) = q11EdgeS005G013082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P03AtanDown ^ 2) 3 q11EdgeS005G013082P03AtanP3 q11EdgeS005G013082P03AtanP4 q11EdgeS005G013082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d1ce34ac7834fb92 : q11EdgeS005G013082P03AtanP5 = N3.frac (237441767779814207062747066135946169748565381229458205671980730015777186671876440296772698006490510244140625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G013082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P03AtanP5_exact : (q11EdgeS005G013082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G013082P03AtanP5 := by
  have hBridge1 : q11EdgeS005G013082P03AtanP5 = N3.frac (237441767779814207062747066135946169748565381229458205671980730015777186671876440296772698006490510244140625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d1ce34ac7834fb92
  have hBridge2 : q11EdgeS005G013082P03AtanP4 = N3.frac (79514383044284815747812708183587134904266219646492250023139833790275942787188437890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_05c4817cca7aa8c6
  have hBridge3 : q11EdgeS005G013082P03AtanDown = N3.frac (-54645664535) (549755813888) := by simp only [q11EdgeS005G013082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-54645664535 : Int) * (-54645664535 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2986148652471756766225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G013082P03AtanDown * q11EdgeS005G013082P03AtanDown) = N3.frac (2986148652471756766225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P03AtanDown ^ 2) = (q11EdgeS005G013082P03AtanDown * q11EdgeS005G013082P03AtanDown) := pow_two q11EdgeS005G013082P03AtanDown
  have hBridge10 : (q11EdgeS005G013082P03AtanDown ^ 2) = N3.frac (2986148652471756766225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (79514383044284815747812708183587134904266219646492250023139833790275942787188437890625 : Int) * (2986148652471756766225 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (237441767779814207062747066135946169748565381229458205671980730015777186671876440296772698006490510244140625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G013082P03AtanP4 * (q11EdgeS005G013082P03AtanDown ^ 2)) = N3.frac (237441767779814207062747066135946169748565381229458205671980730015777186671876440296772698006490510244140625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (237441767779814207062747066135946169748565381229458205671980730015777186671876440296772698006490510244140625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (237441767779814207062747066135946169748565381229458205671980730015777186671876440296772698006490510244140625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G013082P03AtanP4 * (q11EdgeS005G013082P03AtanDown ^ 2)) = q11EdgeS005G013082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P03AtanDown ^ 2) 4 q11EdgeS005G013082P03AtanP4 q11EdgeS005G013082P03AtanP5 q11EdgeS005G013082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_038dea27d96dc88d : q11EdgeS005G013082P03AtanP6 = N3.frac (709036414896203987765423579114044615124641863363470849139517528923193566995334037317218871729654491731743185416113516504150390625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G013082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P03AtanP6_exact : (q11EdgeS005G013082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G013082P03AtanP6 := by
  have hBridge1 : q11EdgeS005G013082P03AtanP6 = N3.frac (709036414896203987765423579114044615124641863363470849139517528923193566995334037317218871729654491731743185416113516504150390625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_038dea27d96dc88d
  have hBridge2 : q11EdgeS005G013082P03AtanP5 = N3.frac (237441767779814207062747066135946169748565381229458205671980730015777186671876440296772698006490510244140625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d1ce34ac7834fb92
  have hBridge3 : q11EdgeS005G013082P03AtanDown = N3.frac (-54645664535) (549755813888) := by simp only [q11EdgeS005G013082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-54645664535 : Int) * (-54645664535 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2986148652471756766225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G013082P03AtanDown * q11EdgeS005G013082P03AtanDown) = N3.frac (2986148652471756766225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P03AtanDown ^ 2) = (q11EdgeS005G013082P03AtanDown * q11EdgeS005G013082P03AtanDown) := pow_two q11EdgeS005G013082P03AtanDown
  have hBridge10 : (q11EdgeS005G013082P03AtanDown ^ 2) = N3.frac (2986148652471756766225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (237441767779814207062747066135946169748565381229458205671980730015777186671876440296772698006490510244140625 : Int) * (2986148652471756766225 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (709036414896203987765423579114044615124641863363470849139517528923193566995334037317218871729654491731743185416113516504150390625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G013082P03AtanP5 * (q11EdgeS005G013082P03AtanDown ^ 2)) = N3.frac (709036414896203987765423579114044615124641863363470849139517528923193566995334037317218871729654491731743185416113516504150390625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (709036414896203987765423579114044615124641863363470849139517528923193566995334037317218871729654491731743185416113516504150390625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (709036414896203987765423579114044615124641863363470849139517528923193566995334037317218871729654491731743185416113516504150390625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G013082P03AtanP5 * (q11EdgeS005G013082P03AtanDown ^ 2)) = q11EdgeS005G013082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P03AtanDown ^ 2) 5 q11EdgeS005G013082P03AtanP5 q11EdgeS005G013082P03AtanP6 q11EdgeS005G013082P03AtanP5_exact hBridge19
def q11EdgeS005G013082P03AtanSeries : QI := ⟨((-4856856879286020743279401701624825944039454765598548599453842162483526613540441521000779019313040258139498384723136236091868221851068361620393426207107695 : Rat) / (117 * 2 ^ 507)), ((-4856856879240737799423345462889957595549250377343793736016941551348113833285972094785698403082490667419507338966432554115524827884273004094546747815892369 : Rat) / (117 * 2 ^ 507))⟩
def q11EdgeS005G013082P03AtanShifted : QI := ⟨((3410606425004045043133969483127076666532018847522984188702234667175313707413025162056273595509802790577342199050114553470781146697157622783423664228588041203144850321861 : Rat) / (55789947509765625 * 2 ^ 507)), ((3410606425025637633444114305353874528480432432257965302729302554337758135298592335667102002654569790293077992908666133561936557430277604917629841777605797327990973091387 : Rat) / (55789947509765625 * 2 ^ 507))⟩
def q11EdgeS005G013082P03AtanPositive : QI := ⟨((3410606425004045043133969483127076666532018847522984188702234667175313707413025162056273595509802790577342199050114553470781146697157622783423664228588041203144850321861 : Rat) / (55789947509765625 * 2 ^ 507)), ((3410606425025637633444114305353874528480432432257965302729302554337758135298592335667102002654569790293077992908666133561936557430277604917629841777605797327990973091387 : Rat) / (55789947509765625 * 2 ^ 507))⟩
def q11EdgeS005G013082P03AtanValue : QI := ⟨((160423385769 : Rat) / 1099511627776), ((160423385771 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_90b754dfba828a7d : q11EdgeS005G013082P03AtanSeries.lo = N3.frac (-4856856879286020743279401701624825944039454765598548599453842162483526613540441521000779019313040258139498384723136236091868221851068361620393426207107695) (((117 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G013082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3c6b25c8dd13f034 : q11EdgeS005G013082P03AtanSeries.hi = N3.frac (-4856856879240737799423345462889957595549250377343793736016941551348113833285972094785698403082490667419507338966432554115524827884273004094546747815892369) (((117 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G013082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P03AtanSeries_exact : atser q11EdgeS005G013082P03AtanRatio = q11EdgeS005G013082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G013082P03AtanRatio q11EdgeS005G013082P03AtanDown q11EdgeS005G013082P03AtanUp q11EdgeS005G013082P03AtanH0 q11EdgeS005G013082P03AtanP6 q11EdgeS005G013082P03AtanSeries
    q11EdgeS005G013082P03AtanDown_exact q11EdgeS005G013082P03AtanUp_exact q11EdgeS005G013082P03AtanH0_exact q11EdgeS005G013082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G013082P03AtanDown = N3.frac (-54645664535) (549755813888) := by simp only [q11EdgeS005G013082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G013082P03AtanUp = N3.frac (-109291329069) (1099511627776) := by simp only [q11EdgeS005G013082P03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G013082P03AtanH0 = N3.frac (22621248998792893933123231202673831359248874407132903610181923306002357683019196574206832382082119297308412832795888341) (((9 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_34d38a2a6ec0215c
  have hBridge7 : q11EdgeS005G013082P03AtanP6 = N3.frac (709036414896203987765423579114044615124641863363470849139517528923193566995334037317218871729654491731743185416113516504150390625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_038dea27d96dc88d
  have hInt8 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-54645664535 : Int) * 1 < (0 : Int) * 549755813888 := by decide +kernel
  have hBridge11 : q11EdgeS005G013082P03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((9 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt14 : (((9 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt15 : (-54645664535 : Int) * (22621248998792893933123231202673831359248874407132903610181923306002357683019196574206832382082119297308412832795888341 : Int) * (((9 * 2 ^ 429 : Nat) : Int) : Int) = (-1236153184150741101811288817116558783480677060428531661842491791300902989865346881959327796056234435942565456094253160409603686435 : Int) * 549755813888 * ((9 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G013082P03AtanDown * q11EdgeS005G013082P03AtanH0) = N3.frac (-1236153184150741101811288817116558783480677060428531661842491791300902989865346881959327796056234435942565456094253160409603686435) (((9 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G013082P03AtanDown) = N3.frac (54645664535) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-54645664535) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (54645664535 : Int) * (709036414896203987765423579114044615124641863363470849139517528923193566995334037317218871729654491731743185416113516504150390625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (38745766071517039960358581176445114545124366477377534795329668297288995442897071713503913843709894566628769321021243606364988181282958984375 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G013082P03AtanDown) * q11EdgeS005G013082P03AtanP6) = N3.frac (38745766071517039960358581176445114545124366477377534795329668297288995442897071713503913843709894566628769321021243606364988181282958984375) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (38745766071517039960358581176445114545124366477377534795329668297288995442897071713503913843709894566628769321021243606364988181282958984375 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (38745766071517039960358581176445114545124366477377534795329668297288995442897071713503913843709894566628769321021243606364988181282958984375 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G013082P03AtanDown) * q11EdgeS005G013082P03AtanP6) / (13 : Rat)) = N3.frac (38745766071517039960358581176445114545124366477377534795329668297288995442897071713503913843709894566628769321021243606364988181282958984375) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((9 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((117 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt33 : ((-1236153184150741101811288817116558783480677060428531661842491791300902989865346881959327796056234435942565456094253160409603686435 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (38745766071517039960358581176445114545124366477377534795329668297288995442897071713503913843709894566628769321021243606364988181282958984375 : Int) * ((9 * 2 ^ 429 : Nat) : Int)) * (((117 * 2 ^ 507 : Nat) : Int) : Int) = (-4856856879286020743279401701624825944039454765598548599453842162483526613540441521000779019313040258139498384723136236091868221851068361620393426207107695 : Int) * ((9 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G013082P03AtanDown * q11EdgeS005G013082P03AtanH0) - (((-q11EdgeS005G013082P03AtanDown) * q11EdgeS005G013082P03AtanP6) / (13 : Rat))) = N3.frac (-4856856879286020743279401701624825944039454765598548599453842162483526613540441521000779019313040258139498384723136236091868221851068361620393426207107695) (((117 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((9 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((117 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt38 : ((-1236153184150741101811288817116558783480677060428531661842491791300902989865346881959327796056234435942565456094253160409603686435 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (38745766071517039960358581176445114545124366477377534795329668297288995442897071713503913843709894566628769321021243606364988181282958984375 : Int) * ((9 * 2 ^ 429 : Nat) : Int)) * (((117 * 2 ^ 507 : Nat) : Int) : Int) = (-4856856879285323319490114394905539489578278753536736360857249366857210679511090319082806872022197187690311606620936918244089839466153791833130332945388945 : Int) * ((9 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G013082P03AtanDown * q11EdgeS005G013082P03AtanH0) + (((-q11EdgeS005G013082P03AtanDown) * q11EdgeS005G013082P03AtanP6) / (13 : Rat))) = N3.frac (-4856856879285323319490114394905539489578278753536736360857249366857210679511090319082806872022197187690311606620936918244089839466153791833130332945388945) (((117 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-109291329069 : Int) * 549755813888 - (-54645664535 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge44 : (q11EdgeS005G013082P03AtanUp - q11EdgeS005G013082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((117 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((117 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt48 : ((-4856856879285323319490114394905539489578278753536736360857249366857210679511090319082806872022197187690311606620936918244089839466153791833130332945388945 : Int) * 1099511627776 + (1 : Int) * ((117 * 2 ^ 507 : Nat) : Int)) * (((117 * 2 ^ 507 : Nat) : Int) : Int) = (-4856856879240737799423345462889957595549250377343793736016941551348113833285972094785698403082490667419507338966432554115524827884273004094546747815892369 : Int) * ((117 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G013082P03AtanDown * q11EdgeS005G013082P03AtanH0) + (((-q11EdgeS005G013082P03AtanDown) * q11EdgeS005G013082P03AtanP6) / (13 : Rat))) + (q11EdgeS005G013082P03AtanUp - q11EdgeS005G013082P03AtanDown)) = N3.frac (-4856856879240737799423345462889957595549250377343793736016941551348113833285972094785698403082490667419507338966432554115524827884273004094546747815892369) (((117 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G013082P03AtanSeries.lo = N3.frac (-4856856879286020743279401701624825944039454765598548599453842162483526613540441521000779019313040258139498384723136236091868221851068361620393426207107695) (((117 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_90b754dfba828a7d
  have hBridge53 : q11EdgeS005G013082P03AtanSeries.hi = N3.frac (-4856856879240737799423345462889957595549250377343793736016941551348113833285972094785698403082490667419507338966432554115524827884273004094546747815892369) (((117 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3c6b25c8dd13f034
  have hInt54 : (((117 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt55 : (((117 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt56 : (-4856856879286020743279401701624825944039454765598548599453842162483526613540441521000779019313040258139498384723136236091868221851068361620393426207107695 : Int) * ((117 * 2 ^ 507 : Nat) : Int) = (-4856856879286020743279401701624825944039454765598548599453842162483526613540441521000779019313040258139498384723136236091868221851068361620393426207107695 : Int) * ((117 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G013082P03AtanDown * q11EdgeS005G013082P03AtanH0) - (((-q11EdgeS005G013082P03AtanDown) * q11EdgeS005G013082P03AtanP6) / (13 : Rat))) = q11EdgeS005G013082P03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((117 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt59 : (((117 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt60 : (-4856856879240737799423345462889957595549250377343793736016941551348113833285972094785698403082490667419507338966432554115524827884273004094546747815892369 : Int) * ((117 * 2 ^ 507 : Nat) : Int) = (-4856856879240737799423345462889957595549250377343793736016941551348113833285972094785698403082490667419507338966432554115524827884273004094546747815892369 : Int) * ((117 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G013082P03AtanDown * q11EdgeS005G013082P03AtanH0) + (((-q11EdgeS005G013082P03AtanDown) * q11EdgeS005G013082P03AtanP6) / (13 : Rat))) + (q11EdgeS005G013082P03AtanUp - q11EdgeS005G013082P03AtanDown)) = q11EdgeS005G013082P03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_73cc8a722b6e78c4 : q11EdgeS005G013082P03AtanShifted.lo = N3.frac (3410606425004045043133969483127076666532018847522984188702234667175313707413025162056273595509802790577342199050114553470781146697157622783423664228588041203144850321861) (((55789947509765625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G013082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_574823b673bde682 : q11EdgeS005G013082P03AtanShifted.hi = N3.frac (3410606425025637633444114305353874528480432432257965302729302554337758135298592335667102002654569790293077992908666133561936557430277604917629841777605797327990973091387) (((55789947509765625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G013082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P03AtanShifted_exact : atanS q11EdgeS005G013082P03AtanReduced = q11EdgeS005G013082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G013082P03AtanReduced q11EdgeS005G013082P03AtanRatio q11EdgeS005G013082P03AtanIndex q11EdgeS005G013082P03AtanSeries q11EdgeS005G013082P03AtanShifted
    q11EdgeS005G013082P03AtanIndex_exact q11EdgeS005G013082P03AtanRatio_exact q11EdgeS005G013082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G013082P03AtanSeries.lo = N3.frac (-4856856879286020743279401701624825944039454765598548599453842162483526613540441521000779019313040258139498384723136236091868221851068361620393426207107695) (((117 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_90b754dfba828a7d
  have hBridge9 : q11EdgeS005G013082P03AtanSeries.hi = N3.frac (-4856856879240737799423345462889957595549250377343793736016941551348113833285972094785698403082490667419507338966432554115524827884273004094546747815892369) (((117 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3c6b25c8dd13f034
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((117 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt12 : (((55789947509765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt13 : ((244978663126864154172 : Int) * ((117 * 2 ^ 507 : Nat) : Int) + (-4856856879286020743279401701624825944039454765598548599453842162483526613540441521000779019313040258139498384723136236091868221851068361620393426207107695 : Int) * 1000000000000000000000) * (((55789947509765625 * 2 ^ 507 : Nat) : Int) : Int) = (3410606425004045043133969483127076666532018847522984188702234667175313707413025162056273595509802790577342199050114553470781146697157622783423664228588041203144850321861 : Int) * 1000000000000000000000 * ((117 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G013082P03AtanSeries.lo) = N3.frac (3410606425004045043133969483127076666532018847522984188702234667175313707413025162056273595509802790577342199050114553470781146697157622783423664228588041203144850321861) (((55789947509765625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((117 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt17 : (((55789947509765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt18 : ((244978663126864154174 : Int) * ((117 * 2 ^ 507 : Nat) : Int) + (-4856856879240737799423345462889957595549250377343793736016941551348113833285972094785698403082490667419507338966432554115524827884273004094546747815892369 : Int) * 1000000000000000000000) * (((55789947509765625 * 2 ^ 507 : Nat) : Int) : Int) = (3410606425025637633444114305353874528480432432257965302729302554337758135298592335667102002654569790293077992908666133561936557430277604917629841777605797327990973091387 : Int) * 1000000000000000000000 * ((117 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G013082P03AtanSeries.hi) = N3.frac (3410606425025637633444114305353874528480432432257965302729302554337758135298592335667102002654569790293077992908666133561936557430277604917629841777605797327990973091387) (((55789947509765625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G013082P03AtanShifted.lo = N3.frac (3410606425004045043133969483127076666532018847522984188702234667175313707413025162056273595509802790577342199050114553470781146697157622783423664228588041203144850321861) (((55789947509765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_73cc8a722b6e78c4
  have hBridge21 : q11EdgeS005G013082P03AtanShifted.hi = N3.frac (3410606425025637633444114305353874528480432432257965302729302554337758135298592335667102002654569790293077992908666133561936557430277604917629841777605797327990973091387) (((55789947509765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_574823b673bde682
  have hInt22 : (((55789947509765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt23 : (((55789947509765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt24 : (3410606425004045043133969483127076666532018847522984188702234667175313707413025162056273595509802790577342199050114553470781146697157622783423664228588041203144850321861 : Int) * ((55789947509765625 * 2 ^ 507 : Nat) : Int) = (3410606425004045043133969483127076666532018847522984188702234667175313707413025162056273595509802790577342199050114553470781146697157622783423664228588041203144850321861 : Int) * ((55789947509765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G013082P03AtanSeries.lo) = q11EdgeS005G013082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((55789947509765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt27 : (((55789947509765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt28 : (3410606425025637633444114305353874528480432432257965302729302554337758135298592335667102002654569790293077992908666133561936557430277604917629841777605797327990973091387 : Int) * ((55789947509765625 * 2 ^ 507 : Nat) : Int) = (3410606425025637633444114305353874528480432432257965302729302554337758135298592335667102002654569790293077992908666133561936557430277604917629841777605797327990973091387 : Int) * ((55789947509765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G013082P03AtanSeries.hi) = q11EdgeS005G013082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G013082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_8c356205a120647f : q11EdgeS005G013082P03AtanPositive.lo = N3.frac (3410606425004045043133969483127076666532018847522984188702234667175313707413025162056273595509802790577342199050114553470781146697157622783423664228588041203144850321861) (((55789947509765625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G013082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c09f87b7f047944b : q11EdgeS005G013082P03AtanPositive.hi = N3.frac (3410606425025637633444114305353874528480432432257965302729302554337758135298592335667102002654569790293077992908666133561936557430277604917629841777605797327990973091387) (((55789947509765625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G013082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P03AtanPositive_exact : atanP q11EdgeS005G013082P03AtanMagnitude = q11EdgeS005G013082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G013082P03AtanMagnitude q11EdgeS005G013082P03AtanReduced q11EdgeS005G013082P03AtanShifted q11EdgeS005G013082P03AtanPositive
    q11EdgeS005G013082P03AtanReduced_exact q11EdgeS005G013082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G013082P03AtanMagnitude = N3.frac (8638384678205211639) (58785136207812500000) := by simp only [q11EdgeS005G013082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (58785136207812500000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (8638384678205211639 : Int) * 1 ≤ (1 : Int) * 58785136207812500000 := by decide +kernel
  have hBridge8 : q11EdgeS005G013082P03AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G013082P03AtanShifted.lo = N3.frac (3410606425004045043133969483127076666532018847522984188702234667175313707413025162056273595509802790577342199050114553470781146697157622783423664228588041203144850321861) (((55789947509765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_73cc8a722b6e78c4
  have hBridge10 : q11EdgeS005G013082P03AtanShifted.hi = N3.frac (3410606425025637633444114305353874528480432432257965302729302554337758135298592335667102002654569790293077992908666133561936557430277604917629841777605797327990973091387) (((55789947509765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_574823b673bde682
  have hBridge11 : q11EdgeS005G013082P03AtanPositive.lo = N3.frac (3410606425004045043133969483127076666532018847522984188702234667175313707413025162056273595509802790577342199050114553470781146697157622783423664228588041203144850321861) (((55789947509765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8c356205a120647f
  have hBridge12 : q11EdgeS005G013082P03AtanPositive.hi = N3.frac (3410606425025637633444114305353874528480432432257965302729302554337758135298592335667102002654569790293077992908666133561936557430277604917629841777605797327990973091387) (((55789947509765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c09f87b7f047944b
  have hInt13 : (((55789947509765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt14 : (((55789947509765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt15 : (3410606425004045043133969483127076666532018847522984188702234667175313707413025162056273595509802790577342199050114553470781146697157622783423664228588041203144850321861 : Int) * ((55789947509765625 * 2 ^ 507 : Nat) : Int) = (3410606425004045043133969483127076666532018847522984188702234667175313707413025162056273595509802790577342199050114553470781146697157622783423664228588041203144850321861 : Int) * ((55789947509765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G013082P03AtanShifted.lo = q11EdgeS005G013082P03AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((55789947509765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt18 : (((55789947509765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt19 : (3410606425025637633444114305353874528480432432257965302729302554337758135298592335667102002654569790293077992908666133561936557430277604917629841777605797327990973091387 : Int) * ((55789947509765625 * 2 ^ 507 : Nat) : Int) = (3410606425025637633444114305353874528480432432257965302729302554337758135298592335667102002654569790293077992908666133561936557430277604917629841777605797327990973091387 : Int) * ((55789947509765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G013082P03AtanShifted.hi = q11EdgeS005G013082P03AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G013082P03AtanValue_exact : atanI q11EdgeS005G013082P03AtanArgument = q11EdgeS005G013082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G013082P03AtanArgument q11EdgeS005G013082P03AtanMagnitude q11EdgeS005G013082P03AtanPositive q11EdgeS005G013082P03AtanValue
    q11EdgeS005G013082P03AtanMagnitude_exact q11EdgeS005G013082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G013082P03AtanArgument = N3.frac (8638384678205211639) (58785136207812500000) := by simp only [q11EdgeS005G013082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (58785136207812500000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 58785136207812500000 ≤ (8638384678205211639 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G013082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G013082P03AtanPositive.lo = N3.frac (3410606425004045043133969483127076666532018847522984188702234667175313707413025162056273595509802790577342199050114553470781146697157622783423664228588041203144850321861) (((55789947509765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8c356205a120647f
  have hBridge10 : q11EdgeS005G013082P03AtanPositive.hi = N3.frac (3410606425025637633444114305353874528480432432257965302729302554337758135298592335667102002654569790293077992908666133561936557430277604917629841777605797327990973091387) (((55789947509765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c09f87b7f047944b
  have hInt11 : 0 < ((55789947509765625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 55789947509765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt12 : (160423385769 : Int) * ((55789947509765625 * 2 ^ 507 : Nat) : Int) ≤ (3410606425004045043133969483127076666532018847522984188702234667175313707413025162056273595509802790577342199050114553470781146697157622783423664228588041203144850321861 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 14323575516646061977589884976033227121821550737486955666541735093909460460578946585839567652662505809649583073180296886006788944151955044661945321525151867701265627611136 rfl
  have hInt13 : (3410606425004045043133969483127076666532018847522984188702234667175313707413025162056273595509802790577342199050114553470781146697157622783423664228588041203144850321861 : Int) * 1099511627776 < ((160423385769 : Int)+1) * ((55789947509765625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9052077628120087850995515080658002175623952154788348311091632219765323119703458377621284447076922070395200987056795906234325497734555635711555516362848132298734372388863 rfl
  have hBridge14 : (rdn q11EdgeS005G013082P03AtanPositive.lo) = N3.frac (160423385769) 1099511627776 := root129_rdn_cert (160423385769 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((55789947509765625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 55789947509765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt16 : ((160423385771 : Int)-1) * ((55789947509765625 * 2 ^ 507 : Nat) : Int) < (3410606425025637633444114305353874528480432432257965302729302554337758135298592335667102002654569790293077992908666133561936557430277604917629841777605797327990973091387 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 14689226491687530321889147158358749317206438097730930827344734419835685794130075101942747890619469916568430736626324209528287573758517130803823550393706191545135175565311 rfl
  have hInt17 : (3410606425025637633444114305353874528480432432257965302729302554337758135298592335667102002654569790293077992908666133561936557430277604917629841777605797327990973091387 : Int) * 1099511627776 ≤ (160423385771 : Int) * ((55789947509765625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8686426653078619506696252898332479980239064794544373150288632893839097786152329861518104209119957963476353323610768582712826868127993549569677287494293808454864824434688 rfl
  have hBridge18 : (rup q11EdgeS005G013082P03AtanPositive.hi) = N3.frac (160423385771) 1099511627776 := root129_rup_cert (160423385771 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G013082P03AtanValue.lo = N3.frac (160423385769) (1099511627776) := by simp only [q11EdgeS005G013082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G013082P03AtanValue.hi = N3.frac (160423385771) (1099511627776) := by simp only [q11EdgeS005G013082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (160423385769 : Int) * 1099511627776 = (160423385769 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G013082P03AtanPositive.lo) = q11EdgeS005G013082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (160423385771 : Int) * 1099511627776 = (160423385771 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G013082P03AtanPositive.hi) = q11EdgeS005G013082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G013082P03 : EV := ⟨⟨((18201412781 : Rat) / 1099511627776), ((1137588299 : Rat) / 68719476736)⟩, ⟨((240112075577 : Rat) / 2199023255552), ((240112075581 : Rat) / 2199023255552)⟩, ⟨((160423385769 : Rat) / 1099511627776), ((160423385771 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G013082P03AtU_exact : edge q11EdgeS005G013082P03U q11EdgeS005G013082Y = q11EdgeS005G013082P03 := by
  refine q11Edge082_exact q11EdgeS005G013082P03U q11EdgeS005G013082Y q11EdgeS005G013082P03LogArgument q11EdgeS005G013082P03AtanArgument q11EdgeS005G013082P03LogValue q11EdgeS005G013082P03AtanValue q11EdgeS005G013082P03
    q11EdgeS005G013082P03LogArgument_exact q11EdgeS005G013082P03AtanArgument_exact q11EdgeS005G013082P03LogValue_exact q11EdgeS005G013082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G013082P03U = N3.frac (8638384678205211639) (53270393539466961250) := by simp only [q11EdgeS005G013082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G013082Y = N3.frac (47028108966250000) (42616314831573569) := by simp only [q11EdgeS005G013082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (53270393539466961250 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 53270393539466961250 ≤ (8638384678205211639 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G013082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (42616314831573569 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 42616314831573569 ≤ (47028108966250000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G013082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G013082P03LogValue.lo = N3.frac (240112075577) (1099511627776) := by simp only [q11EdgeS005G013082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G013082P03LogValue.hi = N3.frac (240112075581) (1099511627776) := by simp only [q11EdgeS005G013082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (240112075577 : Int) * (2199023255552 : Int) = (240112075577 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P03LogValue.lo) = N3.frac (240112075577) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (240112075581 : Int) * (2199023255552 : Int) = (240112075581 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P03LogValue.hi) = N3.frac (240112075581) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G013082P03AtanValue.lo = N3.frac (160423385769) (1099511627776) := by simp only [q11EdgeS005G013082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G013082P03AtanValue.hi = N3.frac (160423385771) (1099511627776) := by simp only [q11EdgeS005G013082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((240112075577 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1958911179975 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P03LogValue.lo) - (1 : Rat)) = N3.frac (-1958911179975) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (53270393539466961250 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (4685713369027794613068785254400 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (8638384678205211639 : Int) * (-1958911179975 : Int) * (4685713369027794613068785254400 : Int) = (-676873132922437271877923749161 : Int) * 53270393539466961250 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G013082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P03LogValue.lo) - (1 : Rat))) = N3.frac (-676873132922437271877923749161) (4685713369027794613068785254400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (2928570855642371633167990784 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (47028108966250000 : Int) * (160423385769 : Int) * (2928570855642371633167990784 : Int) = (471525529167455721956015625 : Int) * 42616314831573569 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G013082Y * q11EdgeS005G013082P03AtanValue.lo) = N3.frac (471525529167455721956015625) (2928570855642371633167990784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (4685713369027794613068785254400 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2928570855642371633167990784 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (4685713369027794613068785254400 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-676873132922437271877923749161 : Int) * 2928570855642371633167990784 + (471525529167455721956015625 : Int) * 4685713369027794613068785254400) * (4685713369027794613068785254400 : Int) = (77567713745491883251701250839 : Int) * 4685713369027794613068785254400 * 2928570855642371633167990784 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G013082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G013082Y * q11EdgeS005G013082P03AtanValue.lo)) = N3.frac (77567713745491883251701250839) (4685713369027794613068785254400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((240112075581 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1958911179971 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P03LogValue.hi) - (1 : Rat)) = N3.frac (-1958911179971) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (53270393539466961250 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (117142834225694865326719631360000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (8638384678205211639 : Int) * (-1958911179971 : Int) * (117142834225694865326719631360000 : Int) = (-16921828323026378258235272882469 : Int) * 53270393539466961250 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G013082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P03LogValue.hi) - (1 : Rat))) = N3.frac (-16921828323026378258235272882469) (117142834225694865326719631360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (2928570855642371633167990784 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (47028108966250000 : Int) * (160423385771 : Int) * (2928570855642371633167990784 : Int) = (471525529173334235576796875 : Int) * 42616314831573569 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G013082Y * q11EdgeS005G013082P03AtanValue.hi) = N3.frac (471525529173334235576796875) (2928570855642371633167990784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (117142834225694865326719631360000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (2928570855642371633167990784 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (117142834225694865326719631360000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-16921828323026378258235272882469 : Int) * 2928570855642371633167990784 + (471525529173334235576796875 : Int) * 117142834225694865326719631360000) * (117142834225694865326719631360000 : Int) = (1939192843906991164836602117531 : Int) * 117142834225694865326719631360000 * 2928570855642371633167990784 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G013082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G013082Y * q11EdgeS005G013082P03AtanValue.hi)) = N3.frac (1939192843906991164836602117531) (117142834225694865326719631360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (4685713369027794613068785254400 : Nat) := by decide +kernel
  have hInt79 : (18201412781 : Int) * 4685713369027794613068785254400 ≤ (77567713745491883251701250839 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (77567713745491883251701250839 : Int) * 1099511627776 < ((18201412781 : Int)+1) * 4685713369027794613068785254400 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G013082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G013082Y * q11EdgeS005G013082P03AtanValue.lo))) = N3.frac (18201412781) 1099511627776 := root129_rdn_cert (18201412781 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (117142834225694865326719631360000 : Nat) := by decide +kernel
  have hInt83 : ((18201412784 : Int)-1) * 117142834225694865326719631360000 < (1939192843906991164836602117531 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (1939192843906991164836602117531 : Int) * 1099511627776 ≤ (18201412784 : Int) * 117142834225694865326719631360000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G013082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G013082Y * q11EdgeS005G013082P03AtanValue.hi))) = N3.frac (18201412784) 1099511627776 := root129_rup_cert (18201412784 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G013082P03.g.lo = N3.frac (18201412781) (1099511627776) := by simp only [q11EdgeS005G013082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (18201412781 : Int) * 1099511627776 = (18201412781 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G013082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G013082Y * q11EdgeS005G013082P03AtanValue.lo))) = q11EdgeS005G013082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G013082P03.g.hi = N3.frac (1137588299) (68719476736) := by simp only [q11EdgeS005G013082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (18201412784 : Int) * 68719476736 = (1137588299 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G013082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G013082Y * q11EdgeS005G013082P03AtanValue.hi))) = q11EdgeS005G013082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G013082P03.l.lo = N3.frac (240112075577) (2199023255552) := by simp only [q11EdgeS005G013082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (240112075577 : Int) * 2199023255552 = (240112075577 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P03LogValue.lo) = q11EdgeS005G013082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G013082P03.l.hi = N3.frac (240112075581) (2199023255552) := by simp only [q11EdgeS005G013082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (240112075581 : Int) * 2199023255552 = (240112075581 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P03LogValue.hi) = q11EdgeS005G013082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G013082P03.a.lo = N3.frac (160423385769) (1099511627776) := by simp only [q11EdgeS005G013082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (160423385769 : Int) * 1099511627776 = (160423385769 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G013082P03AtanValue.lo = q11EdgeS005G013082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G013082P03.a.hi = N3.frac (160423385771) (1099511627776) := by simp only [q11EdgeS005G013082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (160423385771 : Int) * 1099511627776 = (160423385771 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G013082P03AtanValue.hi = q11EdgeS005G013082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G013082P03_exact : edge (q11EdgeS005G013082X - pinnedEdge 3) q11EdgeS005G013082Y = q11EdgeS005G013082P03 := by
  rw [q11EdgeS005G013082P03U_exact]
  exact q11EdgeS005G013082P03AtU_exact

end Li2Lean.P0.Q11Data
end
