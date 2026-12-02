/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G005.Coordinates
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

def q11EdgeS005G005082P07U : Rat := ((7108697819719138747 : Rat) / 44546974733595405625)
def q11EdgeS005G005082P07LogArgument : Rat := ((2613190839703271302797794246123436730009 : Rat) / 1984432957915587459954876654108281640625)
def q11EdgeS005G005082P07AtanArgument : Rat := ((7108697819719138747 : Rat) / 50622695058750000000)
theorem q11EdgeS005G005082P07U_exact : q11EdgeS005G005082X - pinnedEdge 7 = q11EdgeS005G005082P07U := by
  have hBridge1 : q11EdgeS005G005082X = N3.frac (457792355160111760601) (356375797868763245000) := by simp only [q11EdgeS005G005082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (44546974733595405625 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((457792355160111760601 : Int) * 32 - (36 : Int) * 356375797868763245000) * (44546974733595405625 : Int) = (7108697819719138747 : Int) * 356375797868763245000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G005082X - pinnedEdge 7) = N3.frac (7108697819719138747) (44546974733595405625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G005082P07U = N3.frac (7108697819719138747) (44546974733595405625) := by simp only [q11EdgeS005G005082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (44546974733595405625 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (44546974733595405625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (7108697819719138747 : Int) * 44546974733595405625 = (7108697819719138747 : Int) * 44546974733595405625 := by decide +kernel
  have hBridge12 : (q11EdgeS005G005082X - pinnedEdge 7) = q11EdgeS005G005082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G005082P07LogArgument_exact : q11EdgeS005G005082P07U ^ 2 + q11EdgeS005G005082Y ^ 2 = q11EdgeS005G005082P07LogArgument := by
  have hBridge1 : q11EdgeS005G005082P07U = N3.frac (7108697819719138747) (44546974733595405625) := by simp only [q11EdgeS005G005082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (44546974733595405625 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (44546974733595405625 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1984432957915587459954876654108281640625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (7108697819719138747 : Int) * (7108697819719138747 : Int) * (1984432957915587459954876654108281640625 : Int) = (50533584692079636846231746123436730009 : Int) * 44546974733595405625 * 44546974733595405625 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082P07U * q11EdgeS005G005082P07U) = N3.frac (50533584692079636846231746123436730009) (1984432957915587459954876654108281640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P07U ^ 2) = (q11EdgeS005G005082P07U * q11EdgeS005G005082P07U) := pow_two q11EdgeS005G005082P07U
  have hBridge8 : (q11EdgeS005G005082P07U ^ 2) = N3.frac (50533584692079636846231746123436730009) (1984432957915587459954876654108281640625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082Y = N3.frac (80996312094000000) (71275159573752649) := by simp only [q11EdgeS005G005082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (71275159573752649 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (71275159573752649 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5080148372263903897484484234517201 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (80996312094000000 : Int) * (80996312094000000 : Int) * (5080148372263903897484484234517201 : Int) = (6560402572828650664836000000000000 : Int) * 71275159573752649 * 71275159573752649 := by decide +kernel
  have hBridge14 : (q11EdgeS005G005082Y * q11EdgeS005G005082Y) = N3.frac (6560402572828650664836000000000000) (5080148372263903897484484234517201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G005082Y ^ 2) = (q11EdgeS005G005082Y * q11EdgeS005G005082Y) := pow_two q11EdgeS005G005082Y
  have hBridge16 : (q11EdgeS005G005082Y ^ 2) = N3.frac (6560402572828650664836000000000000) (5080148372263903897484484234517201) := hBridge15.trans hBridge14
  have hInt17 : (1984432957915587459954876654108281640625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5080148372263903897484484234517201 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1984432957915587459954876654108281640625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((50533584692079636846231746123436730009 : Int) * 5080148372263903897484484234517201 + (6560402572828650664836000000000000 : Int) * 1984432957915587459954876654108281640625) * (1984432957915587459954876654108281640625 : Int) = (2613190839703271302797794246123436730009 : Int) * 1984432957915587459954876654108281640625 * 5080148372263903897484484234517201 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G005082P07U ^ 2) + (q11EdgeS005G005082Y ^ 2)) = N3.frac (2613190839703271302797794246123436730009) (1984432957915587459954876654108281640625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G005082P07LogArgument = N3.frac (2613190839703271302797794246123436730009) (1984432957915587459954876654108281640625) := by simp only [q11EdgeS005G005082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1984432957915587459954876654108281640625 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1984432957915587459954876654108281640625 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2613190839703271302797794246123436730009 : Int) * 1984432957915587459954876654108281640625 = (2613190839703271302797794246123436730009 : Int) * 1984432957915587459954876654108281640625 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G005082P07U ^ 2) + (q11EdgeS005G005082Y ^ 2)) = q11EdgeS005G005082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G005082P07AtanArgument_exact : q11EdgeS005G005082P07U / q11EdgeS005G005082Y = q11EdgeS005G005082P07AtanArgument := by
  have hBridge1 : q11EdgeS005G005082P07U = N3.frac (7108697819719138747) (44546974733595405625) := by simp only [q11EdgeS005G005082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082Y = N3.frac (80996312094000000) (71275159573752649) := by simp only [q11EdgeS005G005082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (44546974733595405625 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (71275159573752649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (50622695058750000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (80996312094000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (7108697819719138747 : Int) * 71275159573752649 * (50622695058750000000 : Int) = (7108697819719138747 : Int) * 44546974733595405625 * (80996312094000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082P07U / q11EdgeS005G005082Y) = N3.frac (7108697819719138747) (50622695058750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G005082P07AtanArgument = N3.frac (7108697819719138747) (50622695058750000000) := by simp only [q11EdgeS005G005082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (50622695058750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (50622695058750000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (7108697819719138747 : Int) * 50622695058750000000 = (7108697819719138747 : Int) * 50622695058750000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G005082P07U / q11EdgeS005G005082Y) = q11EdgeS005G005082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G005082P07LogK : Int := 0
def q11EdgeS005G005082P07LogDown : Rat := ((1447886512059 : Rat) / 1099511627776)
def q11EdgeS005G005082P07LogUp : Rat := ((361971628015 : Rat) / 274877906944)
def q11EdgeS005G005082P07LogY : Rat := ((348374884283 : Rat) / 2547398139835)
theorem q11EdgeS005G005082P07LogK_exact : logRed q11EdgeS005G005082P07LogArgument = q11EdgeS005G005082P07LogK := by
  have hBridge1 : q11EdgeS005G005082P07LogArgument = N3.frac (2613190839703271302797794246123436730009) (1984432957915587459954876654108281640625) := by simp only [q11EdgeS005G005082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1984432957915587459954876654108281640625 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-878279104056515816478828876998856597361 : Int) * 2613190839703271302797794246123436730009 + (1156557544697315654876982710398245351338 : Int) * 1984432957915587459954876654108281640625 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G005082P07LogArgument.num = (2613190839703271302797794246123436730009 : Int) ∧ q11EdgeS005G005082P07LogArgument.den = (1984432957915587459954876654108281640625 : Nat) := N3.canonical hInt2 (-878279104056515816478828876998856597361) (1156557544697315654876982710398245351338) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 130 ≤ 2613190839703271302797794246123436730009 := by decide +kernel
  have hInt6 : (2613190839703271302797794246123436730009 : Nat) < 2 ^ (130 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 2613190839703271302797794246123436730009 = 130 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 1984432957915587459954876654108281640625 := by decide +kernel
  have hInt9 : (1984432957915587459954876654108281640625 : Nat) < 2 ^ (130 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 1984432957915587459954876654108281640625 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (1984432957915587459954876654108281640625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1984432957915587459954876654108281640625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2613190839703271302797794246123436730009 : Int) * 1 * (1984432957915587459954876654108281640625 : Int) = (2613190839703271302797794246123436730009 : Int) * 1984432957915587459954876654108281640625 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G005082P07LogArgument / pow2z (0 : Int)) = N3.frac (2613190839703271302797794246123436730009) (1984432957915587459954876654108281640625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1984432957915587459954876654108281640625 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (2613190839703271302797794246123436730009 : Int) * 3 ≤ (4 : Int) * 1984432957915587459954876654108281640625 := by decide +kernel
  have hBridge42 : (q11EdgeS005G005082P07LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (1984432957915587459954876654108281640625 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 1984432957915587459954876654108281640625 ≤ (2613190839703271302797794246123436730009 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G005082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (130 : Int) - 130 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G005082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G005082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2613190839703271302797794246123436730009 : Int) - (Nat.log2 1984432957915587459954876654108281640625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G005082P07LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G005082P07LogDown_exact : rdn (q11EdgeS005G005082P07LogArgument / pow2z q11EdgeS005G005082P07LogK) = q11EdgeS005G005082P07LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G005082P07LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G005082P07LogK]
  have hBridge8 : pow2z q11EdgeS005G005082P07LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082P07LogArgument = N3.frac (2613190839703271302797794246123436730009) (1984432957915587459954876654108281640625) := by simp only [q11EdgeS005G005082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1984432957915587459954876654108281640625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1984432957915587459954876654108281640625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2613190839703271302797794246123436730009 : Int) * 1 * (1984432957915587459954876654108281640625 : Int) = (2613190839703271302797794246123436730009 : Int) * 1984432957915587459954876654108281640625 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082P07LogArgument / pow2z q11EdgeS005G005082P07LogK) = N3.frac (2613190839703271302797794246123436730009) (1984432957915587459954876654108281640625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1984432957915587459954876654108281640625 : Nat) := by decide +kernel
  have hInt17 : (1447886512059 : Int) * 1984432957915587459954876654108281640625 ≤ (2613190839703271302797794246123436730009 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (2613190839703271302797794246123436730009 : Int) * 1099511627776 < ((1447886512059 : Int)+1) * 1984432957915587459954876654108281640625 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G005082P07LogArgument / pow2z q11EdgeS005G005082P07LogK)) = N3.frac (1447886512059) 1099511627776 := root129_rdn_cert (1447886512059 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G005082P07LogDown = N3.frac (1447886512059) (1099511627776) := by simp only [q11EdgeS005G005082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1447886512059 : Int) * 1099511627776 = (1447886512059 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G005082P07LogArgument / pow2z q11EdgeS005G005082P07LogK)) = q11EdgeS005G005082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G005082P07LogUp_exact : rup (q11EdgeS005G005082P07LogArgument / pow2z q11EdgeS005G005082P07LogK) = q11EdgeS005G005082P07LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G005082P07LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G005082P07LogK]
  have hBridge8 : pow2z q11EdgeS005G005082P07LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082P07LogArgument = N3.frac (2613190839703271302797794246123436730009) (1984432957915587459954876654108281640625) := by simp only [q11EdgeS005G005082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1984432957915587459954876654108281640625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1984432957915587459954876654108281640625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2613190839703271302797794246123436730009 : Int) * 1 * (1984432957915587459954876654108281640625 : Int) = (2613190839703271302797794246123436730009 : Int) * 1984432957915587459954876654108281640625 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082P07LogArgument / pow2z q11EdgeS005G005082P07LogK) = N3.frac (2613190839703271302797794246123436730009) (1984432957915587459954876654108281640625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1984432957915587459954876654108281640625 : Nat) := by decide +kernel
  have hInt17 : ((1447886512060 : Int)-1) * 1984432957915587459954876654108281640625 < (2613190839703271302797794246123436730009 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (2613190839703271302797794246123436730009 : Int) * 1099511627776 ≤ (1447886512060 : Int) * 1984432957915587459954876654108281640625 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G005082P07LogArgument / pow2z q11EdgeS005G005082P07LogK)) = N3.frac (1447886512060) 1099511627776 := root129_rup_cert (1447886512060 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G005082P07LogUp = N3.frac (361971628015) (274877906944) := by simp only [q11EdgeS005G005082P07LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1447886512060 : Int) * 274877906944 = (361971628015 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G005082P07LogArgument / pow2z q11EdgeS005G005082P07LogK)) = q11EdgeS005G005082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G005082P07LogY_exact : logCoordinate q11EdgeS005G005082P07LogDown = q11EdgeS005G005082P07LogY := by
  have hBridge1 : q11EdgeS005G005082P07LogDown = N3.frac (1447886512059) (1099511627776) := by simp only [q11EdgeS005G005082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1447886512059 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (348374884283 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G005082P07LogDown - (1 : Rat)) = N3.frac (348374884283) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1447886512059 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2547398139835 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G005082P07LogDown + (1 : Rat)) = N3.frac (2547398139835) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2547398139835 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2547398139835 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (348374884283 : Int) * 1099511627776 * (2547398139835 : Int) = (348374884283 : Int) * 1099511627776 * (2547398139835 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G005082P07LogDown - (1 : Rat)) / (q11EdgeS005G005082P07LogDown + (1 : Rat))) = N3.frac (348374884283) (2547398139835) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G005082P07LogDown = ((q11EdgeS005G005082P07LogDown - (1 : Rat)) / (q11EdgeS005G005082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G005082P07LogDown = N3.frac (348374884283) (2547398139835) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G005082P07LogY = N3.frac (348374884283) (2547398139835) := by simp only [q11EdgeS005G005082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2547398139835 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2547398139835 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (348374884283 : Int) * 2547398139835 = (348374884283 : Int) * 2547398139835 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G005082P07LogDown = q11EdgeS005G005082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G005082P07LogH0 : Rat := ((8024743724498265996153075888376474758832704524317444960221445768129375765098014423544748283958865483764087704610689084112179612 : Rat) / 7974464114570896260446141678336726306238357758182860426385111554559636863242726959025428771990753728622188150595548273017578125)
def q11EdgeS005G005082P07LogH1 : Rat := ((414284061060933003507912333295819045932627967764133798919542727360839484435901035621439885682573098983 : Rat) / 1228875408156944119460287521888061921778410810362568232014174108669435326936549517072985666397270703125)
def q11EdgeS005G005082P07LogH2 : Rat := ((38387695838071116244543639535312831649964096898912832373049881622522416731872 : Rat) / 189371316627230937363561907154643806253735730591259048708566434027972976828125)
def q11EdgeS005G005082P07LogH3 : Rat := ((4230480441638969735161651005697078814173826171869823 : Rat) / 29182368955462856233543309622916406804992230782033125)
def q11EdgeS005G005082P07LogH4 : Rat := ((72473895651175743115916276 : Rat) / 642434491000647003168895275)
def q11EdgeS005G005082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G005082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G005082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G005082P07LogP1 : Rat := ((121365059999193640424089 : Rat) / 6489237282834818213827225)
def q11EdgeS005G005082P07LogP2 : Rat := ((14729477788607872243376624076445663367771479921 : Rat) / 42110200512933414478417474203342578362182151200625)
def q11EdgeS005G005082P07LogP3 : Rat := ((1787643955571184475826726245666027278600454129743488981425741588216969 : Rat) / 273263083156177398793018625042776055200195859439046246332707697010062015625)
def q11EdgeS005G005082P07LogP4 : Rat := ((216957515925092654357884937569132554822406080525453905202402045052171773359926689282506166241 : Rat) / 1773268987239457603838798732883206236332483131836317795114248353058348235117676070812389129000390625)
def q11EdgeS005G005082P07LogP5 : Rat := ((26331061937524879731171905179562621259697422869185805407110703614839742694467115893336682523477047518918664774979449 : Rat) / 11507163224489027792851575293415189475091425336483204078477794451024007017666272668146361864344521974923792425101801259765625)
def q11EdgeS005G005082P07LogP6 : Rat := ((3195670911890190976129233306434889245792823288780670297881338671979303504827872198816421210644857025526044288196769677374685197260619546961 : Rat) / 74672712616019924002592876604973558923482751168773814497430894017999172033673580305448936627149168734094559358477309774438416591644775408437744140625)
theorem q11EdgeS005G005082P07LogH6_exact : hsum (q11EdgeS005G005082P07LogY ^ 2) 6 0 = q11EdgeS005G005082P07LogH6 := by
  have hBridge1 : q11EdgeS005G005082P07LogY = N3.frac (348374884283) (2547398139835) := by simp only [q11EdgeS005G005082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2547398139835 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2547398139835 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6489237282834818213827225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (348374884283 : Int) * (348374884283 : Int) * (6489237282834818213827225 : Int) = (121365059999193640424089 : Int) * 2547398139835 * 2547398139835 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082P07LogY * q11EdgeS005G005082P07LogY) = N3.frac (121365059999193640424089) (6489237282834818213827225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P07LogY ^ 2) = (q11EdgeS005G005082P07LogY * q11EdgeS005G005082P07LogY) := pow_two q11EdgeS005G005082P07LogY
  have hBridge8 : (q11EdgeS005G005082P07LogY ^ 2) = N3.frac (121365059999193640424089) (6489237282834818213827225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082P07LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G005082P07LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G005082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G005082P07LogH5_exact : hsum (q11EdgeS005G005082P07LogY ^ 2) 5 1 = q11EdgeS005G005082P07LogH5 := by
  have hBridge1 : q11EdgeS005G005082P07LogY = N3.frac (348374884283) (2547398139835) := by simp only [q11EdgeS005G005082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2547398139835 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2547398139835 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6489237282834818213827225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (348374884283 : Int) * (348374884283 : Int) * (6489237282834818213827225 : Int) = (121365059999193640424089 : Int) * 2547398139835 * 2547398139835 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082P07LogY * q11EdgeS005G005082P07LogY) = N3.frac (121365059999193640424089) (6489237282834818213827225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P07LogY ^ 2) = (q11EdgeS005G005082P07LogY * q11EdgeS005G005082P07LogY) := pow_two q11EdgeS005G005082P07LogY
  have hBridge8 : (q11EdgeS005G005082P07LogY ^ 2) = N3.frac (121365059999193640424089) (6489237282834818213827225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082P07LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G005082P07LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G005082P07LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G005082P07LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6489237282834818213827225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (121365059999193640424089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6489237282834818213827225 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G005082P07LogY ^ 2) * q11EdgeS005G005082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G005082P07LogY ^ 2) * q11EdgeS005G005082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G005082P07LogY ^ 2) * q11EdgeS005G005082P07LogH6)) = q11EdgeS005G005082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G005082P07LogY ^ 2) 5 0 q11EdgeS005G005082P07LogH6 q11EdgeS005G005082P07LogH5 q11EdgeS005G005082P07LogH6_exact hBridge32
theorem q11EdgeS005G005082P07LogH4_exact : hsum (q11EdgeS005G005082P07LogY ^ 2) 4 2 = q11EdgeS005G005082P07LogH4 := by
  have hBridge1 : q11EdgeS005G005082P07LogY = N3.frac (348374884283) (2547398139835) := by simp only [q11EdgeS005G005082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2547398139835 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2547398139835 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6489237282834818213827225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (348374884283 : Int) * (348374884283 : Int) * (6489237282834818213827225 : Int) = (121365059999193640424089 : Int) * 2547398139835 * 2547398139835 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082P07LogY * q11EdgeS005G005082P07LogY) = N3.frac (121365059999193640424089) (6489237282834818213827225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P07LogY ^ 2) = (q11EdgeS005G005082P07LogY * q11EdgeS005G005082P07LogY) := pow_two q11EdgeS005G005082P07LogY
  have hBridge8 : (q11EdgeS005G005082P07LogY ^ 2) = N3.frac (121365059999193640424089) (6489237282834818213827225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082P07LogH4 = N3.frac (72473895651175743115916276) (642434491000647003168895275) := by simp only [q11EdgeS005G005082P07LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G005082P07LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G005082P07LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6489237282834818213827225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (71381610111183000352099475 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (121365059999193640424089 : Int) * (1 : Int) * (71381610111183000352099475 : Int) = (121365059999193640424089 : Int) * 6489237282834818213827225 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G005082P07LogY ^ 2) * q11EdgeS005G005082P07LogH5) = N3.frac (121365059999193640424089) (71381610111183000352099475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (71381610111183000352099475 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (642434491000647003168895275 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 71381610111183000352099475 + (121365059999193640424089 : Int) * 9) * (642434491000647003168895275 : Int) = (72473895651175743115916276 : Int) * 9 * 71381610111183000352099475 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G005082P07LogY ^ 2) * q11EdgeS005G005082P07LogH5)) = N3.frac (72473895651175743115916276) (642434491000647003168895275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (642434491000647003168895275 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (642434491000647003168895275 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (72473895651175743115916276 : Int) * 642434491000647003168895275 = (72473895651175743115916276 : Int) * 642434491000647003168895275 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G005082P07LogY ^ 2) * q11EdgeS005G005082P07LogH5)) = q11EdgeS005G005082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G005082P07LogY ^ 2) 4 1 q11EdgeS005G005082P07LogH5 q11EdgeS005G005082P07LogH4 q11EdgeS005G005082P07LogH5_exact hBridge32
theorem q11EdgeS005G005082P07LogH3_exact : hsum (q11EdgeS005G005082P07LogY ^ 2) 3 3 = q11EdgeS005G005082P07LogH3 := by
  have hBridge1 : q11EdgeS005G005082P07LogY = N3.frac (348374884283) (2547398139835) := by simp only [q11EdgeS005G005082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2547398139835 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2547398139835 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6489237282834818213827225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (348374884283 : Int) * (348374884283 : Int) * (6489237282834818213827225 : Int) = (121365059999193640424089 : Int) * 2547398139835 * 2547398139835 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082P07LogY * q11EdgeS005G005082P07LogY) = N3.frac (121365059999193640424089) (6489237282834818213827225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P07LogY ^ 2) = (q11EdgeS005G005082P07LogY * q11EdgeS005G005082P07LogY) := pow_two q11EdgeS005G005082P07LogY
  have hBridge8 : (q11EdgeS005G005082P07LogY ^ 2) = N3.frac (121365059999193640424089) (6489237282834818213827225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082P07LogH3 = N3.frac (4230480441638969735161651005697078814173826171869823) (29182368955462856233543309622916406804992230782033125) := by simp only [q11EdgeS005G005082P07LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G005082P07LogH4 = N3.frac (72473895651175743115916276) (642434491000647003168895275) := by simp only [q11EdgeS005G005082P07LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6489237282834818213827225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (642434491000647003168895275 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4168909850780408033363329946130915257856032968861875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (121365059999193640424089 : Int) * (72473895651175743115916276 : Int) * (4168909850780408033363329946130915257856032968861875 : Int) = (8795798694080243114045865652309079473970457572564 : Int) * 6489237282834818213827225 * 642434491000647003168895275 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G005082P07LogY ^ 2) * q11EdgeS005G005082P07LogH4) = N3.frac (8795798694080243114045865652309079473970457572564) (4168909850780408033363329946130915257856032968861875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4168909850780408033363329946130915257856032968861875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (29182368955462856233543309622916406804992230782033125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4168909850780408033363329946130915257856032968861875 + (8795798694080243114045865652309079473970457572564 : Int) * 7) * (29182368955462856233543309622916406804992230782033125 : Int) = (4230480441638969735161651005697078814173826171869823 : Int) * 7 * 4168909850780408033363329946130915257856032968861875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G005082P07LogY ^ 2) * q11EdgeS005G005082P07LogH4)) = N3.frac (4230480441638969735161651005697078814173826171869823) (29182368955462856233543309622916406804992230782033125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29182368955462856233543309622916406804992230782033125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (29182368955462856233543309622916406804992230782033125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4230480441638969735161651005697078814173826171869823 : Int) * 29182368955462856233543309622916406804992230782033125 = (4230480441638969735161651005697078814173826171869823 : Int) * 29182368955462856233543309622916406804992230782033125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G005082P07LogY ^ 2) * q11EdgeS005G005082P07LogH4)) = q11EdgeS005G005082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G005082P07LogY ^ 2) 3 2 q11EdgeS005G005082P07LogH4 q11EdgeS005G005082P07LogH3 q11EdgeS005G005082P07LogH4_exact hBridge32
theorem q11EdgeS005G005082P07LogH2_exact : hsum (q11EdgeS005G005082P07LogY ^ 2) 2 4 = q11EdgeS005G005082P07LogH2 := by
  have hBridge1 : q11EdgeS005G005082P07LogY = N3.frac (348374884283) (2547398139835) := by simp only [q11EdgeS005G005082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2547398139835 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2547398139835 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6489237282834818213827225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (348374884283 : Int) * (348374884283 : Int) * (6489237282834818213827225 : Int) = (121365059999193640424089 : Int) * 2547398139835 * 2547398139835 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082P07LogY * q11EdgeS005G005082P07LogY) = N3.frac (121365059999193640424089) (6489237282834818213827225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P07LogY ^ 2) = (q11EdgeS005G005082P07LogY * q11EdgeS005G005082P07LogY) := pow_two q11EdgeS005G005082P07LogY
  have hBridge8 : (q11EdgeS005G005082P07LogY ^ 2) = N3.frac (121365059999193640424089) (6489237282834818213827225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082P07LogH2 = N3.frac (38387695838071116244543639535312831649964096898912832373049881622522416731872) (189371316627230937363561907154643806253735730591259048708566434027972976828125) := by simp only [q11EdgeS005G005082P07LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G005082P07LogH3 = N3.frac (4230480441638969735161651005697078814173826171869823) (29182368955462856233543309622916406804992230782033125) := by simp only [q11EdgeS005G005082P07LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6489237282834818213827225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (29182368955462856233543309622916406804992230782033125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (189371316627230937363561907154643806253735730591259048708566434027972976828125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (121365059999193640424089 : Int) * (4230480441638969735161651005697078814173826171869823 : Int) * (189371316627230937363561907154643806253735730591259048708566434027972976828125 : Int) = (513432512624928771831258104384070399216950780661022631336594816927821366247 : Int) * 6489237282834818213827225 * 29182368955462856233543309622916406804992230782033125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G005082P07LogY ^ 2) * q11EdgeS005G005082P07LogH3) = N3.frac (513432512624928771831258104384070399216950780661022631336594816927821366247) (189371316627230937363561907154643806253735730591259048708566434027972976828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (189371316627230937363561907154643806253735730591259048708566434027972976828125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (189371316627230937363561907154643806253735730591259048708566434027972976828125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 189371316627230937363561907154643806253735730591259048708566434027972976828125 + (513432512624928771831258104384070399216950780661022631336594816927821366247 : Int) * 5) * (189371316627230937363561907154643806253735730591259048708566434027972976828125 : Int) = (38387695838071116244543639535312831649964096898912832373049881622522416731872 : Int) * 5 * 189371316627230937363561907154643806253735730591259048708566434027972976828125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G005082P07LogY ^ 2) * q11EdgeS005G005082P07LogH3)) = N3.frac (38387695838071116244543639535312831649964096898912832373049881622522416731872) (189371316627230937363561907154643806253735730591259048708566434027972976828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (189371316627230937363561907154643806253735730591259048708566434027972976828125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (189371316627230937363561907154643806253735730591259048708566434027972976828125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (38387695838071116244543639535312831649964096898912832373049881622522416731872 : Int) * 189371316627230937363561907154643806253735730591259048708566434027972976828125 = (38387695838071116244543639535312831649964096898912832373049881622522416731872 : Int) * 189371316627230937363561907154643806253735730591259048708566434027972976828125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G005082P07LogY ^ 2) * q11EdgeS005G005082P07LogH3)) = q11EdgeS005G005082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G005082P07LogY ^ 2) 2 3 q11EdgeS005G005082P07LogH3 q11EdgeS005G005082P07LogH2 q11EdgeS005G005082P07LogH3_exact hBridge32
theorem q11EdgeS005G005082P07LogH1_exact : hsum (q11EdgeS005G005082P07LogY ^ 2) 1 5 = q11EdgeS005G005082P07LogH1 := by
  have hBridge1 : q11EdgeS005G005082P07LogY = N3.frac (348374884283) (2547398139835) := by simp only [q11EdgeS005G005082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2547398139835 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2547398139835 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6489237282834818213827225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (348374884283 : Int) * (348374884283 : Int) * (6489237282834818213827225 : Int) = (121365059999193640424089 : Int) * 2547398139835 * 2547398139835 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082P07LogY * q11EdgeS005G005082P07LogY) = N3.frac (121365059999193640424089) (6489237282834818213827225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P07LogY ^ 2) = (q11EdgeS005G005082P07LogY * q11EdgeS005G005082P07LogY) := pow_two q11EdgeS005G005082P07LogY
  have hBridge8 : (q11EdgeS005G005082P07LogY ^ 2) = N3.frac (121365059999193640424089) (6489237282834818213827225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082P07LogH1 = N3.frac (414284061060933003507912333295819045932627967764133798919542727360839484435901035621439885682573098983) (1228875408156944119460287521888061921778410810362568232014174108669435326936549517072985666397270703125) := by simp only [q11EdgeS005G005082P07LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G005082P07LogH2 = N3.frac (38387695838071116244543639535312831649964096898912832373049881622522416731872) (189371316627230937363561907154643806253735730591259048708566434027972976828125) := by simp only [q11EdgeS005G005082P07LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6489237282834818213827225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (189371316627230937363561907154643806253735730591259048708566434027972976828125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1228875408156944119460287521888061921778410810362568232014174108669435326936549517072985666397270703125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (121365059999193640424089 : Int) * (38387695838071116244543639535312831649964096898912832373049881622522416731872 : Int) * (1228875408156944119460287521888061921778410810362568232014174108669435326936549517072985666397270703125 : Int) = (4658925008618297021149825999798405339824364309944388248151357804361042123717863263777996883482864608 : Int) * 6489237282834818213827225 * 189371316627230937363561907154643806253735730591259048708566434027972976828125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G005082P07LogY ^ 2) * q11EdgeS005G005082P07LogH2) = N3.frac (4658925008618297021149825999798405339824364309944388248151357804361042123717863263777996883482864608) (1228875408156944119460287521888061921778410810362568232014174108669435326936549517072985666397270703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1228875408156944119460287521888061921778410810362568232014174108669435326936549517072985666397270703125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1228875408156944119460287521888061921778410810362568232014174108669435326936549517072985666397270703125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1228875408156944119460287521888061921778410810362568232014174108669435326936549517072985666397270703125 + (4658925008618297021149825999798405339824364309944388248151357804361042123717863263777996883482864608 : Int) * 3) * (1228875408156944119460287521888061921778410810362568232014174108669435326936549517072985666397270703125 : Int) = (414284061060933003507912333295819045932627967764133798919542727360839484435901035621439885682573098983 : Int) * 3 * 1228875408156944119460287521888061921778410810362568232014174108669435326936549517072985666397270703125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G005082P07LogY ^ 2) * q11EdgeS005G005082P07LogH2)) = N3.frac (414284061060933003507912333295819045932627967764133798919542727360839484435901035621439885682573098983) (1228875408156944119460287521888061921778410810362568232014174108669435326936549517072985666397270703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1228875408156944119460287521888061921778410810362568232014174108669435326936549517072985666397270703125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1228875408156944119460287521888061921778410810362568232014174108669435326936549517072985666397270703125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (414284061060933003507912333295819045932627967764133798919542727360839484435901035621439885682573098983 : Int) * 1228875408156944119460287521888061921778410810362568232014174108669435326936549517072985666397270703125 = (414284061060933003507912333295819045932627967764133798919542727360839484435901035621439885682573098983 : Int) * 1228875408156944119460287521888061921778410810362568232014174108669435326936549517072985666397270703125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G005082P07LogY ^ 2) * q11EdgeS005G005082P07LogH2)) = q11EdgeS005G005082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G005082P07LogY ^ 2) 1 4 q11EdgeS005G005082P07LogH2 q11EdgeS005G005082P07LogH1 q11EdgeS005G005082P07LogH2_exact hBridge32
theorem q11EdgeS005G005082P07LogH0_exact : hsum (q11EdgeS005G005082P07LogY ^ 2) 0 6 = q11EdgeS005G005082P07LogH0 := by
  have hBridge1 : q11EdgeS005G005082P07LogY = N3.frac (348374884283) (2547398139835) := by simp only [q11EdgeS005G005082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2547398139835 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2547398139835 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6489237282834818213827225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (348374884283 : Int) * (348374884283 : Int) * (6489237282834818213827225 : Int) = (121365059999193640424089 : Int) * 2547398139835 * 2547398139835 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082P07LogY * q11EdgeS005G005082P07LogY) = N3.frac (121365059999193640424089) (6489237282834818213827225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P07LogY ^ 2) = (q11EdgeS005G005082P07LogY * q11EdgeS005G005082P07LogY) := pow_two q11EdgeS005G005082P07LogY
  have hBridge8 : (q11EdgeS005G005082P07LogY ^ 2) = N3.frac (121365059999193640424089) (6489237282834818213827225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082P07LogH0 = N3.frac (8024743724498265996153075888376474758832704524317444960221445768129375765098014423544748283958865483764087704610689084112179612) (7974464114570896260446141678336726306238357758182860426385111554559636863242726959025428771990753728622188150595548273017578125) := by simp only [q11EdgeS005G005082P07LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G005082P07LogH1 = N3.frac (414284061060933003507912333295819045932627967764133798919542727360839484435901035621439885682573098983) (1228875408156944119460287521888061921778410810362568232014174108669435326936549517072985666397270703125) := by simp only [q11EdgeS005G005082P07LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6489237282834818213827225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1228875408156944119460287521888061921778410810362568232014174108669435326936549517072985666397270703125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7974464114570896260446141678336726306238357758182860426385111554559636863242726959025428771990753728622188150595548273017578125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (121365059999193640424089 : Int) * (414284061060933003507912333295819045932627967764133798919542727360839484435901035621439885682573098983 : Int) * (7974464114570896260446141678336726306238357758182860426385111554559636863242726959025428771990753728622188150595548273017578125 : Int) = (50279609927369735706934210039748452594346766134584533836334213569738901855287464519319511968111755141899554015140811094601487 : Int) * 6489237282834818213827225 * 1228875408156944119460287521888061921778410810362568232014174108669435326936549517072985666397270703125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G005082P07LogY ^ 2) * q11EdgeS005G005082P07LogH1) = N3.frac (50279609927369735706934210039748452594346766134584533836334213569738901855287464519319511968111755141899554015140811094601487) (7974464114570896260446141678336726306238357758182860426385111554559636863242726959025428771990753728622188150595548273017578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (7974464114570896260446141678336726306238357758182860426385111554559636863242726959025428771990753728622188150595548273017578125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (7974464114570896260446141678336726306238357758182860426385111554559636863242726959025428771990753728622188150595548273017578125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 7974464114570896260446141678336726306238357758182860426385111554559636863242726959025428771990753728622188150595548273017578125 + (50279609927369735706934210039748452594346766134584533836334213569738901855287464519319511968111755141899554015140811094601487 : Int) * 1) * (7974464114570896260446141678336726306238357758182860426385111554559636863242726959025428771990753728622188150595548273017578125 : Int) = (8024743724498265996153075888376474758832704524317444960221445768129375765098014423544748283958865483764087704610689084112179612 : Int) * 1 * 7974464114570896260446141678336726306238357758182860426385111554559636863242726959025428771990753728622188150595548273017578125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G005082P07LogY ^ 2) * q11EdgeS005G005082P07LogH1)) = N3.frac (8024743724498265996153075888376474758832704524317444960221445768129375765098014423544748283958865483764087704610689084112179612) (7974464114570896260446141678336726306238357758182860426385111554559636863242726959025428771990753728622188150595548273017578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7974464114570896260446141678336726306238357758182860426385111554559636863242726959025428771990753728622188150595548273017578125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (7974464114570896260446141678336726306238357758182860426385111554559636863242726959025428771990753728622188150595548273017578125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8024743724498265996153075888376474758832704524317444960221445768129375765098014423544748283958865483764087704610689084112179612 : Int) * 7974464114570896260446141678336726306238357758182860426385111554559636863242726959025428771990753728622188150595548273017578125 = (8024743724498265996153075888376474758832704524317444960221445768129375765098014423544748283958865483764087704610689084112179612 : Int) * 7974464114570896260446141678336726306238357758182860426385111554559636863242726959025428771990753728622188150595548273017578125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G005082P07LogY ^ 2) * q11EdgeS005G005082P07LogH1)) = q11EdgeS005G005082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G005082P07LogY ^ 2) 0 5 q11EdgeS005G005082P07LogH1 q11EdgeS005G005082P07LogH0 q11EdgeS005G005082P07LogH1_exact hBridge32
theorem q11EdgeS005G005082P07LogP0_exact : (q11EdgeS005G005082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G005082P07LogP0 := by
  have hBridge1 : q11EdgeS005G005082P07LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G005082P07LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G005082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G005082P07LogP1_exact : (q11EdgeS005G005082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G005082P07LogP1 := by
  have hBridge1 : q11EdgeS005G005082P07LogP1 = N3.frac (121365059999193640424089) (6489237282834818213827225) := by simp only [q11EdgeS005G005082P07LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082P07LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G005082P07LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082P07LogY = N3.frac (348374884283) (2547398139835) := by simp only [q11EdgeS005G005082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2547398139835 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2547398139835 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6489237282834818213827225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (348374884283 : Int) * (348374884283 : Int) * (6489237282834818213827225 : Int) = (121365059999193640424089 : Int) * 2547398139835 * 2547398139835 := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082P07LogY * q11EdgeS005G005082P07LogY) = N3.frac (121365059999193640424089) (6489237282834818213827225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P07LogY ^ 2) = (q11EdgeS005G005082P07LogY * q11EdgeS005G005082P07LogY) := pow_two q11EdgeS005G005082P07LogY
  have hBridge10 : (q11EdgeS005G005082P07LogY ^ 2) = N3.frac (121365059999193640424089) (6489237282834818213827225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6489237282834818213827225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6489237282834818213827225 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (121365059999193640424089 : Int) * (6489237282834818213827225 : Int) = (121365059999193640424089 : Int) * 1 * 6489237282834818213827225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082P07LogP0 * (q11EdgeS005G005082P07LogY ^ 2)) = N3.frac (121365059999193640424089) (6489237282834818213827225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6489237282834818213827225 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6489237282834818213827225 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (121365059999193640424089 : Int) * 6489237282834818213827225 = (121365059999193640424089 : Int) * 6489237282834818213827225 := by decide +kernel
  have hBridge19 : (q11EdgeS005G005082P07LogP0 * (q11EdgeS005G005082P07LogY ^ 2)) = q11EdgeS005G005082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P07LogY ^ 2) 0 q11EdgeS005G005082P07LogP0 q11EdgeS005G005082P07LogP1 q11EdgeS005G005082P07LogP0_exact hBridge19
theorem q11EdgeS005G005082P07LogP2_exact : (q11EdgeS005G005082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G005082P07LogP2 := by
  have hBridge1 : q11EdgeS005G005082P07LogP2 = N3.frac (14729477788607872243376624076445663367771479921) (42110200512933414478417474203342578362182151200625) := by simp only [q11EdgeS005G005082P07LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082P07LogP1 = N3.frac (121365059999193640424089) (6489237282834818213827225) := by simp only [q11EdgeS005G005082P07LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082P07LogY = N3.frac (348374884283) (2547398139835) := by simp only [q11EdgeS005G005082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2547398139835 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2547398139835 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6489237282834818213827225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (348374884283 : Int) * (348374884283 : Int) * (6489237282834818213827225 : Int) = (121365059999193640424089 : Int) * 2547398139835 * 2547398139835 := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082P07LogY * q11EdgeS005G005082P07LogY) = N3.frac (121365059999193640424089) (6489237282834818213827225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P07LogY ^ 2) = (q11EdgeS005G005082P07LogY * q11EdgeS005G005082P07LogY) := pow_two q11EdgeS005G005082P07LogY
  have hBridge10 : (q11EdgeS005G005082P07LogY ^ 2) = N3.frac (121365059999193640424089) (6489237282834818213827225) := hBridge9.trans hBridge8
  have hInt11 : (6489237282834818213827225 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6489237282834818213827225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (42110200512933414478417474203342578362182151200625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (121365059999193640424089 : Int) * (121365059999193640424089 : Int) * (42110200512933414478417474203342578362182151200625 : Int) = (14729477788607872243376624076445663367771479921 : Int) * 6489237282834818213827225 * 6489237282834818213827225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082P07LogP1 * (q11EdgeS005G005082P07LogY ^ 2)) = N3.frac (14729477788607872243376624076445663367771479921) (42110200512933414478417474203342578362182151200625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (42110200512933414478417474203342578362182151200625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (42110200512933414478417474203342578362182151200625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (14729477788607872243376624076445663367771479921 : Int) * 42110200512933414478417474203342578362182151200625 = (14729477788607872243376624076445663367771479921 : Int) * 42110200512933414478417474203342578362182151200625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G005082P07LogP1 * (q11EdgeS005G005082P07LogY ^ 2)) = q11EdgeS005G005082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P07LogY ^ 2) 1 q11EdgeS005G005082P07LogP1 q11EdgeS005G005082P07LogP2 q11EdgeS005G005082P07LogP1_exact hBridge19
theorem q11EdgeS005G005082P07LogP3_exact : (q11EdgeS005G005082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G005082P07LogP3 := by
  have hBridge1 : q11EdgeS005G005082P07LogP3 = N3.frac (1787643955571184475826726245666027278600454129743488981425741588216969) (273263083156177398793018625042776055200195859439046246332707697010062015625) := by simp only [q11EdgeS005G005082P07LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082P07LogP2 = N3.frac (14729477788607872243376624076445663367771479921) (42110200512933414478417474203342578362182151200625) := by simp only [q11EdgeS005G005082P07LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082P07LogY = N3.frac (348374884283) (2547398139835) := by simp only [q11EdgeS005G005082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2547398139835 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2547398139835 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6489237282834818213827225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (348374884283 : Int) * (348374884283 : Int) * (6489237282834818213827225 : Int) = (121365059999193640424089 : Int) * 2547398139835 * 2547398139835 := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082P07LogY * q11EdgeS005G005082P07LogY) = N3.frac (121365059999193640424089) (6489237282834818213827225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P07LogY ^ 2) = (q11EdgeS005G005082P07LogY * q11EdgeS005G005082P07LogY) := pow_two q11EdgeS005G005082P07LogY
  have hBridge10 : (q11EdgeS005G005082P07LogY ^ 2) = N3.frac (121365059999193640424089) (6489237282834818213827225) := hBridge9.trans hBridge8
  have hInt11 : (42110200512933414478417474203342578362182151200625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6489237282834818213827225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (273263083156177398793018625042776055200195859439046246332707697010062015625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (14729477788607872243376624076445663367771479921 : Int) * (121365059999193640424089 : Int) * (273263083156177398793018625042776055200195859439046246332707697010062015625 : Int) = (1787643955571184475826726245666027278600454129743488981425741588216969 : Int) * 42110200512933414478417474203342578362182151200625 * 6489237282834818213827225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082P07LogP2 * (q11EdgeS005G005082P07LogY ^ 2)) = N3.frac (1787643955571184475826726245666027278600454129743488981425741588216969) (273263083156177398793018625042776055200195859439046246332707697010062015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (273263083156177398793018625042776055200195859439046246332707697010062015625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (273263083156177398793018625042776055200195859439046246332707697010062015625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1787643955571184475826726245666027278600454129743488981425741588216969 : Int) * 273263083156177398793018625042776055200195859439046246332707697010062015625 = (1787643955571184475826726245666027278600454129743488981425741588216969 : Int) * 273263083156177398793018625042776055200195859439046246332707697010062015625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G005082P07LogP2 * (q11EdgeS005G005082P07LogY ^ 2)) = q11EdgeS005G005082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P07LogY ^ 2) 2 q11EdgeS005G005082P07LogP2 q11EdgeS005G005082P07LogP3 q11EdgeS005G005082P07LogP2_exact hBridge19
theorem q11EdgeS005G005082P07LogP4_exact : (q11EdgeS005G005082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G005082P07LogP4 := by
  have hBridge1 : q11EdgeS005G005082P07LogP4 = N3.frac (216957515925092654357884937569132554822406080525453905202402045052171773359926689282506166241) (1773268987239457603838798732883206236332483131836317795114248353058348235117676070812389129000390625) := by simp only [q11EdgeS005G005082P07LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082P07LogP3 = N3.frac (1787643955571184475826726245666027278600454129743488981425741588216969) (273263083156177398793018625042776055200195859439046246332707697010062015625) := by simp only [q11EdgeS005G005082P07LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082P07LogY = N3.frac (348374884283) (2547398139835) := by simp only [q11EdgeS005G005082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2547398139835 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2547398139835 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6489237282834818213827225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (348374884283 : Int) * (348374884283 : Int) * (6489237282834818213827225 : Int) = (121365059999193640424089 : Int) * 2547398139835 * 2547398139835 := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082P07LogY * q11EdgeS005G005082P07LogY) = N3.frac (121365059999193640424089) (6489237282834818213827225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P07LogY ^ 2) = (q11EdgeS005G005082P07LogY * q11EdgeS005G005082P07LogY) := pow_two q11EdgeS005G005082P07LogY
  have hBridge10 : (q11EdgeS005G005082P07LogY ^ 2) = N3.frac (121365059999193640424089) (6489237282834818213827225) := hBridge9.trans hBridge8
  have hInt11 : (273263083156177398793018625042776055200195859439046246332707697010062015625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6489237282834818213827225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1773268987239457603838798732883206236332483131836317795114248353058348235117676070812389129000390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1787643955571184475826726245666027278600454129743488981425741588216969 : Int) * (121365059999193640424089 : Int) * (1773268987239457603838798732883206236332483131836317795114248353058348235117676070812389129000390625 : Int) = (216957515925092654357884937569132554822406080525453905202402045052171773359926689282506166241 : Int) * 273263083156177398793018625042776055200195859439046246332707697010062015625 * 6489237282834818213827225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082P07LogP3 * (q11EdgeS005G005082P07LogY ^ 2)) = N3.frac (216957515925092654357884937569132554822406080525453905202402045052171773359926689282506166241) (1773268987239457603838798732883206236332483131836317795114248353058348235117676070812389129000390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1773268987239457603838798732883206236332483131836317795114248353058348235117676070812389129000390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1773268987239457603838798732883206236332483131836317795114248353058348235117676070812389129000390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (216957515925092654357884937569132554822406080525453905202402045052171773359926689282506166241 : Int) * 1773268987239457603838798732883206236332483131836317795114248353058348235117676070812389129000390625 = (216957515925092654357884937569132554822406080525453905202402045052171773359926689282506166241 : Int) * 1773268987239457603838798732883206236332483131836317795114248353058348235117676070812389129000390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G005082P07LogP3 * (q11EdgeS005G005082P07LogY ^ 2)) = q11EdgeS005G005082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P07LogY ^ 2) 3 q11EdgeS005G005082P07LogP3 q11EdgeS005G005082P07LogP4 q11EdgeS005G005082P07LogP3_exact hBridge19
theorem q11EdgeS005G005082P07LogP5_exact : (q11EdgeS005G005082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G005082P07LogP5 := by
  have hBridge1 : q11EdgeS005G005082P07LogP5 = N3.frac (26331061937524879731171905179562621259697422869185805407110703614839742694467115893336682523477047518918664774979449) (11507163224489027792851575293415189475091425336483204078477794451024007017666272668146361864344521974923792425101801259765625) := by simp only [q11EdgeS005G005082P07LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082P07LogP4 = N3.frac (216957515925092654357884937569132554822406080525453905202402045052171773359926689282506166241) (1773268987239457603838798732883206236332483131836317795114248353058348235117676070812389129000390625) := by simp only [q11EdgeS005G005082P07LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082P07LogY = N3.frac (348374884283) (2547398139835) := by simp only [q11EdgeS005G005082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2547398139835 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2547398139835 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6489237282834818213827225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (348374884283 : Int) * (348374884283 : Int) * (6489237282834818213827225 : Int) = (121365059999193640424089 : Int) * 2547398139835 * 2547398139835 := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082P07LogY * q11EdgeS005G005082P07LogY) = N3.frac (121365059999193640424089) (6489237282834818213827225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P07LogY ^ 2) = (q11EdgeS005G005082P07LogY * q11EdgeS005G005082P07LogY) := pow_two q11EdgeS005G005082P07LogY
  have hBridge10 : (q11EdgeS005G005082P07LogY ^ 2) = N3.frac (121365059999193640424089) (6489237282834818213827225) := hBridge9.trans hBridge8
  have hInt11 : (1773268987239457603838798732883206236332483131836317795114248353058348235117676070812389129000390625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6489237282834818213827225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (11507163224489027792851575293415189475091425336483204078477794451024007017666272668146361864344521974923792425101801259765625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (216957515925092654357884937569132554822406080525453905202402045052171773359926689282506166241 : Int) * (121365059999193640424089 : Int) * (11507163224489027792851575293415189475091425336483204078477794451024007017666272668146361864344521974923792425101801259765625 : Int) = (26331061937524879731171905179562621259697422869185805407110703614839742694467115893336682523477047518918664774979449 : Int) * 1773268987239457603838798732883206236332483131836317795114248353058348235117676070812389129000390625 * 6489237282834818213827225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082P07LogP4 * (q11EdgeS005G005082P07LogY ^ 2)) = N3.frac (26331061937524879731171905179562621259697422869185805407110703614839742694467115893336682523477047518918664774979449) (11507163224489027792851575293415189475091425336483204078477794451024007017666272668146361864344521974923792425101801259765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11507163224489027792851575293415189475091425336483204078477794451024007017666272668146361864344521974923792425101801259765625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (11507163224489027792851575293415189475091425336483204078477794451024007017666272668146361864344521974923792425101801259765625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (26331061937524879731171905179562621259697422869185805407110703614839742694467115893336682523477047518918664774979449 : Int) * 11507163224489027792851575293415189475091425336483204078477794451024007017666272668146361864344521974923792425101801259765625 = (26331061937524879731171905179562621259697422869185805407110703614839742694467115893336682523477047518918664774979449 : Int) * 11507163224489027792851575293415189475091425336483204078477794451024007017666272668146361864344521974923792425101801259765625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G005082P07LogP4 * (q11EdgeS005G005082P07LogY ^ 2)) = q11EdgeS005G005082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P07LogY ^ 2) 4 q11EdgeS005G005082P07LogP4 q11EdgeS005G005082P07LogP5 q11EdgeS005G005082P07LogP4_exact hBridge19
theorem q11EdgeS005G005082P07LogP6_exact : (q11EdgeS005G005082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G005082P07LogP6 := by
  have hBridge1 : q11EdgeS005G005082P07LogP6 = N3.frac (3195670911890190976129233306434889245792823288780670297881338671979303504827872198816421210644857025526044288196769677374685197260619546961) (74672712616019924002592876604973558923482751168773814497430894017999172033673580305448936627149168734094559358477309774438416591644775408437744140625) := by simp only [q11EdgeS005G005082P07LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082P07LogP5 = N3.frac (26331061937524879731171905179562621259697422869185805407110703614839742694467115893336682523477047518918664774979449) (11507163224489027792851575293415189475091425336483204078477794451024007017666272668146361864344521974923792425101801259765625) := by simp only [q11EdgeS005G005082P07LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082P07LogY = N3.frac (348374884283) (2547398139835) := by simp only [q11EdgeS005G005082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2547398139835 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2547398139835 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6489237282834818213827225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (348374884283 : Int) * (348374884283 : Int) * (6489237282834818213827225 : Int) = (121365059999193640424089 : Int) * 2547398139835 * 2547398139835 := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082P07LogY * q11EdgeS005G005082P07LogY) = N3.frac (121365059999193640424089) (6489237282834818213827225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P07LogY ^ 2) = (q11EdgeS005G005082P07LogY * q11EdgeS005G005082P07LogY) := pow_two q11EdgeS005G005082P07LogY
  have hBridge10 : (q11EdgeS005G005082P07LogY ^ 2) = N3.frac (121365059999193640424089) (6489237282834818213827225) := hBridge9.trans hBridge8
  have hInt11 : (11507163224489027792851575293415189475091425336483204078477794451024007017666272668146361864344521974923792425101801259765625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6489237282834818213827225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (74672712616019924002592876604973558923482751168773814497430894017999172033673580305448936627149168734094559358477309774438416591644775408437744140625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (26331061937524879731171905179562621259697422869185805407110703614839742694467115893336682523477047518918664774979449 : Int) * (121365059999193640424089 : Int) * (74672712616019924002592876604973558923482751168773814497430894017999172033673580305448936627149168734094559358477309774438416591644775408437744140625 : Int) = (3195670911890190976129233306434889245792823288780670297881338671979303504827872198816421210644857025526044288196769677374685197260619546961 : Int) * 11507163224489027792851575293415189475091425336483204078477794451024007017666272668146361864344521974923792425101801259765625 * 6489237282834818213827225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082P07LogP5 * (q11EdgeS005G005082P07LogY ^ 2)) = N3.frac (3195670911890190976129233306434889245792823288780670297881338671979303504827872198816421210644857025526044288196769677374685197260619546961) (74672712616019924002592876604973558923482751168773814497430894017999172033673580305448936627149168734094559358477309774438416591644775408437744140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (74672712616019924002592876604973558923482751168773814497430894017999172033673580305448936627149168734094559358477309774438416591644775408437744140625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (74672712616019924002592876604973558923482751168773814497430894017999172033673580305448936627149168734094559358477309774438416591644775408437744140625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3195670911890190976129233306434889245792823288780670297881338671979303504827872198816421210644857025526044288196769677374685197260619546961 : Int) * 74672712616019924002592876604973558923482751168773814497430894017999172033673580305448936627149168734094559358477309774438416591644775408437744140625 = (3195670911890190976129233306434889245792823288780670297881338671979303504827872198816421210644857025526044288196769677374685197260619546961 : Int) * 74672712616019924002592876604973558923482751168773814497430894017999172033673580305448936627149168734094559358477309774438416591644775408437744140625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G005082P07LogP5 * (q11EdgeS005G005082P07LogY ^ 2)) = q11EdgeS005G005082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P07LogY ^ 2) 5 q11EdgeS005G005082P07LogP5 q11EdgeS005G005082P07LogP6 q11EdgeS005G005082P07LogP5_exact hBridge19
def q11EdgeS005G005082P07LogPositive : QI := ⟨((151314135323 : Rat) / 549755813888), ((151314135337 : Rat) / 549755813888)⟩
theorem q11EdgeS005G005082P07LogPositive_exact : logPos q11EdgeS005G005082P07LogArgument q11EdgeS005G005082P07LogK = q11EdgeS005G005082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G005082P07LogArgument q11EdgeS005G005082P07LogK q11EdgeS005G005082P07LogDown q11EdgeS005G005082P07LogUp q11EdgeS005G005082P07LogY q11EdgeS005G005082P07LogH0 q11EdgeS005G005082P07LogP6 q11EdgeS005G005082P07LogPositive
    q11EdgeS005G005082P07LogDown_exact q11EdgeS005G005082P07LogUp_exact q11EdgeS005G005082P07LogY_exact q11EdgeS005G005082P07LogH0_exact q11EdgeS005G005082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G005082P07LogDown = N3.frac (1447886512059) (1099511627776) := by simp only [q11EdgeS005G005082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G005082P07LogUp = N3.frac (361971628015) (274877906944) := by simp only [q11EdgeS005G005082P07LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G005082P07LogY = N3.frac (348374884283) (2547398139835) := by simp only [q11EdgeS005G005082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G005082P07LogH0 = N3.frac (8024743724498265996153075888376474758832704524317444960221445768129375765098014423544748283958865483764087704610689084112179612) (7974464114570896260446141678336726306238357758182860426385111554559636863242726959025428771990753728622188150595548273017578125) := by simp only [q11EdgeS005G005082P07LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G005082P07LogP6 = N3.frac (3195670911890190976129233306434889245792823288780670297881338671979303504827872198816421210644857025526044288196769677374685197260619546961) (74672712616019924002592876604973558923482751168773814497430894017999172033673580305448936627149168734094559358477309774438416591644775408437744140625) := by simp only [q11EdgeS005G005082P07LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1447886512059 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G005082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2547398139835 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2547398139835 ≤ (348374884283 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G005082P07LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2547398139835 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (7974464114570896260446141678336726306238357758182860426385111554559636863242726959025428771990753728622188150595548273017578125 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (20314135051638861453089258998597841509275103109320259399952868127424184057997616941514183518232534398111752492334478518116925237881787109375 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (348374884283 : Int) * (8024743724498265996153075888376474758832704524317444960221445768129375765098014423544748283958865483764087704610689084112179612 : Int) * (20314135051638861453089258998597841509275103109320259399952868127424184057997616941514183518232534398111752492334478518116925237881787109375 : Int) = (2795619166422813848643981535767671818847813770815020447575367707527031331539045364955466634096532588038276869364811895242471826121411838196 : Int) * 2547398139835 * 7974464114570896260446141678336726306238357758182860426385111554559636863242726959025428771990753728622188150595548273017578125 := by decide +kernel
  have hBridge21 : (q11EdgeS005G005082P07LogY * q11EdgeS005G005082P07LogH0) = N3.frac (2795619166422813848643981535767671818847813770815020447575367707527031331539045364955466634096532588038276869364811895242471826121411838196) (20314135051638861453089258998597841509275103109320259399952868127424184057997616941514183518232534398111752492334478518116925237881787109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (20314135051638861453089258998597841509275103109320259399952868127424184057997616941514183518232534398111752492334478518116925237881787109375 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (20314135051638861453089258998597841509275103109320259399952868127424184057997616941514183518232534398111752492334478518116925237881787109375 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (2795619166422813848643981535767671818847813770815020447575367707527031331539045364955466634096532588038276869364811895242471826121411838196 : Int) * (20314135051638861453089258998597841509275103109320259399952868127424184057997616941514183518232534398111752492334478518116925237881787109375 : Int) = (5591238332845627697287963071535343637695627541630040895150735415054062663078090729910933268193065176076553738729623790484943652242823676392 : Int) * 1 * 20314135051638861453089258998597841509275103109320259399952868127424184057997616941514183518232534398111752492334478518116925237881787109375 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G005082P07LogY * q11EdgeS005G005082P07LogH0)) = N3.frac (5591238332845627697287963071535343637695627541630040895150735415054062663078090729910933268193065176076553738729623790484943652242823676392) (20314135051638861453089258998597841509275103109320259399952868127424184057997616941514183518232534398111752492334478518116925237881787109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2547398139835 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (74672712616019924002592876604973558923482751168773814497430894017999172033673580305448936627149168734094559358477309774438416591644775408437744140625 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (190221129214482691025503161580331334111039725427042587188612814807912119847150232451685112278578591392299022252779089857459485857318701678550661787231795654296875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (348374884283 : Int) * (3195670911890190976129233306434889245792823288780670297881338671979303504827872198816421210644857025526044288196769677374685197260619546961 : Int) * (190221129214482691025503161580331334111039725427042587188612814807912119847150232451685112278578591392299022252779089857459485857318701678550661787231795654296875 : Int) = (1113291484136294370111792468382764020276995957820833507191586499915922753065346309095783508818588834076715256103282739089809198829221363265426259313963 : Int) * 2547398139835 * 74672712616019924002592876604973558923482751168773814497430894017999172033673580305448936627149168734094559358477309774438416591644775408437744140625 := by decide +kernel
  have hBridge31 : (q11EdgeS005G005082P07LogY * q11EdgeS005G005082P07LogP6) = N3.frac (1113291484136294370111792468382764020276995957820833507191586499915922753065346309095783508818588834076715256103282739089809198829221363265426259313963) (190221129214482691025503161580331334111039725427042587188612814807912119847150232451685112278578591392299022252779089857459485857318701678550661787231795654296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2547398139835 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2547398139835 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (6489237282834818213827225 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (348374884283 : Int) * (348374884283 : Int) * (6489237282834818213827225 : Int) = (121365059999193640424089 : Int) * 2547398139835 * 2547398139835 := by decide +kernel
  have hBridge36 : (q11EdgeS005G005082P07LogY * q11EdgeS005G005082P07LogY) = N3.frac (121365059999193640424089) (6489237282834818213827225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G005082P07LogY ^ 2) = (q11EdgeS005G005082P07LogY * q11EdgeS005G005082P07LogY) := pow_two q11EdgeS005G005082P07LogY
  have hBridge38 : (q11EdgeS005G005082P07LogY ^ 2) = N3.frac (121365059999193640424089) (6489237282834818213827225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (6489237282834818213827225 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (6489237282834818213827225 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 6489237282834818213827225 - (121365059999193640424089 : Int) * 1) * (6489237282834818213827225 : Int) = (6367872222835624573403136 : Int) * 1 * 6489237282834818213827225 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G005082P07LogY ^ 2)) = N3.frac (6367872222835624573403136) (6489237282834818213827225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (190221129214482691025503161580331334111039725427042587188612814807912119847150232451685112278578591392299022252779089857459485857318701678550661787231795654296875 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (6489237282834818213827225 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (186663515622312600085733137321581655885157005586716785201636506646850507671719775905944746898901109970557401306799610184961552392477712844681406683545600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (6367872222835624573403136 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (1113291484136294370111792468382764020276995957820833507191586499915922753065346309095783508818588834076715256103282739089809198829221363265426259313963 : Int) * 6489237282834818213827225 * (186663515622312600085733137321581655885157005586716785201636506646850507671719775905944746898901109970557401306799610184961552392477712844681406683545600000000000 : Int) = (1113291484136294370111792468382764020276995957820833507191586499915922753065346309095783508818588834076715256103282739089809198829221363265426259313963 : Int) * 190221129214482691025503161580331334111039725427042587188612814807912119847150232451685112278578591392299022252779089857459485857318701678550661787231795654296875 * (6367872222835624573403136 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G005082P07LogY * q11EdgeS005G005082P07LogP6) / ((1 : Rat) - (q11EdgeS005G005082P07LogY ^ 2))) = N3.frac (1113291484136294370111792468382764020276995957820833507191586499915922753065346309095783508818588834076715256103282739089809198829221363265426259313963) (186663515622312600085733137321581655885157005586716785201636506646850507671719775905944746898901109970557401306799610184961552392477712844681406683545600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (186663515622312600085733137321581655885157005586716785201636506646850507671719775905944746898901109970557401306799610184961552392477712844681406683545600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (93331757811156300042866568660790827942578502793358392600818253323425253835859887952972373449450554985278700653399805092480776196238856422340703341772800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (1113291484136294370111792468382764020276995957820833507191586499915922753065346309095783508818588834076715256103282739089809198829221363265426259313963 : Int) * (93331757811156300042866568660790827942578502793358392600818253323425253835859887952972373449450554985278700653399805092480776196238856422340703341772800000000000 : Int) = (1113291484136294370111792468382764020276995957820833507191586499915922753065346309095783508818588834076715256103282739089809198829221363265426259313963 : Int) * 1 * 186663515622312600085733137321581655885157005586716785201636506646850507671719775905944746898901109970557401306799610184961552392477712844681406683545600000000000 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G005082P07LogY * q11EdgeS005G005082P07LogP6) / ((1 : Rat) - (q11EdgeS005G005082P07LogY ^ 2)))) = N3.frac (1113291484136294370111792468382764020276995957820833507191586499915922753065346309095783508818588834076715256103282739089809198829221363265426259313963) (93331757811156300042866568660790827942578502793358392600818253323425253835859887952972373449450554985278700653399805092480776196238856422340703341772800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G005082P07LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G005082P07LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G005082P07LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G005082P07LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((361971628015 : Int) * 1099511627776 - (1447886512059 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G005082P07LogUp - q11EdgeS005G005082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1447886512059 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1447886512059 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1447886512059 : Int) = (1 : Int) * 1099511627776 * (1447886512059 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G005082P07LogUp - q11EdgeS005G005082P07LogDown) / q11EdgeS005G005082P07LogDown) = N3.frac (1) (1447886512059) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (20314135051638861453089258998597841509275103109320259399952868127424184057997616941514183518232534398111752492334478518116925237881787109375 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (93331757811156300042866568660790827942578502793358392600818253323425253835859887952972373449450554985278700653399805092480776196238856422340703341772800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (21559636054377105309902177360642681254735634145265788690789016517711233636083634117136618266823078201599379850935354976363059301331175833560702471949516800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((5591238332845627697287963071535343637695627541630040895150735415054062663078090729910933268193065176076553738729623790484943652242823676392 : Int) * 93331757811156300042866568660790827942578502793358392600818253323425253835859887952972373449450554985278700653399805092480776196238856422340703341772800000000000 - (1113291484136294370111792468382764020276995957820833507191586499915922753065346309095783508818588834076715256103282739089809198829221363265426259313963 : Int) * 20314135051638861453089258998597841509275103109320259399952868127424184057997616941514183518232534398111752492334478518116925237881787109375) * (21559636054377105309902177360642681254735634145265788690789016517711233636083634117136618266823078201599379850935354976363059301331175833560702471949516800000000000 : Int) = (5934048544906402829563388292871675274598879673927386230097069077172051098287810966180012257632545174884926656273784852506760621060826242816440240771339558468802099 : Int) * 20314135051638861453089258998597841509275103109320259399952868127424184057997616941514183518232534398111752492334478518116925237881787109375 * 93331757811156300042866568660790827942578502793358392600818253323425253835859887952972373449450554985278700653399805092480776196238856422340703341772800000000000 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G005082P07LogY * q11EdgeS005G005082P07LogH0)) - ((2 : Rat) * ((q11EdgeS005G005082P07LogY * q11EdgeS005G005082P07LogP6) / ((1 : Rat) - (q11EdgeS005G005082P07LogY ^ 2))))) = N3.frac (5934048544906402829563388292871675274598879673927386230097069077172051098287810966180012257632545174884926656273784852506760621060826242816440240771339558468802099) (21559636054377105309902177360642681254735634145265788690789016517711233636083634117136618266823078201599379850935354976363059301331175833560702471949516800000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G005082P07LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (21559636054377105309902177360642681254735634145265788690789016517711233636083634117136618266823078201599379850935354976363059301331175833560702471949516800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (21559636054377105309902177360642681254735634145265788690789016517711233636083634117136618266823078201599379850935354976363059301331175833560702471949516800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((5934048544906402829563388292871675274598879673927386230097069077172051098287810966180012257632545174884926656273784852506760621060826242816440240771339558468802099 : Int) * 1 + (0 : Int) * 21559636054377105309902177360642681254735634145265788690789016517711233636083634117136618266823078201599379850935354976363059301331175833560702471949516800000000000) * (21559636054377105309902177360642681254735634145265788690789016517711233636083634117136618266823078201599379850935354976363059301331175833560702471949516800000000000 : Int) = (5934048544906402829563388292871675274598879673927386230097069077172051098287810966180012257632545174884926656273784852506760621060826242816440240771339558468802099 : Int) * 21559636054377105309902177360642681254735634145265788690789016517711233636083634117136618266823078201599379850935354976363059301331175833560702471949516800000000000 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G005082P07LogY * q11EdgeS005G005082P07LogH0)) - ((2 : Rat) * ((q11EdgeS005G005082P07LogY * q11EdgeS005G005082P07LogP6) / ((1 : Rat) - (q11EdgeS005G005082P07LogY ^ 2))))) + ((q11EdgeS005G005082P07LogK : Rat) * L2.lo)) = N3.frac (5934048544906402829563388292871675274598879673927386230097069077172051098287810966180012257632545174884926656273784852506760621060826242816440240771339558468802099) (21559636054377105309902177360642681254735634145265788690789016517711233636083634117136618266823078201599379850935354976363059301331175833560702471949516800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (20314135051638861453089258998597841509275103109320259399952868127424184057997616941514183518232534398111752492334478518116925237881787109375 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (93331757811156300042866568660790827942578502793358392600818253323425253835859887952972373449450554985278700653399805092480776196238856422340703341772800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (4311927210875421061980435472128536250947126829053157738157803303542246727216726823427323653364615640319875970187070995272611860266235166712140494389903360000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((5591238332845627697287963071535343637695627541630040895150735415054062663078090729910933268193065176076553738729623790484943652242823676392 : Int) * 93331757811156300042866568660790827942578502793358392600818253323425253835859887952972373449450554985278700653399805092480776196238856422340703341772800000000000 + (1113291484136294370111792468382764020276995957820833507191586499915922753065346309095783508818588834076715256103282739089809198829221363265426259313963 : Int) * 20314135051638861453089258998597841509275103109320259399952868127424184057997616941514183518232534398111752492334478518116925237881787109375) * (4311927210875421061980435472128536250947126829053157738157803303542246727216726823427323653364615640319875970187070995272611860266235166712140494389903360000000000 : Int) = (1186809709084148699046871258372664678998343330259071672522058831498912812249793455619240450486959431191822939523445460165295449304063618535108102119993298054370601 : Int) * 20314135051638861453089258998597841509275103109320259399952868127424184057997616941514183518232534398111752492334478518116925237881787109375 * 93331757811156300042866568660790827942578502793358392600818253323425253835859887952972373449450554985278700653399805092480776196238856422340703341772800000000000 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G005082P07LogY * q11EdgeS005G005082P07LogH0)) + ((2 : Rat) * ((q11EdgeS005G005082P07LogY * q11EdgeS005G005082P07LogP6) / ((1 : Rat) - (q11EdgeS005G005082P07LogY ^ 2))))) = N3.frac (1186809709084148699046871258372664678998343330259071672522058831498912812249793455619240450486959431191822939523445460165295449304063618535108102119993298054370601) (4311927210875421061980435472128536250947126829053157738157803303542246727216726823427323653364615640319875970187070995272611860266235166712140494389903360000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (4311927210875421061980435472128536250947126829053157738157803303542246727216726823427323653364615640319875970187070995272611860266235166712140494389903360000000000 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1447886512059 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (4311927210875421061980435472128536250947126829053157738157803303542246727216726823427323653364615640319875970187070995272611860266235166712140494389903360000000000 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((1186809709084148699046871258372664678998343330259071672522058831498912812249793455619240450486959431191822939523445460165295449304063618535108102119993298054370601 : Int) * 1447886512059 + (1 : Int) * 4311927210875421061980435472128536250947126829053157738157803303542246727216726823427323653364615640319875970187070995272611860266235166712140494389903360000000000) * (4311927210875421061980435472128536250947126829053157738157803303542246727216726823427323653364615640319875970187070995272611860266235166712140494389903360000000000 : Int) = (1186809709087126782739869784022369413908392659381666756418261359137544377990121993432525462352891854459866065452852095552442476962423997838388035421712338054370601 : Int) * 4311927210875421061980435472128536250947126829053157738157803303542246727216726823427323653364615640319875970187070995272611860266235166712140494389903360000000000 * 1447886512059 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G005082P07LogY * q11EdgeS005G005082P07LogH0)) + ((2 : Rat) * ((q11EdgeS005G005082P07LogY * q11EdgeS005G005082P07LogP6) / ((1 : Rat) - (q11EdgeS005G005082P07LogY ^ 2))))) + ((q11EdgeS005G005082P07LogUp - q11EdgeS005G005082P07LogDown) / q11EdgeS005G005082P07LogDown)) = N3.frac (1186809709087126782739869784022369413908392659381666756418261359137544377990121993432525462352891854459866065452852095552442476962423997838388035421712338054370601) (4311927210875421061980435472128536250947126829053157738157803303542246727216726823427323653364615640319875970187070995272611860266235166712140494389903360000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G005082P07LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (4311927210875421061980435472128536250947126829053157738157803303542246727216726823427323653364615640319875970187070995272611860266235166712140494389903360000000000 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (4311927210875421061980435472128536250947126829053157738157803303542246727216726823427323653364615640319875970187070995272611860266235166712140494389903360000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((1186809709087126782739869784022369413908392659381666756418261359137544377990121993432525462352891854459866065452852095552442476962423997838388035421712338054370601 : Int) * 1 + (0 : Int) * 4311927210875421061980435472128536250947126829053157738157803303542246727216726823427323653364615640319875970187070995272611860266235166712140494389903360000000000) * (4311927210875421061980435472128536250947126829053157738157803303542246727216726823427323653364615640319875970187070995272611860266235166712140494389903360000000000 : Int) = (1186809709087126782739869784022369413908392659381666756418261359137544377990121993432525462352891854459866065452852095552442476962423997838388035421712338054370601 : Int) * 4311927210875421061980435472128536250947126829053157738157803303542246727216726823427323653364615640319875970187070995272611860266235166712140494389903360000000000 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G005082P07LogY * q11EdgeS005G005082P07LogH0)) + ((2 : Rat) * ((q11EdgeS005G005082P07LogY * q11EdgeS005G005082P07LogP6) / ((1 : Rat) - (q11EdgeS005G005082P07LogY ^ 2))))) + ((q11EdgeS005G005082P07LogUp - q11EdgeS005G005082P07LogDown) / q11EdgeS005G005082P07LogDown)) + ((q11EdgeS005G005082P07LogK : Rat) * L2.hi)) = N3.frac (1186809709087126782739869784022369413908392659381666756418261359137544377990121993432525462352891854459866065452852095552442476962423997838388035421712338054370601) (4311927210875421061980435472128536250947126829053157738157803303542246727216726823427323653364615640319875970187070995272611860266235166712140494389903360000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (21559636054377105309902177360642681254735634145265788690789016517711233636083634117136618266823078201599379850935354976363059301331175833560702471949516800000000000 : Nat) := by decide +kernel
  have hInt113 : (302628270646 : Int) * 21559636054377105309902177360642681254735634145265788690789016517711233636083634117136618266823078201599379850935354976363059301331175833560702471949516800000000000 ≤ (5934048544906402829563388292871675274598879673927386230097069077172051098287810966180012257632545174884926656273784852506760621060826242816440240771339558468802099 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (5934048544906402829563388292871675274598879673927386230097069077172051098287810966180012257632545174884926656273784852506760621060826242816440240771339558468802099 : Int) * 1099511627776 < ((302628270646 : Int)+1) * 21559636054377105309902177360642681254735634145265788690789016517711233636083634117136618266823078201599379850935354976363059301331175833560702471949516800000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G005082P07LogY * q11EdgeS005G005082P07LogH0)) - ((2 : Rat) * ((q11EdgeS005G005082P07LogY * q11EdgeS005G005082P07LogP6) / ((1 : Rat) - (q11EdgeS005G005082P07LogY ^ 2))))) + ((q11EdgeS005G005082P07LogK : Rat) * L2.lo))) = N3.frac (302628270646) 1099511627776 := root129_rdn_cert (302628270646 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (4311927210875421061980435472128536250947126829053157738157803303542246727216726823427323653364615640319875970187070995272611860266235166712140494389903360000000000 : Nat) := by decide +kernel
  have hInt117 : ((302628270674 : Int)-1) * 4311927210875421061980435472128536250947126829053157738157803303542246727216726823427323653364615640319875970187070995272611860266235166712140494389903360000000000 < (1186809709087126782739869784022369413908392659381666756418261359137544377990121993432525462352891854459866065452852095552442476962423997838388035421712338054370601 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (1186809709087126782739869784022369413908392659381666756418261359137544377990121993432525462352891854459866065452852095552442476962423997838388035421712338054370601 : Int) * 1099511627776 ≤ (302628270674 : Int) * 4311927210875421061980435472128536250947126829053157738157803303542246727216726823427323653364615640319875970187070995272611860266235166712140494389903360000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G005082P07LogY * q11EdgeS005G005082P07LogH0)) + ((2 : Rat) * ((q11EdgeS005G005082P07LogY * q11EdgeS005G005082P07LogP6) / ((1 : Rat) - (q11EdgeS005G005082P07LogY ^ 2))))) + ((q11EdgeS005G005082P07LogUp - q11EdgeS005G005082P07LogDown) / q11EdgeS005G005082P07LogDown)) + ((q11EdgeS005G005082P07LogK : Rat) * L2.hi))) = N3.frac (302628270674) 1099511627776 := root129_rup_cert (302628270674 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G005082P07LogPositive.lo = N3.frac (151314135323) (549755813888) := by simp only [q11EdgeS005G005082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G005082P07LogPositive.hi = N3.frac (151314135337) (549755813888) := by simp only [q11EdgeS005G005082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (302628270646 : Int) * 549755813888 = (151314135323 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G005082P07LogY * q11EdgeS005G005082P07LogH0)) - ((2 : Rat) * ((q11EdgeS005G005082P07LogY * q11EdgeS005G005082P07LogP6) / ((1 : Rat) - (q11EdgeS005G005082P07LogY ^ 2))))) + ((q11EdgeS005G005082P07LogK : Rat) * L2.lo))) = q11EdgeS005G005082P07LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (302628270674 : Int) * 549755813888 = (151314135337 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G005082P07LogY * q11EdgeS005G005082P07LogH0)) + ((2 : Rat) * ((q11EdgeS005G005082P07LogY * q11EdgeS005G005082P07LogP6) / ((1 : Rat) - (q11EdgeS005G005082P07LogY ^ 2))))) + ((q11EdgeS005G005082P07LogUp - q11EdgeS005G005082P07LogDown) / q11EdgeS005G005082P07LogDown)) + ((q11EdgeS005G005082P07LogK : Rat) * L2.hi))) = q11EdgeS005G005082P07LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G005082P07LogValue : QI := ⟨((151314135323 : Rat) / 549755813888), ((151314135337 : Rat) / 549755813888)⟩
theorem q11EdgeS005G005082P07LogValue_exact : logI q11EdgeS005G005082P07LogArgument = q11EdgeS005G005082P07LogValue := by
  refine q11LogI082_exact q11EdgeS005G005082P07LogArgument q11EdgeS005G005082P07LogK q11EdgeS005G005082P07LogPositive q11EdgeS005G005082P07LogValue q11EdgeS005G005082P07LogK_exact q11EdgeS005G005082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G005082P07LogArgument = N3.frac (2613190839703271302797794246123436730009) (1984432957915587459954876654108281640625) := by simp only [q11EdgeS005G005082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1984432957915587459954876654108281640625 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1984432957915587459954876654108281640625 < (2613190839703271302797794246123436730009 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G005082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G005082P07LogPositive.lo = N3.frac (151314135323) (549755813888) := by simp only [q11EdgeS005G005082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G005082P07LogPositive.hi = N3.frac (151314135337) (549755813888) := by simp only [q11EdgeS005G005082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G005082P07LogValue.lo = N3.frac (151314135323) (549755813888) := by simp only [q11EdgeS005G005082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G005082P07LogValue.hi = N3.frac (151314135337) (549755813888) := by simp only [q11EdgeS005G005082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (151314135323 : Int) * 549755813888 = (151314135323 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G005082P07LogPositive.lo = q11EdgeS005G005082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (151314135337 : Int) * 549755813888 = (151314135337 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G005082P07LogPositive.hi = q11EdgeS005G005082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G005082P07AtanMagnitude : Rat := ((7108697819719138747 : Rat) / 50622695058750000000)
def q11EdgeS005G005082P07AtanReduced : Rat := ((7108697819719138747 : Rat) / 50622695058750000000)
def q11EdgeS005G005082P07AtanRatio : Rat := ((-22187903779873445012 : Rat) / 209599478054719138747)
def q11EdgeS005G005082P07AtanDown : Rat := ((-116392743095 : Rat) / 1099511627776)
def q11EdgeS005G005082P07AtanUp : Rat := ((-58196371547 : Rat) / 549755813888)
def q11EdgeS005G005082P07AtanIndex : Nat := 1
theorem q11EdgeS005G005082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G005082P07AtanArgument = q11EdgeS005G005082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS005G005082P07AtanArgument = N3.frac (7108697819719138747) (50622695058750000000) := by simp only [q11EdgeS005G005082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (50622695058750000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 50622695058750000000 ≤ (7108697819719138747 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G005082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G005082P07AtanMagnitude = N3.frac (7108697819719138747) (50622695058750000000) := by simp only [q11EdgeS005G005082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (50622695058750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (50622695058750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (7108697819719138747 : Int) * 50622695058750000000 = (7108697819719138747 : Int) * 50622695058750000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G005082P07AtanArgument = q11EdgeS005G005082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G005082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS005G005082P07AtanMagnitude = q11EdgeS005G005082P07AtanReduced := by
  have hBridge1 : q11EdgeS005G005082P07AtanMagnitude = N3.frac (7108697819719138747) (50622695058750000000) := by simp only [q11EdgeS005G005082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (50622695058750000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (7108697819719138747 : Int) * 1 ≤ (1 : Int) * 50622695058750000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G005082P07AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G005082P07AtanReduced = N3.frac (7108697819719138747) (50622695058750000000) := by simp only [q11EdgeS005G005082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (50622695058750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (50622695058750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (7108697819719138747 : Int) * 50622695058750000000 = (7108697819719138747 : Int) * 50622695058750000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G005082P07AtanMagnitude = q11EdgeS005G005082P07AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G005082P07AtanIndex_exact : atIdx q11EdgeS005G005082P07AtanReduced = q11EdgeS005G005082P07AtanIndex := by
  have hBridge1 : q11EdgeS005G005082P07AtanReduced = N3.frac (7108697819719138747) (50622695058750000000) := by simp only [q11EdgeS005G005082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (50622695058750000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 50622695058750000000 ≤ (7108697819719138747 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G005082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (50622695058750000000 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (7108697819719138747 : Int) * 8 < (3 : Int) * 50622695058750000000 := by decide +kernel
  have hBridge25 : q11EdgeS005G005082P07AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G005082P07AtanIndex]
theorem q11EdgeS005G005082P07AtanRatio_exact : (q11EdgeS005G005082P07AtanReduced - (q11EdgeS005G005082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS005G005082P07AtanReduced * ((q11EdgeS005G005082P07AtanIndex : Rat) / 4)) = q11EdgeS005G005082P07AtanRatio := by
  have hBridge1 : q11EdgeS005G005082P07AtanReduced = N3.frac (7108697819719138747) (50622695058750000000) := by simp only [q11EdgeS005G005082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G005082P07AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G005082P07AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G005082P07AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G005082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (50622695058750000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (50622695058750000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((7108697819719138747 : Int) * 4 - (1 : Int) * 50622695058750000000) * (50622695058750000000 : Int) = (-5546975944968361253 : Int) * 50622695058750000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G005082P07AtanReduced - ((q11EdgeS005G005082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (-5546975944968361253) (50622695058750000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (50622695058750000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (202490780235000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7108697819719138747 : Int) * (1 : Int) * (202490780235000000000 : Int) = (7108697819719138747 : Int) * 50622695058750000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G005082P07AtanReduced * ((q11EdgeS005G005082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (7108697819719138747) (202490780235000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (202490780235000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (202490780235000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 202490780235000000000 + (7108697819719138747 : Int) * 1) * (202490780235000000000 : Int) = (209599478054719138747 : Int) * 1 * 202490780235000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G005082P07AtanReduced * ((q11EdgeS005G005082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (209599478054719138747) (202490780235000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (50622695058750000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (202490780235000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (209599478054719138747 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (209599478054719138747 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-5546975944968361253 : Int) * 202490780235000000000 * (209599478054719138747 : Int) = (-22187903779873445012 : Int) * 50622695058750000000 * (209599478054719138747 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G005082P07AtanReduced - ((q11EdgeS005G005082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G005082P07AtanReduced * ((q11EdgeS005G005082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-22187903779873445012) (209599478054719138747) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G005082P07AtanRatio = N3.frac (-22187903779873445012) (209599478054719138747) := by simp only [q11EdgeS005G005082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (209599478054719138747 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (209599478054719138747 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-22187903779873445012 : Int) * 209599478054719138747 = (-22187903779873445012 : Int) * 209599478054719138747 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G005082P07AtanReduced - ((q11EdgeS005G005082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G005082P07AtanReduced * ((q11EdgeS005G005082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G005082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G005082P07AtanDown_exact : rdn q11EdgeS005G005082P07AtanRatio = q11EdgeS005G005082P07AtanDown := by
  have hBridge1 : q11EdgeS005G005082P07AtanRatio = N3.frac (-22187903779873445012) (209599478054719138747) := by simp only [q11EdgeS005G005082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (209599478054719138747 : Nat) := by decide +kernel
  have hInt3 : (-116392743095 : Int) * 209599478054719138747 ≤ (-22187903779873445012 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-22187903779873445012 : Int) * 1099511627776 < ((-116392743095 : Int)+1) * 209599478054719138747 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G005082P07AtanRatio) = N3.frac (-116392743095) 1099511627776 := root129_rdn_cert (-116392743095 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G005082P07AtanDown = N3.frac (-116392743095) (1099511627776) := by simp only [q11EdgeS005G005082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-116392743095 : Int) * 1099511627776 = (-116392743095 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G005082P07AtanRatio) = q11EdgeS005G005082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G005082P07AtanUp_exact : rup q11EdgeS005G005082P07AtanRatio = q11EdgeS005G005082P07AtanUp := by
  have hBridge1 : q11EdgeS005G005082P07AtanRatio = N3.frac (-22187903779873445012) (209599478054719138747) := by simp only [q11EdgeS005G005082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (209599478054719138747 : Nat) := by decide +kernel
  have hInt3 : ((-116392743094 : Int)-1) * 209599478054719138747 < (-22187903779873445012 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-22187903779873445012 : Int) * 1099511627776 ≤ (-116392743094 : Int) * 209599478054719138747 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G005082P07AtanRatio) = N3.frac (-116392743094) 1099511627776 := root129_rup_cert (-116392743094 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G005082P07AtanUp = N3.frac (-58196371547) (549755813888) := by simp only [q11EdgeS005G005082P07AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-116392743094 : Int) * 549755813888 = (-58196371547 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G005082P07AtanRatio) = q11EdgeS005G005082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G005082P07AtanH0 : Rat := ((1782859352744881836401690474496941915685277441700383554033539545216233239154750957022688907263968173541728938819336871715793 : Rat) / (693 * 2 ^ 400))
def q11EdgeS005G005082P07AtanH1 : Rat := ((490121807059996628483245718356896035754719461922784361030752354466136684037368765213610746616680191 : Rat) / (693 * 2 ^ 320))
def q11EdgeS005G005082P07AtanH2 : Rat := ((1214708971251306279683817032806928120751326110560419669049233612519461499893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G005082P07AtanH3 : Rat := ((143439145708244898331603521690728842627934595447199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G005082P07AtanH4 : Rat := ((13176258579954312890156711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G005082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G005082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G005082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G005082P07AtanP1 : Rat := ((13547270645178670179025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G005082P07AtanP2 : Rat := ((183528541933719702567916477475122825549950625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G005082P07AtanP3 : Rat := ((2486310828691123539699960933052514561594029658486776647248660640625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G005082P07AtanP4 : Rat := ((33682725704317111302319812005255724478411841216123709062396292306465064423476939937890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G005082P07AtanP5 : Rat := ((456309001183700250348755217072475793653380057261057742887286460934938871424095340480464570554865215349619140625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G005082P07AtanP6 : Rat := ((6181741536866741464961053225178303570153754941213175035494091354012370520084780348807052443822769828173706307330451082946035400390625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G005082P07AtanH6_exact : hsum (-q11EdgeS005G005082P07AtanDown ^ 2) 6 0 = q11EdgeS005G005082P07AtanH6 := by
  have hBridge1 : q11EdgeS005G005082P07AtanDown = N3.frac (-116392743095) (1099511627776) := by simp only [q11EdgeS005G005082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-116392743095 : Int) * (-116392743095 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13547270645178670179025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G005082P07AtanDown * q11EdgeS005G005082P07AtanDown) = N3.frac (13547270645178670179025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P07AtanDown ^ 2) = (q11EdgeS005G005082P07AtanDown * q11EdgeS005G005082P07AtanDown) := pow_two q11EdgeS005G005082P07AtanDown
  have hBridge8 : (q11EdgeS005G005082P07AtanDown ^ 2) = N3.frac (13547270645178670179025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082P07AtanDown ^ 2)) = N3.frac (-13547270645178670179025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13547270645178670179025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082P07AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G005082P07AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G005082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G005082P07AtanH5_exact : hsum (-q11EdgeS005G005082P07AtanDown ^ 2) 5 1 = q11EdgeS005G005082P07AtanH5 := by
  have hBridge1 : q11EdgeS005G005082P07AtanDown = N3.frac (-116392743095) (1099511627776) := by simp only [q11EdgeS005G005082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-116392743095 : Int) * (-116392743095 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13547270645178670179025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G005082P07AtanDown * q11EdgeS005G005082P07AtanDown) = N3.frac (13547270645178670179025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P07AtanDown ^ 2) = (q11EdgeS005G005082P07AtanDown * q11EdgeS005G005082P07AtanDown) := pow_two q11EdgeS005G005082P07AtanDown
  have hBridge8 : (q11EdgeS005G005082P07AtanDown ^ 2) = N3.frac (13547270645178670179025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082P07AtanDown ^ 2)) = N3.frac (-13547270645178670179025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13547270645178670179025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082P07AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G005082P07AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G005082P07AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G005082P07AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-13547270645178670179025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G005082P07AtanDown ^ 2)) * q11EdgeS005G005082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G005082P07AtanDown ^ 2)) * q11EdgeS005G005082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G005082P07AtanDown ^ 2)) * q11EdgeS005G005082P07AtanH6)) = q11EdgeS005G005082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G005082P07AtanDown ^ 2) 5 0 q11EdgeS005G005082P07AtanH6 q11EdgeS005G005082P07AtanH5 q11EdgeS005G005082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_fbc8c68d9d69bbb1 : q11EdgeS005G005082P07AtanH4 = N3.frac (13176258579954312890156711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G005082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P07AtanH4_exact : hsum (-q11EdgeS005G005082P07AtanDown ^ 2) 4 2 = q11EdgeS005G005082P07AtanH4 := by
  have hBridge1 : q11EdgeS005G005082P07AtanDown = N3.frac (-116392743095) (1099511627776) := by simp only [q11EdgeS005G005082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-116392743095 : Int) * (-116392743095 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13547270645178670179025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G005082P07AtanDown * q11EdgeS005G005082P07AtanDown) = N3.frac (13547270645178670179025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P07AtanDown ^ 2) = (q11EdgeS005G005082P07AtanDown * q11EdgeS005G005082P07AtanDown) := pow_two q11EdgeS005G005082P07AtanDown
  have hBridge8 : (q11EdgeS005G005082P07AtanDown ^ 2) = N3.frac (13547270645178670179025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082P07AtanDown ^ 2)) = N3.frac (-13547270645178670179025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13547270645178670179025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082P07AtanH4 = N3.frac (13176258579954312890156711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fbc8c68d9d69bbb1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G005082P07AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G005082P07AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-13547270645178670179025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-13547270645178670179025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G005082P07AtanDown ^ 2)) * q11EdgeS005G005082P07AtanH5) = N3.frac (-13547270645178670179025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-13547270645178670179025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13176258579954312890156711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G005082P07AtanDown ^ 2)) * q11EdgeS005G005082P07AtanH5)) = N3.frac (13176258579954312890156711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13176258579954312890156711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13176258579954312890156711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G005082P07AtanDown ^ 2)) * q11EdgeS005G005082P07AtanH5)) = q11EdgeS005G005082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G005082P07AtanDown ^ 2) 4 1 q11EdgeS005G005082P07AtanH5 q11EdgeS005G005082P07AtanH4 q11EdgeS005G005082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ce42ca2abaa71f3f : q11EdgeS005G005082P07AtanH3 = N3.frac (143439145708244898331603521690728842627934595447199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G005082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P07AtanH3_exact : hsum (-q11EdgeS005G005082P07AtanDown ^ 2) 3 3 = q11EdgeS005G005082P07AtanH3 := by
  have hBridge1 : q11EdgeS005G005082P07AtanDown = N3.frac (-116392743095) (1099511627776) := by simp only [q11EdgeS005G005082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-116392743095 : Int) * (-116392743095 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13547270645178670179025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G005082P07AtanDown * q11EdgeS005G005082P07AtanDown) = N3.frac (13547270645178670179025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P07AtanDown ^ 2) = (q11EdgeS005G005082P07AtanDown * q11EdgeS005G005082P07AtanDown) := pow_two q11EdgeS005G005082P07AtanDown
  have hBridge8 : (q11EdgeS005G005082P07AtanDown ^ 2) = N3.frac (13547270645178670179025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082P07AtanDown ^ 2)) = N3.frac (-13547270645178670179025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13547270645178670179025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082P07AtanH3 = N3.frac (143439145708244898331603521690728842627934595447199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ce42ca2abaa71f3f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G005082P07AtanH4 = N3.frac (13176258579954312890156711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fbc8c68d9d69bbb1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-13547270645178670179025 : Int) * (13176258579954312890156711 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-178502341073498652937325249740453759714675186775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G005082P07AtanDown ^ 2)) * q11EdgeS005G005082P07AtanH4) = N3.frac (-178502341073498652937325249740453759714675186775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-178502341073498652937325249740453759714675186775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143439145708244898331603521690728842627934595447199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G005082P07AtanDown ^ 2)) * q11EdgeS005G005082P07AtanH4)) = N3.frac (143439145708244898331603521690728842627934595447199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143439145708244898331603521690728842627934595447199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143439145708244898331603521690728842627934595447199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G005082P07AtanDown ^ 2)) * q11EdgeS005G005082P07AtanH4)) = q11EdgeS005G005082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G005082P07AtanDown ^ 2) 3 2 q11EdgeS005G005082P07AtanH4 q11EdgeS005G005082P07AtanH3 q11EdgeS005G005082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d7344a05ed58516f : q11EdgeS005G005082P07AtanH2 = N3.frac (1214708971251306279683817032806928120751326110560419669049233612519461499893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G005082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P07AtanH2_exact : hsum (-q11EdgeS005G005082P07AtanDown ^ 2) 2 4 = q11EdgeS005G005082P07AtanH2 := by
  have hBridge1 : q11EdgeS005G005082P07AtanDown = N3.frac (-116392743095) (1099511627776) := by simp only [q11EdgeS005G005082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-116392743095 : Int) * (-116392743095 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13547270645178670179025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G005082P07AtanDown * q11EdgeS005G005082P07AtanDown) = N3.frac (13547270645178670179025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P07AtanDown ^ 2) = (q11EdgeS005G005082P07AtanDown * q11EdgeS005G005082P07AtanDown) := pow_two q11EdgeS005G005082P07AtanDown
  have hBridge8 : (q11EdgeS005G005082P07AtanDown ^ 2) = N3.frac (13547270645178670179025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082P07AtanDown ^ 2)) = N3.frac (-13547270645178670179025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13547270645178670179025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082P07AtanH2 = N3.frac (1214708971251306279683817032806928120751326110560419669049233612519461499893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d7344a05ed58516f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G005082P07AtanH3 = N3.frac (143439145708244898331603521690728842627934595447199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ce42ca2abaa71f3f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-13547270645178670179025 : Int) * (143439145708244898331603521690728842627934595447199 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1943208928022812143481627041582882143424045994876853785807896995264800975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G005082P07AtanDown ^ 2)) * q11EdgeS005G005082P07AtanH3) = N3.frac (-1943208928022812143481627041582882143424045994876853785807896995264800975) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1943208928022812143481627041582882143424045994876853785807896995264800975 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1214708971251306279683817032806928120751326110560419669049233612519461499893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G005082P07AtanDown ^ 2)) * q11EdgeS005G005082P07AtanH3)) = N3.frac (1214708971251306279683817032806928120751326110560419669049233612519461499893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1214708971251306279683817032806928120751326110560419669049233612519461499893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1214708971251306279683817032806928120751326110560419669049233612519461499893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G005082P07AtanDown ^ 2)) * q11EdgeS005G005082P07AtanH3)) = q11EdgeS005G005082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G005082P07AtanDown ^ 2) 2 3 q11EdgeS005G005082P07AtanH3 q11EdgeS005G005082P07AtanH2 q11EdgeS005G005082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6459cf6a8bed6ffd : q11EdgeS005G005082P07AtanH1 = N3.frac (490121807059996628483245718356896035754719461922784361030752354466136684037368765213610746616680191) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G005082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P07AtanH1_exact : hsum (-q11EdgeS005G005082P07AtanDown ^ 2) 1 5 = q11EdgeS005G005082P07AtanH1 := by
  have hBridge1 : q11EdgeS005G005082P07AtanDown = N3.frac (-116392743095) (1099511627776) := by simp only [q11EdgeS005G005082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-116392743095 : Int) * (-116392743095 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13547270645178670179025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G005082P07AtanDown * q11EdgeS005G005082P07AtanDown) = N3.frac (13547270645178670179025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P07AtanDown ^ 2) = (q11EdgeS005G005082P07AtanDown * q11EdgeS005G005082P07AtanDown) := pow_two q11EdgeS005G005082P07AtanDown
  have hBridge8 : (q11EdgeS005G005082P07AtanDown ^ 2) = N3.frac (13547270645178670179025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082P07AtanDown ^ 2)) = N3.frac (-13547270645178670179025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13547270645178670179025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082P07AtanH1 = N3.frac (490121807059996628483245718356896035754719461922784361030752354466136684037368765213610746616680191) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6459cf6a8bed6ffd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G005082P07AtanH2 = N3.frac (1214708971251306279683817032806928120751326110560419669049233612519461499893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d7344a05ed58516f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-13547270645178670179025 : Int) * (1214708971251306279683817032806928120751326110560419669049233612519461499893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-3291198237733600550004295768270502718505282741602428827014256940796072617959201841693495465668865 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G005082P07AtanDown ^ 2)) * q11EdgeS005G005082P07AtanH2) = N3.frac (-3291198237733600550004295768270502718505282741602428827014256940796072617959201841693495465668865) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-3291198237733600550004295768270502718505282741602428827014256940796072617959201841693495465668865 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (490121807059996628483245718356896035754719461922784361030752354466136684037368765213610746616680191 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G005082P07AtanDown ^ 2)) * q11EdgeS005G005082P07AtanH2)) = N3.frac (490121807059996628483245718356896035754719461922784361030752354466136684037368765213610746616680191) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (490121807059996628483245718356896035754719461922784361030752354466136684037368765213610746616680191 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (490121807059996628483245718356896035754719461922784361030752354466136684037368765213610746616680191 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G005082P07AtanDown ^ 2)) * q11EdgeS005G005082P07AtanH2)) = q11EdgeS005G005082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G005082P07AtanDown ^ 2) 1 4 q11EdgeS005G005082P07AtanH2 q11EdgeS005G005082P07AtanH1 q11EdgeS005G005082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_251c6249d1299e27 : q11EdgeS005G005082P07AtanH0 = N3.frac (1782859352744881836401690474496941915685277441700383554033539545216233239154750957022688907263968173541728938819336871715793) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G005082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P07AtanH0_exact : hsum (-q11EdgeS005G005082P07AtanDown ^ 2) 0 6 = q11EdgeS005G005082P07AtanH0 := by
  have hBridge1 : q11EdgeS005G005082P07AtanDown = N3.frac (-116392743095) (1099511627776) := by simp only [q11EdgeS005G005082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-116392743095 : Int) * (-116392743095 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13547270645178670179025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G005082P07AtanDown * q11EdgeS005G005082P07AtanDown) = N3.frac (13547270645178670179025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P07AtanDown ^ 2) = (q11EdgeS005G005082P07AtanDown * q11EdgeS005G005082P07AtanDown) := pow_two q11EdgeS005G005082P07AtanDown
  have hBridge8 : (q11EdgeS005G005082P07AtanDown ^ 2) = N3.frac (13547270645178670179025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082P07AtanDown ^ 2)) = N3.frac (-13547270645178670179025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13547270645178670179025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082P07AtanH0 = N3.frac (1782859352744881836401690474496941915685277441700383554033539545216233239154750957022688907263968173541728938819336871715793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_251c6249d1299e27
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G005082P07AtanH1 = N3.frac (490121807059996628483245718356896035754719461922784361030752354466136684037368765213610746616680191) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6459cf6a8bed6ffd
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-13547270645178670179025 : Int) * (490121807059996628483245718356896035754719461922784361030752354466136684037368765213610746616680191 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-6639812769345816229861511701145313225208672730268340358107388866435562902919990855655322559167343643351959357777141193775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G005082P07AtanDown ^ 2)) * q11EdgeS005G005082P07AtanH1) = N3.frac (-6639812769345816229861511701145313225208672730268340358107388866435562902919990855655322559167343643351959357777141193775) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-6639812769345816229861511701145313225208672730268340358107388866435562902919990855655322559167343643351959357777141193775 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1782859352744881836401690474496941915685277441700383554033539545216233239154750957022688907263968173541728938819336871715793 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G005082P07AtanDown ^ 2)) * q11EdgeS005G005082P07AtanH1)) = N3.frac (1782859352744881836401690474496941915685277441700383554033539545216233239154750957022688907263968173541728938819336871715793) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1782859352744881836401690474496941915685277441700383554033539545216233239154750957022688907263968173541728938819336871715793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1782859352744881836401690474496941915685277441700383554033539545216233239154750957022688907263968173541728938819336871715793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G005082P07AtanDown ^ 2)) * q11EdgeS005G005082P07AtanH1)) = q11EdgeS005G005082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G005082P07AtanDown ^ 2) 0 5 q11EdgeS005G005082P07AtanH1 q11EdgeS005G005082P07AtanH0 q11EdgeS005G005082P07AtanH1_exact hBridge33
theorem q11EdgeS005G005082P07AtanP0_exact : (q11EdgeS005G005082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G005082P07AtanP0 := by
  have hBridge1 : q11EdgeS005G005082P07AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G005082P07AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G005082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6723f69a32da42c3 : q11EdgeS005G005082P07AtanP1 = N3.frac (13547270645178670179025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G005082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P07AtanP1_exact : (q11EdgeS005G005082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G005082P07AtanP1 := by
  have hBridge1 : q11EdgeS005G005082P07AtanP1 = N3.frac (13547270645178670179025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6723f69a32da42c3
  have hBridge2 : q11EdgeS005G005082P07AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G005082P07AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082P07AtanDown = N3.frac (-116392743095) (1099511627776) := by simp only [q11EdgeS005G005082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-116392743095 : Int) * (-116392743095 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13547270645178670179025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G005082P07AtanDown * q11EdgeS005G005082P07AtanDown) = N3.frac (13547270645178670179025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P07AtanDown ^ 2) = (q11EdgeS005G005082P07AtanDown * q11EdgeS005G005082P07AtanDown) := pow_two q11EdgeS005G005082P07AtanDown
  have hBridge10 : (q11EdgeS005G005082P07AtanDown ^ 2) = N3.frac (13547270645178670179025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (13547270645178670179025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13547270645178670179025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G005082P07AtanP0 * (q11EdgeS005G005082P07AtanDown ^ 2)) = N3.frac (13547270645178670179025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13547270645178670179025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (13547270645178670179025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G005082P07AtanP0 * (q11EdgeS005G005082P07AtanDown ^ 2)) = q11EdgeS005G005082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P07AtanDown ^ 2) 0 q11EdgeS005G005082P07AtanP0 q11EdgeS005G005082P07AtanP1 q11EdgeS005G005082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_76271f09b8c52576 : q11EdgeS005G005082P07AtanP2 = N3.frac (183528541933719702567916477475122825549950625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G005082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P07AtanP2_exact : (q11EdgeS005G005082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G005082P07AtanP2 := by
  have hBridge1 : q11EdgeS005G005082P07AtanP2 = N3.frac (183528541933719702567916477475122825549950625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_76271f09b8c52576
  have hBridge2 : q11EdgeS005G005082P07AtanP1 = N3.frac (13547270645178670179025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6723f69a32da42c3
  have hBridge3 : q11EdgeS005G005082P07AtanDown = N3.frac (-116392743095) (1099511627776) := by simp only [q11EdgeS005G005082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-116392743095 : Int) * (-116392743095 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13547270645178670179025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G005082P07AtanDown * q11EdgeS005G005082P07AtanDown) = N3.frac (13547270645178670179025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P07AtanDown ^ 2) = (q11EdgeS005G005082P07AtanDown * q11EdgeS005G005082P07AtanDown) := pow_two q11EdgeS005G005082P07AtanDown
  have hBridge10 : (q11EdgeS005G005082P07AtanDown ^ 2) = N3.frac (13547270645178670179025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13547270645178670179025 : Int) * (13547270645178670179025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (183528541933719702567916477475122825549950625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G005082P07AtanP1 * (q11EdgeS005G005082P07AtanDown ^ 2)) = N3.frac (183528541933719702567916477475122825549950625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (183528541933719702567916477475122825549950625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (183528541933719702567916477475122825549950625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G005082P07AtanP1 * (q11EdgeS005G005082P07AtanDown ^ 2)) = q11EdgeS005G005082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P07AtanDown ^ 2) 1 q11EdgeS005G005082P07AtanP1 q11EdgeS005G005082P07AtanP2 q11EdgeS005G005082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f2c2d656ba3ea87e : q11EdgeS005G005082P07AtanP3 = N3.frac (2486310828691123539699960933052514561594029658486776647248660640625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G005082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P07AtanP3_exact : (q11EdgeS005G005082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G005082P07AtanP3 := by
  have hBridge1 : q11EdgeS005G005082P07AtanP3 = N3.frac (2486310828691123539699960933052514561594029658486776647248660640625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f2c2d656ba3ea87e
  have hBridge2 : q11EdgeS005G005082P07AtanP2 = N3.frac (183528541933719702567916477475122825549950625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_76271f09b8c52576
  have hBridge3 : q11EdgeS005G005082P07AtanDown = N3.frac (-116392743095) (1099511627776) := by simp only [q11EdgeS005G005082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-116392743095 : Int) * (-116392743095 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13547270645178670179025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G005082P07AtanDown * q11EdgeS005G005082P07AtanDown) = N3.frac (13547270645178670179025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P07AtanDown ^ 2) = (q11EdgeS005G005082P07AtanDown * q11EdgeS005G005082P07AtanDown) := pow_two q11EdgeS005G005082P07AtanDown
  have hBridge10 : (q11EdgeS005G005082P07AtanDown ^ 2) = N3.frac (13547270645178670179025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (183528541933719702567916477475122825549950625 : Int) * (13547270645178670179025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2486310828691123539699960933052514561594029658486776647248660640625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G005082P07AtanP2 * (q11EdgeS005G005082P07AtanDown ^ 2)) = N3.frac (2486310828691123539699960933052514561594029658486776647248660640625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2486310828691123539699960933052514561594029658486776647248660640625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2486310828691123539699960933052514561594029658486776647248660640625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G005082P07AtanP2 * (q11EdgeS005G005082P07AtanDown ^ 2)) = q11EdgeS005G005082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P07AtanDown ^ 2) 2 q11EdgeS005G005082P07AtanP2 q11EdgeS005G005082P07AtanP3 q11EdgeS005G005082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_750c6b6de9196ae3 : q11EdgeS005G005082P07AtanP4 = N3.frac (33682725704317111302319812005255724478411841216123709062396292306465064423476939937890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G005082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P07AtanP4_exact : (q11EdgeS005G005082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G005082P07AtanP4 := by
  have hBridge1 : q11EdgeS005G005082P07AtanP4 = N3.frac (33682725704317111302319812005255724478411841216123709062396292306465064423476939937890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_750c6b6de9196ae3
  have hBridge2 : q11EdgeS005G005082P07AtanP3 = N3.frac (2486310828691123539699960933052514561594029658486776647248660640625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f2c2d656ba3ea87e
  have hBridge3 : q11EdgeS005G005082P07AtanDown = N3.frac (-116392743095) (1099511627776) := by simp only [q11EdgeS005G005082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-116392743095 : Int) * (-116392743095 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13547270645178670179025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G005082P07AtanDown * q11EdgeS005G005082P07AtanDown) = N3.frac (13547270645178670179025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P07AtanDown ^ 2) = (q11EdgeS005G005082P07AtanDown * q11EdgeS005G005082P07AtanDown) := pow_two q11EdgeS005G005082P07AtanDown
  have hBridge10 : (q11EdgeS005G005082P07AtanDown ^ 2) = N3.frac (13547270645178670179025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2486310828691123539699960933052514561594029658486776647248660640625 : Int) * (13547270645178670179025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (33682725704317111302319812005255724478411841216123709062396292306465064423476939937890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G005082P07AtanP3 * (q11EdgeS005G005082P07AtanDown ^ 2)) = N3.frac (33682725704317111302319812005255724478411841216123709062396292306465064423476939937890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (33682725704317111302319812005255724478411841216123709062396292306465064423476939937890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (33682725704317111302319812005255724478411841216123709062396292306465064423476939937890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G005082P07AtanP3 * (q11EdgeS005G005082P07AtanDown ^ 2)) = q11EdgeS005G005082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P07AtanDown ^ 2) 3 q11EdgeS005G005082P07AtanP3 q11EdgeS005G005082P07AtanP4 q11EdgeS005G005082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_bc20e26926700e41 : q11EdgeS005G005082P07AtanP5 = N3.frac (456309001183700250348755217072475793653380057261057742887286460934938871424095340480464570554865215349619140625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G005082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P07AtanP5_exact : (q11EdgeS005G005082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G005082P07AtanP5 := by
  have hBridge1 : q11EdgeS005G005082P07AtanP5 = N3.frac (456309001183700250348755217072475793653380057261057742887286460934938871424095340480464570554865215349619140625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bc20e26926700e41
  have hBridge2 : q11EdgeS005G005082P07AtanP4 = N3.frac (33682725704317111302319812005255724478411841216123709062396292306465064423476939937890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_750c6b6de9196ae3
  have hBridge3 : q11EdgeS005G005082P07AtanDown = N3.frac (-116392743095) (1099511627776) := by simp only [q11EdgeS005G005082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-116392743095 : Int) * (-116392743095 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13547270645178670179025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G005082P07AtanDown * q11EdgeS005G005082P07AtanDown) = N3.frac (13547270645178670179025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P07AtanDown ^ 2) = (q11EdgeS005G005082P07AtanDown * q11EdgeS005G005082P07AtanDown) := pow_two q11EdgeS005G005082P07AtanDown
  have hBridge10 : (q11EdgeS005G005082P07AtanDown ^ 2) = N3.frac (13547270645178670179025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (33682725704317111302319812005255724478411841216123709062396292306465064423476939937890625 : Int) * (13547270645178670179025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (456309001183700250348755217072475793653380057261057742887286460934938871424095340480464570554865215349619140625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G005082P07AtanP4 * (q11EdgeS005G005082P07AtanDown ^ 2)) = N3.frac (456309001183700250348755217072475793653380057261057742887286460934938871424095340480464570554865215349619140625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (456309001183700250348755217072475793653380057261057742887286460934938871424095340480464570554865215349619140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (456309001183700250348755217072475793653380057261057742887286460934938871424095340480464570554865215349619140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G005082P07AtanP4 * (q11EdgeS005G005082P07AtanDown ^ 2)) = q11EdgeS005G005082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P07AtanDown ^ 2) 4 q11EdgeS005G005082P07AtanP4 q11EdgeS005G005082P07AtanP5 q11EdgeS005G005082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ab4a7bbe4b3b02a7 : q11EdgeS005G005082P07AtanP6 = N3.frac (6181741536866741464961053225178303570153754941213175035494091354012370520084780348807052443822769828173706307330451082946035400390625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G005082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P07AtanP6_exact : (q11EdgeS005G005082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G005082P07AtanP6 := by
  have hBridge1 : q11EdgeS005G005082P07AtanP6 = N3.frac (6181741536866741464961053225178303570153754941213175035494091354012370520084780348807052443822769828173706307330451082946035400390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ab4a7bbe4b3b02a7
  have hBridge2 : q11EdgeS005G005082P07AtanP5 = N3.frac (456309001183700250348755217072475793653380057261057742887286460934938871424095340480464570554865215349619140625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bc20e26926700e41
  have hBridge3 : q11EdgeS005G005082P07AtanDown = N3.frac (-116392743095) (1099511627776) := by simp only [q11EdgeS005G005082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-116392743095 : Int) * (-116392743095 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13547270645178670179025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G005082P07AtanDown * q11EdgeS005G005082P07AtanDown) = N3.frac (13547270645178670179025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P07AtanDown ^ 2) = (q11EdgeS005G005082P07AtanDown * q11EdgeS005G005082P07AtanDown) := pow_two q11EdgeS005G005082P07AtanDown
  have hBridge10 : (q11EdgeS005G005082P07AtanDown ^ 2) = N3.frac (13547270645178670179025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (456309001183700250348755217072475793653380057261057742887286460934938871424095340480464570554865215349619140625 : Int) * (13547270645178670179025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (6181741536866741464961053225178303570153754941213175035494091354012370520084780348807052443822769828173706307330451082946035400390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G005082P07AtanP5 * (q11EdgeS005G005082P07AtanDown ^ 2)) = N3.frac (6181741536866741464961053225178303570153754941213175035494091354012370520084780348807052443822769828173706307330451082946035400390625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6181741536866741464961053225178303570153754941213175035494091354012370520084780348807052443822769828173706307330451082946035400390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (6181741536866741464961053225178303570153754941213175035494091354012370520084780348807052443822769828173706307330451082946035400390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G005082P07AtanP5 * (q11EdgeS005G005082P07AtanDown ^ 2)) = q11EdgeS005G005082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P07AtanDown ^ 2) 5 q11EdgeS005G005082P07AtanP5 q11EdgeS005G005082P07AtanP6 q11EdgeS005G005082P07AtanP5_exact hBridge19
def q11EdgeS005G005082P07AtanSeries : QI := ⟨((-3261264271796099885235708528023433222751798921702987553502261324876228094829280125076974963040579087543966001773247238351452808126115107684703227265755725380355 : Rat) / (9009 * 2 ^ 520)), ((-3261264271766978811887463567551651153112857030384908198185380814071521703424052931842344589952728379471149177587374149394089407149329442698136991214547079841021 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS005G005082P07AtanShifted : QI := ⟨((2057115458899863845209221145704111556407841619847350243323515771701569182732146328271233250053120523448743644724087011831474245953746644393598094631835876518049692316450159649 : Rat) / (4295825958251953125 * 2 ^ 520)), ((2057115458913749855097913010953697057392612316304737989567593861140816995879911447126916067334404947012886331562519387283112402580501174364064073273869497725974286919452066783 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G005082P07AtanPositive : QI := ⟨((2057115458899863845209221145704111556407841619847350243323515771701569182732146328271233250053120523448743644724087011831474245953746644393598094631835876518049692316450159649 : Rat) / (4295825958251953125 * 2 ^ 520)), ((2057115458913749855097913010953697057392612316304737989567593861140816995879911447126916067334404947012886331562519387283112402580501174364064073273869497725974286919452066783 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G005082P07AtanValue : QI := ⟨((153396012785 : Rat) / 1099511627776), ((153396012787 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_7ec56e5161b3a688 : q11EdgeS005G005082P07AtanSeries.lo = N3.frac (-3261264271796099885235708528023433222751798921702987553502261324876228094829280125076974963040579087543966001773247238351452808126115107684703227265755725380355) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G005082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_052c58772937e947 : q11EdgeS005G005082P07AtanSeries.hi = N3.frac (-3261264271766978811887463567551651153112857030384908198185380814071521703424052931842344589952728379471149177587374149394089407149329442698136991214547079841021) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G005082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P07AtanSeries_exact : atser q11EdgeS005G005082P07AtanRatio = q11EdgeS005G005082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G005082P07AtanRatio q11EdgeS005G005082P07AtanDown q11EdgeS005G005082P07AtanUp q11EdgeS005G005082P07AtanH0 q11EdgeS005G005082P07AtanP6 q11EdgeS005G005082P07AtanSeries
    q11EdgeS005G005082P07AtanDown_exact q11EdgeS005G005082P07AtanUp_exact q11EdgeS005G005082P07AtanH0_exact q11EdgeS005G005082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G005082P07AtanDown = N3.frac (-116392743095) (1099511627776) := by simp only [q11EdgeS005G005082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G005082P07AtanUp = N3.frac (-58196371547) (549755813888) := by simp only [q11EdgeS005G005082P07AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G005082P07AtanH0 = N3.frac (1782859352744881836401690474496941915685277441700383554033539545216233239154750957022688907263968173541728938819336871715793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_251c6249d1299e27
  have hBridge7 : q11EdgeS005G005082P07AtanP6 = N3.frac (6181741536866741464961053225178303570153754941213175035494091354012370520084780348807052443822769828173706307330451082946035400390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ab4a7bbe4b3b02a7
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-116392743095 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G005082P07AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (-116392743095 : Int) * (1782859352744881836401690474496941915685277441700383554033539545216233239154750957022688907263968173541728938819336871715793 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (-207511890618553014660433778621831209755493648145631582967588819299876171628538623089447216069281326973298832638126049127877266503199335 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G005082P07AtanDown * q11EdgeS005G005082P07AtanH0) = N3.frac (-207511890618553014660433778621831209755493648145631582967588819299876171628538623089447216069281326973298832638126049127877266503199335) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G005082P07AtanDown) = N3.frac (116392743095) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-116392743095) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (116392743095 : Int) * (6181741536866741464961053225178303570153754941213175035494091354012370520084780348807052443822769828173706307330451082946035400390625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (719509854580221110580995812218799473008827308522211909535531281358022539396179376758203744818055568321939491263094308167802434106441478271484375 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G005082P07AtanDown) * q11EdgeS005G005082P07AtanP6) = N3.frac (719509854580221110580995812218799473008827308522211909535531281358022539396179376758203744818055568321939491263094308167802434106441478271484375) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (719509854580221110580995812218799473008827308522211909535531281358022539396179376758203744818055568321939491263094308167802434106441478271484375 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (719509854580221110580995812218799473008827308522211909535531281358022539396179376758203744818055568321939491263094308167802434106441478271484375 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G005082P07AtanDown) * q11EdgeS005G005082P07AtanP6) / (13 : Rat)) = N3.frac (719509854580221110580995812218799473008827308522211909535531281358022539396179376758203744818055568321939491263094308167802434106441478271484375) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt33 : ((-207511890618553014660433778621831209755493648145631582967588819299876171628538623089447216069281326973298832638126049127877266503199335 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (719509854580221110580995812218799473008827308522211909535531281358022539396179376758203744818055568321939491263094308167802434106441478271484375 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-3261264271796099885235708528023433222751798921702987553502261324876228094829280125076974963040579087543966001773247238351452808126115107684703227265755725380355 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G005082P07AtanDown * q11EdgeS005G005082P07AtanH0) - (((-q11EdgeS005G005082P07AtanDown) * q11EdgeS005G005082P07AtanP6) / (13 : Rat))) = N3.frac (-3261264271796099885235708528023433222751798921702987553502261324876228094829280125076974963040579087543966001773247238351452808126115107684703227265755725380355) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt38 : ((-207511890618553014660433778621831209755493648145631582967588819299876171628538623089447216069281326973298832638126049127877266503199335 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (719509854580221110580995812218799473008827308522211909535531281358022539396179376758203744818055568321939491263094308167802434106441478271484375 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-3261264271795102644577260341564167962556063665633397318852649539169611848473317905837371858424392217153648176755553030216562159414994533511031699376871448036605 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G005082P07AtanDown * q11EdgeS005G005082P07AtanH0) + (((-q11EdgeS005G005082P07AtanDown) * q11EdgeS005G005082P07AtanP6) / (13 : Rat))) = N3.frac (-3261264271795102644577260341564167962556063665633397318852649539169611848473317905837371858424392217153648176755553030216562159414994533511031699376871448036605) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-58196371547 : Int) * 1099511627776 - (-116392743095 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G005082P07AtanUp - q11EdgeS005G005082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt48 : ((-3261264271795102644577260341564167962556063665633397318852649539169611848473317905837371858424392217153648176755553030216562159414994533511031699376871448036605 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-3261264271766978811887463567551651153112857030384908198185380814071521703424052931842344589952728379471149177587374149394089407149329442698136991214547079841021 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G005082P07AtanDown * q11EdgeS005G005082P07AtanH0) + (((-q11EdgeS005G005082P07AtanDown) * q11EdgeS005G005082P07AtanP6) / (13 : Rat))) + (q11EdgeS005G005082P07AtanUp - q11EdgeS005G005082P07AtanDown)) = N3.frac (-3261264271766978811887463567551651153112857030384908198185380814071521703424052931842344589952728379471149177587374149394089407149329442698136991214547079841021) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G005082P07AtanSeries.lo = N3.frac (-3261264271796099885235708528023433222751798921702987553502261324876228094829280125076974963040579087543966001773247238351452808126115107684703227265755725380355) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7ec56e5161b3a688
  have hBridge53 : q11EdgeS005G005082P07AtanSeries.hi = N3.frac (-3261264271766978811887463567551651153112857030384908198185380814071521703424052931842344589952728379471149177587374149394089407149329442698136991214547079841021) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_052c58772937e947
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt56 : (-3261264271796099885235708528023433222751798921702987553502261324876228094829280125076974963040579087543966001773247238351452808126115107684703227265755725380355 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (-3261264271796099885235708528023433222751798921702987553502261324876228094829280125076974963040579087543966001773247238351452808126115107684703227265755725380355 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G005082P07AtanDown * q11EdgeS005G005082P07AtanH0) - (((-q11EdgeS005G005082P07AtanDown) * q11EdgeS005G005082P07AtanP6) / (13 : Rat))) = q11EdgeS005G005082P07AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt60 : (-3261264271766978811887463567551651153112857030384908198185380814071521703424052931842344589952728379471149177587374149394089407149329442698136991214547079841021 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (-3261264271766978811887463567551651153112857030384908198185380814071521703424052931842344589952728379471149177587374149394089407149329442698136991214547079841021 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G005082P07AtanDown * q11EdgeS005G005082P07AtanH0) + (((-q11EdgeS005G005082P07AtanDown) * q11EdgeS005G005082P07AtanP6) / (13 : Rat))) + (q11EdgeS005G005082P07AtanUp - q11EdgeS005G005082P07AtanDown)) = q11EdgeS005G005082P07AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_7368c726f58199e6 : q11EdgeS005G005082P07AtanShifted.lo = N3.frac (2057115458899863845209221145704111556407841619847350243323515771701569182732146328271233250053120523448743644724087011831474245953746644393598094631835876518049692316450159649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G005082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_384f6b567183bede : q11EdgeS005G005082P07AtanShifted.hi = N3.frac (2057115458913749855097913010953697057392612316304737989567593861140816995879911447126916067334404947012886331562519387283112402580501174364064073273869497725974286919452066783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G005082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P07AtanShifted_exact : atanS q11EdgeS005G005082P07AtanReduced = q11EdgeS005G005082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G005082P07AtanReduced q11EdgeS005G005082P07AtanRatio q11EdgeS005G005082P07AtanIndex q11EdgeS005G005082P07AtanSeries q11EdgeS005G005082P07AtanShifted
    q11EdgeS005G005082P07AtanIndex_exact q11EdgeS005G005082P07AtanRatio_exact q11EdgeS005G005082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G005082P07AtanSeries.lo = N3.frac (-3261264271796099885235708528023433222751798921702987553502261324876228094829280125076974963040579087543966001773247238351452808126115107684703227265755725380355) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7ec56e5161b3a688
  have hBridge9 : q11EdgeS005G005082P07AtanSeries.hi = N3.frac (-3261264271766978811887463567551651153112857030384908198185380814071521703424052931842344589952728379471149177587374149394089407149329442698136991214547079841021) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_052c58772937e947
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (-3261264271796099885235708528023433222751798921702987553502261324876228094829280125076974963040579087543966001773247238351452808126115107684703227265755725380355 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2057115458899863845209221145704111556407841619847350243323515771701569182732146328271233250053120523448743644724087011831474245953746644393598094631835876518049692316450159649 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G005082P07AtanSeries.lo) = N3.frac (2057115458899863845209221145704111556407841619847350243323515771701569182732146328271233250053120523448743644724087011831474245953746644393598094631835876518049692316450159649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (-3261264271766978811887463567551651153112857030384908198185380814071521703424052931842344589952728379471149177587374149394089407149329442698136991214547079841021 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2057115458913749855097913010953697057392612316304737989567593861140816995879911447126916067334404947012886331562519387283112402580501174364064073273869497725974286919452066783 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G005082P07AtanSeries.hi) = N3.frac (2057115458913749855097913010953697057392612316304737989567593861140816995879911447126916067334404947012886331562519387283112402580501174364064073273869497725974286919452066783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G005082P07AtanShifted.lo = N3.frac (2057115458899863845209221145704111556407841619847350243323515771701569182732146328271233250053120523448743644724087011831474245953746644393598094631835876518049692316450159649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7368c726f58199e6
  have hBridge21 : q11EdgeS005G005082P07AtanShifted.hi = N3.frac (2057115458913749855097913010953697057392612316304737989567593861140816995879911447126916067334404947012886331562519387283112402580501174364064073273869497725974286919452066783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_384f6b567183bede
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (2057115458899863845209221145704111556407841619847350243323515771701569182732146328271233250053120523448743644724087011831474245953746644393598094631835876518049692316450159649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2057115458899863845209221145704111556407841619847350243323515771701569182732146328271233250053120523448743644724087011831474245953746644393598094631835876518049692316450159649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G005082P07AtanSeries.lo) = q11EdgeS005G005082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (2057115458913749855097913010953697057392612316304737989567593861140816995879911447126916067334404947012886331562519387283112402580501174364064073273869497725974286919452066783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2057115458913749855097913010953697057392612316304737989567593861140816995879911447126916067334404947012886331562519387283112402580501174364064073273869497725974286919452066783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G005082P07AtanSeries.hi) = q11EdgeS005G005082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G005082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_adb2c65e1a75b92c : q11EdgeS005G005082P07AtanPositive.lo = N3.frac (2057115458899863845209221145704111556407841619847350243323515771701569182732146328271233250053120523448743644724087011831474245953746644393598094631835876518049692316450159649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G005082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0900feebd095130a : q11EdgeS005G005082P07AtanPositive.hi = N3.frac (2057115458913749855097913010953697057392612316304737989567593861140816995879911447126916067334404947012886331562519387283112402580501174364064073273869497725974286919452066783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G005082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P07AtanPositive_exact : atanP q11EdgeS005G005082P07AtanMagnitude = q11EdgeS005G005082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G005082P07AtanMagnitude q11EdgeS005G005082P07AtanReduced q11EdgeS005G005082P07AtanShifted q11EdgeS005G005082P07AtanPositive
    q11EdgeS005G005082P07AtanReduced_exact q11EdgeS005G005082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G005082P07AtanMagnitude = N3.frac (7108697819719138747) (50622695058750000000) := by simp only [q11EdgeS005G005082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (50622695058750000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (7108697819719138747 : Int) * 1 ≤ (1 : Int) * 50622695058750000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G005082P07AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G005082P07AtanShifted.lo = N3.frac (2057115458899863845209221145704111556407841619847350243323515771701569182732146328271233250053120523448743644724087011831474245953746644393598094631835876518049692316450159649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7368c726f58199e6
  have hBridge10 : q11EdgeS005G005082P07AtanShifted.hi = N3.frac (2057115458913749855097913010953697057392612316304737989567593861140816995879911447126916067334404947012886331562519387283112402580501174364064073273869497725974286919452066783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_384f6b567183bede
  have hBridge11 : q11EdgeS005G005082P07AtanPositive.lo = N3.frac (2057115458899863845209221145704111556407841619847350243323515771701569182732146328271233250053120523448743644724087011831474245953746644393598094631835876518049692316450159649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_adb2c65e1a75b92c
  have hBridge12 : q11EdgeS005G005082P07AtanPositive.hi = N3.frac (2057115458913749855097913010953697057392612316304737989567593861140816995879911447126916067334404947012886331562519387283112402580501174364064073273869497725974286919452066783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0900feebd095130a
  have hInt13 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (2057115458899863845209221145704111556407841619847350243323515771701569182732146328271233250053120523448743644724087011831474245953746644393598094631835876518049692316450159649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2057115458899863845209221145704111556407841619847350243323515771701569182732146328271233250053120523448743644724087011831474245953746644393598094631835876518049692316450159649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G005082P07AtanShifted.lo = q11EdgeS005G005082P07AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (2057115458913749855097913010953697057392612316304737989567593861140816995879911447126916067334404947012886331562519387283112402580501174364064073273869497725974286919452066783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2057115458913749855097913010953697057392612316304737989567593861140816995879911447126916067334404947012886331562519387283112402580501174364064073273869497725974286919452066783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G005082P07AtanShifted.hi = q11EdgeS005G005082P07AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G005082P07AtanValue_exact : atanI q11EdgeS005G005082P07AtanArgument = q11EdgeS005G005082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G005082P07AtanArgument q11EdgeS005G005082P07AtanMagnitude q11EdgeS005G005082P07AtanPositive q11EdgeS005G005082P07AtanValue
    q11EdgeS005G005082P07AtanMagnitude_exact q11EdgeS005G005082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G005082P07AtanArgument = N3.frac (7108697819719138747) (50622695058750000000) := by simp only [q11EdgeS005G005082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (50622695058750000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 50622695058750000000 ≤ (7108697819719138747 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G005082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G005082P07AtanPositive.lo = N3.frac (2057115458899863845209221145704111556407841619847350243323515771701569182732146328271233250053120523448743644724087011831474245953746644393598094631835876518049692316450159649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_adb2c65e1a75b92c
  have hBridge10 : q11EdgeS005G005082P07AtanPositive.hi = N3.frac (2057115458913749855097913010953697057392612316304737989567593861140816995879911447126916067334404947012886331562519387283112402580501174364064073273869497725974286919452066783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0900feebd095130a
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (153396012785 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (2057115458899863845209221145704111556407841619847350243323515771701569182732146328271233250053120523448743644724087011831474245953746644393598094631835876518049692316450159649 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8126661778433267612062951286898196708772634327311438890105469094430368451107171833542378698785509453011040693544493246006682796199977841586721296294057523716075137647062810624 rfl
  have hInt13 : (2057115458899863845209221145704111556407841619847350243323515771701569182732146328271233250053120523448743644724087011831474245953746644393598094631835876518049692316450159649 : Int) * 1099511627776 < ((153396012785 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6618326214834903441411461702461723672387229769089546454122016873158666234797684698929311432096525822875128375108101093854336335910962911421997056232286668283924862352937189375 rfl
  have hBridge14 : (rdn q11EdgeS005G005082P07AtanPositive.lo) = N3.frac (153396012785) 1099511627776 := root129_rdn_cert (153396012785 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((153396012787 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (2057115458913749855097913010953697057392612316304737989567593861140816995879911447126916067334404947012886331562519387283112402580501174364064073273869497725974286919452066783 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8649503121194321894449940994591955775580367724532783865681461221988854014728240157969307980947851328775863873820951664580578183897862470509239813012679694327606546583789764607 rfl
  have hInt17 : (2057115458913749855097913010953697057392612316304737989567593861140816995879911447126916067334404947012886331562519387283112402580501174364064073273869497725974286919452066783 : Int) * 1099511627776 ≤ (153396012787 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6095484872073849159024471994767964605579496371868201478546024745600180671176616374502382149934183947110305194831642675280440948213078282499478539513664497672393453416210235392 rfl
  have hBridge18 : (rup q11EdgeS005G005082P07AtanPositive.hi) = N3.frac (153396012787) 1099511627776 := root129_rup_cert (153396012787 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G005082P07AtanValue.lo = N3.frac (153396012785) (1099511627776) := by simp only [q11EdgeS005G005082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G005082P07AtanValue.hi = N3.frac (153396012787) (1099511627776) := by simp only [q11EdgeS005G005082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (153396012785 : Int) * 1099511627776 = (153396012785 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G005082P07AtanPositive.lo) = q11EdgeS005G005082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (153396012787 : Int) * 1099511627776 = (153396012787 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G005082P07AtanPositive.hi) = q11EdgeS005G005082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G005082P07 : EV := ⟨⟨((23006503523 : Rat) / 1099511627776), ((23006503529 : Rat) / 1099511627776)⟩, ⟨((151314135323 : Rat) / 1099511627776), ((151314135337 : Rat) / 1099511627776)⟩, ⟨((153396012785 : Rat) / 1099511627776), ((153396012787 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G005082P07AtU_exact : edge q11EdgeS005G005082P07U q11EdgeS005G005082Y = q11EdgeS005G005082P07 := by
  refine q11Edge082_exact q11EdgeS005G005082P07U q11EdgeS005G005082Y q11EdgeS005G005082P07LogArgument q11EdgeS005G005082P07AtanArgument q11EdgeS005G005082P07LogValue q11EdgeS005G005082P07AtanValue q11EdgeS005G005082P07
    q11EdgeS005G005082P07LogArgument_exact q11EdgeS005G005082P07AtanArgument_exact q11EdgeS005G005082P07LogValue_exact q11EdgeS005G005082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G005082P07U = N3.frac (7108697819719138747) (44546974733595405625) := by simp only [q11EdgeS005G005082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G005082Y = N3.frac (80996312094000000) (71275159573752649) := by simp only [q11EdgeS005G005082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (44546974733595405625 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 44546974733595405625 ≤ (7108697819719138747 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G005082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (71275159573752649 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 71275159573752649 ≤ (80996312094000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G005082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G005082P07LogValue.lo = N3.frac (151314135323) (549755813888) := by simp only [q11EdgeS005G005082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G005082P07LogValue.hi = N3.frac (151314135337) (549755813888) := by simp only [q11EdgeS005G005082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (151314135323 : Int) * (1099511627776 : Int) = (151314135323 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P07LogValue.lo) = N3.frac (151314135323) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (151314135337 : Int) * (1099511627776 : Int) = (151314135337 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P07LogValue.hi) = N3.frac (151314135337) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G005082P07AtanValue.lo = N3.frac (153396012785) (1099511627776) := by simp only [q11EdgeS005G005082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G005082P07AtanValue.hi = N3.frac (153396012787) (1099511627776) := by simp only [q11EdgeS005G005082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((151314135323 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-948197492453 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P07LogValue.lo) - (1 : Rat)) = N3.frac (-948197492453) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (44546974733595405625 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (283120905790935424229703680000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (7108697819719138747 : Int) * (-948197492453 : Int) * (283120905790935424229703680000 : Int) = (-38962135533316737668428857667 : Int) * 44546974733595405625 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G005082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P07LogValue.lo) - (1 : Rat))) = N3.frac (-38962135533316737668428857667) (283120905790935424229703680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (71275159573752649 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (612248958772897854896734208 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (80996312094000000 : Int) * (153396012785 : Int) * (612248958772897854896734208 : Int) = (97066494730539641576484375 : Int) * 71275159573752649 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G005082Y * q11EdgeS005G005082P07AtanValue.lo) = N3.frac (97066494730539641576484375) (612248958772897854896734208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (283120905790935424229703680000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (612248958772897854896734208 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (48979916701831828391738736640000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-38962135533316737668428857667 : Int) * 612248958772897854896734208 + (97066494730539641576484375 : Int) * 283120905790935424229703680000) * (48979916701831828391738736640000 : Int) = (1024870131179375709480557623609 : Int) * 283120905790935424229703680000 * 612248958772897854896734208 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G005082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G005082Y * q11EdgeS005G005082P07AtanValue.lo)) = N3.frac (1024870131179375709480557623609) (48979916701831828391738736640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((151314135337 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-948197492439 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P07LogValue.hi) - (1 : Rat)) = N3.frac (-948197492439) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (44546974733595405625 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (48979916701831828391738736640000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (7108697819719138747 : Int) * (-948197492439 : Int) * (48979916701831828391738736640000 : Int) = (-6740449447164273847162124433933 : Int) * 44546974733595405625 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G005082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P07LogValue.hi) - (1 : Rat))) = N3.frac (-6740449447164273847162124433933) (48979916701831828391738736640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (71275159573752649 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (612248958772897854896734208 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (80996312094000000 : Int) * (153396012787 : Int) * (612248958772897854896734208 : Int) = (97066494731805208952953125 : Int) * 71275159573752649 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G005082Y * q11EdgeS005G005082P07AtanValue.hi) = N3.frac (97066494731805208952953125) (612248958772897854896734208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (48979916701831828391738736640000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (612248958772897854896734208 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (48979916701831828391738736640000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-6740449447164273847162124433933 : Int) * 612248958772897854896734208 + (97066494731805208952953125 : Int) * 48979916701831828391738736640000) * (48979916701831828391738736640000 : Int) = (1024870131380142869074125566067 : Int) * 48979916701831828391738736640000 * 612248958772897854896734208 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G005082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G005082Y * q11EdgeS005G005082P07AtanValue.hi)) = N3.frac (1024870131380142869074125566067) (48979916701831828391738736640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (48979916701831828391738736640000 : Nat) := by decide +kernel
  have hInt79 : (23006503523 : Int) * 48979916701831828391738736640000 ≤ (1024870131179375709480557623609 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (1024870131179375709480557623609 : Int) * 1099511627776 < ((23006503523 : Int)+1) * 48979916701831828391738736640000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G005082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G005082Y * q11EdgeS005G005082P07AtanValue.lo))) = N3.frac (23006503523) 1099511627776 := root129_rdn_cert (23006503523 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (48979916701831828391738736640000 : Nat) := by decide +kernel
  have hInt83 : ((23006503529 : Int)-1) * 48979916701831828391738736640000 < (1024870131380142869074125566067 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (1024870131380142869074125566067 : Int) * 1099511627776 ≤ (23006503529 : Int) * 48979916701831828391738736640000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G005082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G005082Y * q11EdgeS005G005082P07AtanValue.hi))) = N3.frac (23006503529) 1099511627776 := root129_rup_cert (23006503529 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G005082P07.g.lo = N3.frac (23006503523) (1099511627776) := by simp only [q11EdgeS005G005082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (23006503523 : Int) * 1099511627776 = (23006503523 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G005082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G005082Y * q11EdgeS005G005082P07AtanValue.lo))) = q11EdgeS005G005082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G005082P07.g.hi = N3.frac (23006503529) (1099511627776) := by simp only [q11EdgeS005G005082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (23006503529 : Int) * 1099511627776 = (23006503529 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G005082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G005082Y * q11EdgeS005G005082P07AtanValue.hi))) = q11EdgeS005G005082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G005082P07.l.lo = N3.frac (151314135323) (1099511627776) := by simp only [q11EdgeS005G005082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (151314135323 : Int) * 1099511627776 = (151314135323 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P07LogValue.lo) = q11EdgeS005G005082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G005082P07.l.hi = N3.frac (151314135337) (1099511627776) := by simp only [q11EdgeS005G005082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (151314135337 : Int) * 1099511627776 = (151314135337 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P07LogValue.hi) = q11EdgeS005G005082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G005082P07.a.lo = N3.frac (153396012785) (1099511627776) := by simp only [q11EdgeS005G005082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (153396012785 : Int) * 1099511627776 = (153396012785 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G005082P07AtanValue.lo = q11EdgeS005G005082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G005082P07.a.hi = N3.frac (153396012787) (1099511627776) := by simp only [q11EdgeS005G005082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (153396012787 : Int) * 1099511627776 = (153396012787 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G005082P07AtanValue.hi = q11EdgeS005G005082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G005082P07_exact : edge (q11EdgeS005G005082X - pinnedEdge 7) q11EdgeS005G005082Y = q11EdgeS005G005082P07 := by
  rw [q11EdgeS005G005082P07U_exact]
  exact q11EdgeS005G005082P07AtU_exact

end Li2Lean.P0.Q11Data
end
