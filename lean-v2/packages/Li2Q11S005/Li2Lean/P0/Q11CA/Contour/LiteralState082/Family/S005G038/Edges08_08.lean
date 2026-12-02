/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G038.Coordinates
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

def q11EdgeS005G038082P08U : Rat := ((-1288719375529420277943889 : Rat) / 922664708991158604445000)
def q11EdgeS005G038082P08LogArgument : Rat := ((1666837617459214633235598195621934681565432444321 : Rat) / 851310165217739393686262233285359973758025000000)
def q11EdgeS005G038082P08AtanArgument : Rat := ((-1288719375529420277943889 : Rat) / 77717363531425000000000)
theorem q11EdgeS005G038082P08U_exact : q11EdgeS005G038082X - pinnedEdge 8 = q11EdgeS005G038082P08U := by
  have hBridge1 : q11EdgeS005G038082X = N3.frac (-135388489290472022387639) (922664708991158604445000) := by simp only [q11EdgeS005G038082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-135388489290472022387639 : Int) * 32 - (40 : Int) * 922664708991158604445000) * (922664708991158604445000 : Int) = (-1288719375529420277943889 : Int) * 922664708991158604445000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G038082X - pinnedEdge 8) = N3.frac (-1288719375529420277943889) (922664708991158604445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G038082P08U = N3.frac (-1288719375529420277943889) (922664708991158604445000) := by simp only [q11EdgeS005G038082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-1288719375529420277943889 : Int) * 922664708991158604445000 = (-1288719375529420277943889 : Int) * 922664708991158604445000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G038082X - pinnedEdge 8) = q11EdgeS005G038082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G038082P08LogArgument_exact : q11EdgeS005G038082P08U ^ 2 + q11EdgeS005G038082Y ^ 2 = q11EdgeS005G038082P08LogArgument := by
  have hBridge1 : q11EdgeS005G038082P08U = N3.frac (-1288719375529420277943889) (922664708991158604445000) := by simp only [q11EdgeS005G038082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (851310165217739393686262233285359973758025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-1288719375529420277943889 : Int) * (-1288719375529420277943889 : Int) * (851310165217739393686262233285359973758025000000 : Int) = (1660797628864938964688635664996934681565432444321 : Int) * 922664708991158604445000 * 922664708991158604445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082P08U * q11EdgeS005G038082P08U) = N3.frac (1660797628864938964688635664996934681565432444321) (851310165217739393686262233285359973758025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P08U ^ 2) = (q11EdgeS005G038082P08U * q11EdgeS005G038082P08U) := pow_two q11EdgeS005G038082P08U
  have hBridge8 : (q11EdgeS005G038082P08U ^ 2) = N3.frac (1660797628864938964688635664996934681565432444321) (851310165217739393686262233285359973758025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082Y = N3.frac (15543472706285000000) (184532941798231720889) := by simp only [q11EdgeS005G038082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (34052406608709575747450489331414398950321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (15543472706285000000 : Int) * (15543472706285000000 : Int) * (34052406608709575747450489331414398950321 : Int) = (241599543771026741878501225000000000000 : Int) * 184532941798231720889 * 184532941798231720889 := by decide +kernel
  have hBridge14 : (q11EdgeS005G038082Y * q11EdgeS005G038082Y) = N3.frac (241599543771026741878501225000000000000) (34052406608709575747450489331414398950321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G038082Y ^ 2) = (q11EdgeS005G038082Y * q11EdgeS005G038082Y) := pow_two q11EdgeS005G038082Y
  have hBridge16 : (q11EdgeS005G038082Y ^ 2) = N3.frac (241599543771026741878501225000000000000) (34052406608709575747450489331414398950321) := hBridge15.trans hBridge14
  have hInt17 : (851310165217739393686262233285359973758025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (34052406608709575747450489331414398950321 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (851310165217739393686262233285359973758025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((1660797628864938964688635664996934681565432444321 : Int) * 34052406608709575747450489331414398950321 + (241599543771026741878501225000000000000 : Int) * 851310165217739393686262233285359973758025000000) * (851310165217739393686262233285359973758025000000 : Int) = (1666837617459214633235598195621934681565432444321 : Int) * 851310165217739393686262233285359973758025000000 * 34052406608709575747450489331414398950321 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G038082P08U ^ 2) + (q11EdgeS005G038082Y ^ 2)) = N3.frac (1666837617459214633235598195621934681565432444321) (851310165217739393686262233285359973758025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G038082P08LogArgument = N3.frac (1666837617459214633235598195621934681565432444321) (851310165217739393686262233285359973758025000000) := by simp only [q11EdgeS005G038082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (851310165217739393686262233285359973758025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (851310165217739393686262233285359973758025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1666837617459214633235598195621934681565432444321 : Int) * 851310165217739393686262233285359973758025000000 = (1666837617459214633235598195621934681565432444321 : Int) * 851310165217739393686262233285359973758025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G038082P08U ^ 2) + (q11EdgeS005G038082Y ^ 2)) = q11EdgeS005G038082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G038082P08AtanArgument_exact : q11EdgeS005G038082P08U / q11EdgeS005G038082Y = q11EdgeS005G038082P08AtanArgument := by
  have hBridge1 : q11EdgeS005G038082P08U = N3.frac (-1288719375529420277943889) (922664708991158604445000) := by simp only [q11EdgeS005G038082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082Y = N3.frac (15543472706285000000) (184532941798231720889) := by simp only [q11EdgeS005G038082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (77717363531425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (15543472706285000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-1288719375529420277943889 : Int) * 184532941798231720889 * (77717363531425000000000 : Int) = (-1288719375529420277943889 : Int) * 922664708991158604445000 * (15543472706285000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082P08U / q11EdgeS005G038082Y) = N3.frac (-1288719375529420277943889) (77717363531425000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G038082P08AtanArgument = N3.frac (-1288719375529420277943889) (77717363531425000000000) := by simp only [q11EdgeS005G038082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (77717363531425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (77717363531425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-1288719375529420277943889 : Int) * 77717363531425000000000 = (-1288719375529420277943889 : Int) * 77717363531425000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G038082P08U / q11EdgeS005G038082Y) = q11EdgeS005G038082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G038082P08LogK : Int := 1
def q11EdgeS005G038082P08LogDown : Rat := ((1076404004609 : Rat) / 1099511627776)
def q11EdgeS005G038082P08LogUp : Rat := ((538202002305 : Rat) / 549755813888)
def q11EdgeS005G038082P08LogY : Rat := ((-23107623167 : Rat) / 2175915632385)
theorem q11EdgeS005G038082P08LogK_exact : logRed q11EdgeS005G038082P08LogArgument = q11EdgeS005G038082P08LogK := by
  have hBridge1 : q11EdgeS005G038082P08LogArgument = N3.frac (1666837617459214633235598195621934681565432444321) (851310165217739393686262233285359973758025000000) := by simp only [q11EdgeS005G038082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (851310165217739393686262233285359973758025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (192860721079394047325857432122576990452482810081 : Int) * 1666837617459214633235598195621934681565432444321 + (-377615019718719841086667099939048558482957788266 : Int) * 851310165217739393686262233285359973758025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G038082P08LogArgument.num = (1666837617459214633235598195621934681565432444321 : Int) ∧ q11EdgeS005G038082P08LogArgument.den = (851310165217739393686262233285359973758025000000 : Nat) := N3.canonical hInt2 (192860721079394047325857432122576990452482810081) (-377615019718719841086667099939048558482957788266) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 160 ≤ 1666837617459214633235598195621934681565432444321 := by decide +kernel
  have hInt6 : (1666837617459214633235598195621934681565432444321 : Nat) < 2 ^ (160 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 1666837617459214633235598195621934681565432444321 = 160 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 159 ≤ 851310165217739393686262233285359973758025000000 := by decide +kernel
  have hInt9 : (851310165217739393686262233285359973758025000000 : Nat) < 2 ^ (159 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 851310165217739393686262233285359973758025000000 = 159 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (851310165217739393686262233285359973758025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1702620330435478787372524466570719947516050000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1666837617459214633235598195621934681565432444321 : Int) * 1 * (1702620330435478787372524466570719947516050000000 : Int) = (1666837617459214633235598195621934681565432444321 : Int) * 851310165217739393686262233285359973758025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G038082P08LogArgument / pow2z (1 : Int)) = N3.frac (1666837617459214633235598195621934681565432444321) (1702620330435478787372524466570719947516050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1702620330435478787372524466570719947516050000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (1666837617459214633235598195621934681565432444321 : Int) * 3 ≤ (4 : Int) * 1702620330435478787372524466570719947516050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G038082P08LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (1702620330435478787372524466570719947516050000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 1702620330435478787372524466570719947516050000000 ≤ (1666837617459214633235598195621934681565432444321 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G038082P08LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (160 : Int) - 159 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G038082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G038082P08LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1666837617459214633235598195621934681565432444321 : Int) - (Nat.log2 851310165217739393686262233285359973758025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G038082P08LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G038082P08LogDown_exact : rdn (q11EdgeS005G038082P08LogArgument / pow2z q11EdgeS005G038082P08LogK) = q11EdgeS005G038082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G038082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G038082P08LogK]
  have hBridge8 : pow2z q11EdgeS005G038082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082P08LogArgument = N3.frac (1666837617459214633235598195621934681565432444321) (851310165217739393686262233285359973758025000000) := by simp only [q11EdgeS005G038082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (851310165217739393686262233285359973758025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1702620330435478787372524466570719947516050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1666837617459214633235598195621934681565432444321 : Int) * 1 * (1702620330435478787372524466570719947516050000000 : Int) = (1666837617459214633235598195621934681565432444321 : Int) * 851310165217739393686262233285359973758025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082P08LogArgument / pow2z q11EdgeS005G038082P08LogK) = N3.frac (1666837617459214633235598195621934681565432444321) (1702620330435478787372524466570719947516050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1702620330435478787372524466570719947516050000000 : Nat) := by decide +kernel
  have hInt17 : (1076404004609 : Int) * 1702620330435478787372524466570719947516050000000 ≤ (1666837617459214633235598195621934681565432444321 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1666837617459214633235598195621934681565432444321 : Int) * 1099511627776 < ((1076404004609 : Int)+1) * 1702620330435478787372524466570719947516050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G038082P08LogArgument / pow2z q11EdgeS005G038082P08LogK)) = N3.frac (1076404004609) 1099511627776 := root129_rdn_cert (1076404004609 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G038082P08LogDown = N3.frac (1076404004609) (1099511627776) := by simp only [q11EdgeS005G038082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1076404004609 : Int) * 1099511627776 = (1076404004609 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G038082P08LogArgument / pow2z q11EdgeS005G038082P08LogK)) = q11EdgeS005G038082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G038082P08LogUp_exact : rup (q11EdgeS005G038082P08LogArgument / pow2z q11EdgeS005G038082P08LogK) = q11EdgeS005G038082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G038082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G038082P08LogK]
  have hBridge8 : pow2z q11EdgeS005G038082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082P08LogArgument = N3.frac (1666837617459214633235598195621934681565432444321) (851310165217739393686262233285359973758025000000) := by simp only [q11EdgeS005G038082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (851310165217739393686262233285359973758025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1702620330435478787372524466570719947516050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1666837617459214633235598195621934681565432444321 : Int) * 1 * (1702620330435478787372524466570719947516050000000 : Int) = (1666837617459214633235598195621934681565432444321 : Int) * 851310165217739393686262233285359973758025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082P08LogArgument / pow2z q11EdgeS005G038082P08LogK) = N3.frac (1666837617459214633235598195621934681565432444321) (1702620330435478787372524466570719947516050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1702620330435478787372524466570719947516050000000 : Nat) := by decide +kernel
  have hInt17 : ((1076404004610 : Int)-1) * 1702620330435478787372524466570719947516050000000 < (1666837617459214633235598195621934681565432444321 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1666837617459214633235598195621934681565432444321 : Int) * 1099511627776 ≤ (1076404004610 : Int) * 1702620330435478787372524466570719947516050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G038082P08LogArgument / pow2z q11EdgeS005G038082P08LogK)) = N3.frac (1076404004610) 1099511627776 := root129_rup_cert (1076404004610 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G038082P08LogUp = N3.frac (538202002305) (549755813888) := by simp only [q11EdgeS005G038082P08LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1076404004610 : Int) * 549755813888 = (538202002305 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G038082P08LogArgument / pow2z q11EdgeS005G038082P08LogK)) = q11EdgeS005G038082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G038082P08LogY_exact : logCoordinate q11EdgeS005G038082P08LogDown = q11EdgeS005G038082P08LogY := by
  have hBridge1 : q11EdgeS005G038082P08LogDown = N3.frac (1076404004609) (1099511627776) := by simp only [q11EdgeS005G038082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1076404004609 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-23107623167 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G038082P08LogDown - (1 : Rat)) = N3.frac (-23107623167) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1076404004609 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2175915632385 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G038082P08LogDown + (1 : Rat)) = N3.frac (2175915632385) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2175915632385 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2175915632385 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-23107623167 : Int) * 1099511627776 * (2175915632385 : Int) = (-23107623167 : Int) * 1099511627776 * (2175915632385 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G038082P08LogDown - (1 : Rat)) / (q11EdgeS005G038082P08LogDown + (1 : Rat))) = N3.frac (-23107623167) (2175915632385) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G038082P08LogDown = ((q11EdgeS005G038082P08LogDown - (1 : Rat)) / (q11EdgeS005G038082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G038082P08LogDown = N3.frac (-23107623167) (2175915632385) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G038082P08LogY = N3.frac (-23107623167) (2175915632385) := by simp only [q11EdgeS005G038082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2175915632385 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2175915632385 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-23107623167 : Int) * 2175915632385 = (-23107623167 : Int) * 2175915632385 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G038082P08LogDown = q11EdgeS005G038082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G038082P08LogH0 : Rat := ((61066962774482172565982668312687338756943006719158971447075013739043603784795122619810570717722488478038189405798902469282356 : Rat) / 61064667024572075881561121553837440373165623934154171912787339259048471518120965665105712543843272546277195319746699130859375)
def q11EdgeS005G038082P08LogH1 : Rat := ((4299461088972327765429308095264642940152457552874455218628751352467814202202620453636737746825925829 : Rat) / 12897510459206083145065090233661791552025903124397220453867508703011402619810018066511189692530859375)
def q11EdgeS005G038082P08LogH2 : Rat := ((544862309067478770739329099808088308236905961977679708040889376187658450336 : Rat) / 2724092083862402988717137730840184589642820496171191244801682180862314859375)
def q11EdgeS005G038082P08LogH3 : Rat := ((82201120261567147931747374726677740397019431945149 : Rat) / 575357368759877331415863978180854027402932998699375)
def q11EdgeS005G038082P08LogH4 : Rat := ((1929092699706200434987388 : Rat) / 17360232410610519689556825)
def q11EdgeS005G038082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G038082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G038082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G038082P08LogP1 : Rat := ((533962248428075109889 : Rat) / 4734608839257414460788225)
def q11EdgeS005G038082P08LogP2 : Rat := ((285115682746365400161603240650479425592321 : Rat) / 22416520860774441483734960188864442626088298650625)
def q11EdgeS005G038082P08LogP3 : Rat := ((152241011021355010122436859651340741966896944648574410989562369 : Rat) / 106133457812820895664304067435331867128941058292384074472792812241388890625)
def q11EdgeS005G038082P08LogP4 : Rat := ((81290952547926084733618146901333264834343992492546566068039468558995872341694167041 : Rat) / 502500407501535706950587931181628242286723498353138459241591248169275426745844859734202195812890625)
def q11EdgeS005G038082P08LogP5 : Rat := ((43406299799350573387136170154423257815478448021188231629844737867512350772473360093868014480506396968449 : Rat) / 2379142871087223735645238502097562611941517815616396308290415815287602786420297363575547241967919709595215402068053212890625)
def q11EdgeS005G038082P08LogP6 : Rat := ((23177325436804337662366079051299824864497779489723134513997926978006992720878160955826503685815365557458432243988262140892161 : Rat) / 11264310867305832818055612780667268732471858266278328844443648801104880370076500088559129501293746463391817068909316325677021326576971517168212890625)
theorem q11EdgeS005G038082P08LogH6_exact : hsum (q11EdgeS005G038082P08LogY ^ 2) 6 0 = q11EdgeS005G038082P08LogH6 := by
  have hBridge1 : q11EdgeS005G038082P08LogY = N3.frac (-23107623167) (2175915632385) := by simp only [q11EdgeS005G038082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2175915632385 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2175915632385 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4734608839257414460788225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-23107623167 : Int) * (-23107623167 : Int) * (4734608839257414460788225 : Int) = (533962248428075109889 : Int) * 2175915632385 * 2175915632385 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082P08LogY * q11EdgeS005G038082P08LogY) = N3.frac (533962248428075109889) (4734608839257414460788225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P08LogY ^ 2) = (q11EdgeS005G038082P08LogY * q11EdgeS005G038082P08LogY) := pow_two q11EdgeS005G038082P08LogY
  have hBridge8 : (q11EdgeS005G038082P08LogY ^ 2) = N3.frac (533962248428075109889) (4734608839257414460788225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082P08LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G038082P08LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G038082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G038082P08LogH5_exact : hsum (q11EdgeS005G038082P08LogY ^ 2) 5 1 = q11EdgeS005G038082P08LogH5 := by
  have hBridge1 : q11EdgeS005G038082P08LogY = N3.frac (-23107623167) (2175915632385) := by simp only [q11EdgeS005G038082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2175915632385 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2175915632385 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4734608839257414460788225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-23107623167 : Int) * (-23107623167 : Int) * (4734608839257414460788225 : Int) = (533962248428075109889 : Int) * 2175915632385 * 2175915632385 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082P08LogY * q11EdgeS005G038082P08LogY) = N3.frac (533962248428075109889) (4734608839257414460788225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P08LogY ^ 2) = (q11EdgeS005G038082P08LogY * q11EdgeS005G038082P08LogY) := pow_two q11EdgeS005G038082P08LogY
  have hBridge8 : (q11EdgeS005G038082P08LogY ^ 2) = N3.frac (533962248428075109889) (4734608839257414460788225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082P08LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G038082P08LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G038082P08LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G038082P08LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4734608839257414460788225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (533962248428075109889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4734608839257414460788225 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G038082P08LogY ^ 2) * q11EdgeS005G038082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G038082P08LogY ^ 2) * q11EdgeS005G038082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G038082P08LogY ^ 2) * q11EdgeS005G038082P08LogH6)) = q11EdgeS005G038082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G038082P08LogY ^ 2) 5 0 q11EdgeS005G038082P08LogH6 q11EdgeS005G038082P08LogH5 q11EdgeS005G038082P08LogH6_exact hBridge32
theorem q11EdgeS005G038082P08LogH4_exact : hsum (q11EdgeS005G038082P08LogY ^ 2) 4 2 = q11EdgeS005G038082P08LogH4 := by
  have hBridge1 : q11EdgeS005G038082P08LogY = N3.frac (-23107623167) (2175915632385) := by simp only [q11EdgeS005G038082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2175915632385 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2175915632385 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4734608839257414460788225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-23107623167 : Int) * (-23107623167 : Int) * (4734608839257414460788225 : Int) = (533962248428075109889 : Int) * 2175915632385 * 2175915632385 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082P08LogY * q11EdgeS005G038082P08LogY) = N3.frac (533962248428075109889) (4734608839257414460788225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P08LogY ^ 2) = (q11EdgeS005G038082P08LogY * q11EdgeS005G038082P08LogY) := pow_two q11EdgeS005G038082P08LogY
  have hBridge8 : (q11EdgeS005G038082P08LogY ^ 2) = N3.frac (533962248428075109889) (4734608839257414460788225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082P08LogH4 = N3.frac (1929092699706200434987388) (17360232410610519689556825) := by simp only [q11EdgeS005G038082P08LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G038082P08LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G038082P08LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4734608839257414460788225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (52080697231831559068670475 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (533962248428075109889 : Int) * (1 : Int) * (52080697231831559068670475 : Int) = (533962248428075109889 : Int) * 4734608839257414460788225 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G038082P08LogY ^ 2) * q11EdgeS005G038082P08LogH5) = N3.frac (533962248428075109889) (52080697231831559068670475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (52080697231831559068670475 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (17360232410610519689556825 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 52080697231831559068670475 + (533962248428075109889 : Int) * 9) * (17360232410610519689556825 : Int) = (1929092699706200434987388 : Int) * 9 * 52080697231831559068670475 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G038082P08LogY ^ 2) * q11EdgeS005G038082P08LogH5)) = N3.frac (1929092699706200434987388) (17360232410610519689556825) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17360232410610519689556825 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (17360232410610519689556825 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1929092699706200434987388 : Int) * 17360232410610519689556825 = (1929092699706200434987388 : Int) * 17360232410610519689556825 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G038082P08LogY ^ 2) * q11EdgeS005G038082P08LogH5)) = q11EdgeS005G038082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G038082P08LogY ^ 2) 4 1 q11EdgeS005G038082P08LogH5 q11EdgeS005G038082P08LogH4 q11EdgeS005G038082P08LogH5_exact hBridge32
theorem q11EdgeS005G038082P08LogH3_exact : hsum (q11EdgeS005G038082P08LogY ^ 2) 3 3 = q11EdgeS005G038082P08LogH3 := by
  have hBridge1 : q11EdgeS005G038082P08LogY = N3.frac (-23107623167) (2175915632385) := by simp only [q11EdgeS005G038082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2175915632385 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2175915632385 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4734608839257414460788225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-23107623167 : Int) * (-23107623167 : Int) * (4734608839257414460788225 : Int) = (533962248428075109889 : Int) * 2175915632385 * 2175915632385 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082P08LogY * q11EdgeS005G038082P08LogY) = N3.frac (533962248428075109889) (4734608839257414460788225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P08LogY ^ 2) = (q11EdgeS005G038082P08LogY * q11EdgeS005G038082P08LogY) := pow_two q11EdgeS005G038082P08LogY
  have hBridge8 : (q11EdgeS005G038082P08LogY ^ 2) = N3.frac (533962248428075109889) (4734608839257414460788225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082P08LogH3 = N3.frac (82201120261567147931747374726677740397019431945149) (575357368759877331415863978180854027402932998699375) := by simp only [q11EdgeS005G038082P08LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G038082P08LogH4 = N3.frac (1929092699706200434987388) (17360232410610519689556825) := by simp only [q11EdgeS005G038082P08LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4734608839257414460788225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (17360232410610519689556825 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (82193909822839618773694854025836289628990428385625 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (533962248428075109889 : Int) * (1929092699706200434987388 : Int) * (82193909822839618773694854025836289628990428385625 : Int) = (1030062675361308293217242977350109718429079932 : Int) * 4734608839257414460788225 * 17360232410610519689556825 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G038082P08LogY ^ 2) * q11EdgeS005G038082P08LogH4) = N3.frac (1030062675361308293217242977350109718429079932) (82193909822839618773694854025836289628990428385625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (82193909822839618773694854025836289628990428385625 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (575357368759877331415863978180854027402932998699375 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 82193909822839618773694854025836289628990428385625 + (1030062675361308293217242977350109718429079932 : Int) * 7) * (575357368759877331415863978180854027402932998699375 : Int) = (82201120261567147931747374726677740397019431945149 : Int) * 7 * 82193909822839618773694854025836289628990428385625 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G038082P08LogY ^ 2) * q11EdgeS005G038082P08LogH4)) = N3.frac (82201120261567147931747374726677740397019431945149) (575357368759877331415863978180854027402932998699375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (575357368759877331415863978180854027402932998699375 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (575357368759877331415863978180854027402932998699375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (82201120261567147931747374726677740397019431945149 : Int) * 575357368759877331415863978180854027402932998699375 = (82201120261567147931747374726677740397019431945149 : Int) * 575357368759877331415863978180854027402932998699375 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G038082P08LogY ^ 2) * q11EdgeS005G038082P08LogH4)) = q11EdgeS005G038082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G038082P08LogY ^ 2) 3 2 q11EdgeS005G038082P08LogH4 q11EdgeS005G038082P08LogH3 q11EdgeS005G038082P08LogH4_exact hBridge32
theorem q11EdgeS005G038082P08LogH2_exact : hsum (q11EdgeS005G038082P08LogY ^ 2) 2 4 = q11EdgeS005G038082P08LogH2 := by
  have hBridge1 : q11EdgeS005G038082P08LogY = N3.frac (-23107623167) (2175915632385) := by simp only [q11EdgeS005G038082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2175915632385 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2175915632385 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4734608839257414460788225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-23107623167 : Int) * (-23107623167 : Int) * (4734608839257414460788225 : Int) = (533962248428075109889 : Int) * 2175915632385 * 2175915632385 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082P08LogY * q11EdgeS005G038082P08LogY) = N3.frac (533962248428075109889) (4734608839257414460788225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P08LogY ^ 2) = (q11EdgeS005G038082P08LogY * q11EdgeS005G038082P08LogY) := pow_two q11EdgeS005G038082P08LogY
  have hBridge8 : (q11EdgeS005G038082P08LogY ^ 2) = N3.frac (533962248428075109889) (4734608839257414460788225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082P08LogH2 = N3.frac (544862309067478770739329099808088308236905961977679708040889376187658450336) (2724092083862402988717137730840184589642820496171191244801682180862314859375) := by simp only [q11EdgeS005G038082P08LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G038082P08LogH3 = N3.frac (82201120261567147931747374726677740397019431945149) (575357368759877331415863978180854027402932998699375) := by simp only [q11EdgeS005G038082P08LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4734608839257414460788225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (575357368759877331415863978180854027402932998699375 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2724092083862402988717137730840184589642820496171191244801682180862314859375 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (533962248428075109889 : Int) * (82201120261567147931747374726677740397019431945149 : Int) * (2724092083862402988717137730840184589642820496171191244801682180862314859375 : Int) = (43892294998172995901553640051390308341862743441459080552940015195478461 : Int) * 4734608839257414460788225 * 575357368759877331415863978180854027402932998699375 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G038082P08LogY ^ 2) * q11EdgeS005G038082P08LogH3) = N3.frac (43892294998172995901553640051390308341862743441459080552940015195478461) (2724092083862402988717137730840184589642820496171191244801682180862314859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2724092083862402988717137730840184589642820496171191244801682180862314859375 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2724092083862402988717137730840184589642820496171191244801682180862314859375 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2724092083862402988717137730840184589642820496171191244801682180862314859375 + (43892294998172995901553640051390308341862743441459080552940015195478461 : Int) * 5) * (2724092083862402988717137730840184589642820496171191244801682180862314859375 : Int) = (544862309067478770739329099808088308236905961977679708040889376187658450336 : Int) * 5 * 2724092083862402988717137730840184589642820496171191244801682180862314859375 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G038082P08LogY ^ 2) * q11EdgeS005G038082P08LogH3)) = N3.frac (544862309067478770739329099808088308236905961977679708040889376187658450336) (2724092083862402988717137730840184589642820496171191244801682180862314859375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2724092083862402988717137730840184589642820496171191244801682180862314859375 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2724092083862402988717137730840184589642820496171191244801682180862314859375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (544862309067478770739329099808088308236905961977679708040889376187658450336 : Int) * 2724092083862402988717137730840184589642820496171191244801682180862314859375 = (544862309067478770739329099808088308236905961977679708040889376187658450336 : Int) * 2724092083862402988717137730840184589642820496171191244801682180862314859375 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G038082P08LogY ^ 2) * q11EdgeS005G038082P08LogH3)) = q11EdgeS005G038082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G038082P08LogY ^ 2) 2 3 q11EdgeS005G038082P08LogH3 q11EdgeS005G038082P08LogH2 q11EdgeS005G038082P08LogH3_exact hBridge32
theorem q11EdgeS005G038082P08LogH1_exact : hsum (q11EdgeS005G038082P08LogY ^ 2) 1 5 = q11EdgeS005G038082P08LogH1 := by
  have hBridge1 : q11EdgeS005G038082P08LogY = N3.frac (-23107623167) (2175915632385) := by simp only [q11EdgeS005G038082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2175915632385 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2175915632385 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4734608839257414460788225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-23107623167 : Int) * (-23107623167 : Int) * (4734608839257414460788225 : Int) = (533962248428075109889 : Int) * 2175915632385 * 2175915632385 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082P08LogY * q11EdgeS005G038082P08LogY) = N3.frac (533962248428075109889) (4734608839257414460788225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P08LogY ^ 2) = (q11EdgeS005G038082P08LogY * q11EdgeS005G038082P08LogY) := pow_two q11EdgeS005G038082P08LogY
  have hBridge8 : (q11EdgeS005G038082P08LogY ^ 2) = N3.frac (533962248428075109889) (4734608839257414460788225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082P08LogH1 = N3.frac (4299461088972327765429308095264642940152457552874455218628751352467814202202620453636737746825925829) (12897510459206083145065090233661791552025903124397220453867508703011402619810018066511189692530859375) := by simp only [q11EdgeS005G038082P08LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G038082P08LogH2 = N3.frac (544862309067478770739329099808088308236905961977679708040889376187658450336) (2724092083862402988717137730840184589642820496171191244801682180862314859375) := by simp only [q11EdgeS005G038082P08LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4734608839257414460788225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2724092083862402988717137730840184589642820496171191244801682180862314859375 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (12897510459206083145065090233661791552025903124397220453867508703011402619810018066511189692530859375 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (533962248428075109889 : Int) * (544862309067478770739329099808088308236905961977679708040889376187658450336 : Int) * (12897510459206083145065090233661791552025903124397220453867508703011402619810018066511189692530859375 : Int) = (290935903633383740944684044045756143823178075381734006248451464013328932614431466341182648972704 : Int) * 4734608839257414460788225 * 2724092083862402988717137730840184589642820496171191244801682180862314859375 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G038082P08LogY ^ 2) * q11EdgeS005G038082P08LogH2) = N3.frac (290935903633383740944684044045756143823178075381734006248451464013328932614431466341182648972704) (12897510459206083145065090233661791552025903124397220453867508703011402619810018066511189692530859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (12897510459206083145065090233661791552025903124397220453867508703011402619810018066511189692530859375 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (12897510459206083145065090233661791552025903124397220453867508703011402619810018066511189692530859375 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 12897510459206083145065090233661791552025903124397220453867508703011402619810018066511189692530859375 + (290935903633383740944684044045756143823178075381734006248451464013328932614431466341182648972704 : Int) * 3) * (12897510459206083145065090233661791552025903124397220453867508703011402619810018066511189692530859375 : Int) = (4299461088972327765429308095264642940152457552874455218628751352467814202202620453636737746825925829 : Int) * 3 * 12897510459206083145065090233661791552025903124397220453867508703011402619810018066511189692530859375 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G038082P08LogY ^ 2) * q11EdgeS005G038082P08LogH2)) = N3.frac (4299461088972327765429308095264642940152457552874455218628751352467814202202620453636737746825925829) (12897510459206083145065090233661791552025903124397220453867508703011402619810018066511189692530859375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12897510459206083145065090233661791552025903124397220453867508703011402619810018066511189692530859375 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (12897510459206083145065090233661791552025903124397220453867508703011402619810018066511189692530859375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4299461088972327765429308095264642940152457552874455218628751352467814202202620453636737746825925829 : Int) * 12897510459206083145065090233661791552025903124397220453867508703011402619810018066511189692530859375 = (4299461088972327765429308095264642940152457552874455218628751352467814202202620453636737746825925829 : Int) * 12897510459206083145065090233661791552025903124397220453867508703011402619810018066511189692530859375 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G038082P08LogY ^ 2) * q11EdgeS005G038082P08LogH2)) = q11EdgeS005G038082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G038082P08LogY ^ 2) 1 4 q11EdgeS005G038082P08LogH2 q11EdgeS005G038082P08LogH1 q11EdgeS005G038082P08LogH2_exact hBridge32
theorem q11EdgeS005G038082P08LogH0_exact : hsum (q11EdgeS005G038082P08LogY ^ 2) 0 6 = q11EdgeS005G038082P08LogH0 := by
  have hBridge1 : q11EdgeS005G038082P08LogY = N3.frac (-23107623167) (2175915632385) := by simp only [q11EdgeS005G038082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2175915632385 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2175915632385 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4734608839257414460788225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-23107623167 : Int) * (-23107623167 : Int) * (4734608839257414460788225 : Int) = (533962248428075109889 : Int) * 2175915632385 * 2175915632385 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082P08LogY * q11EdgeS005G038082P08LogY) = N3.frac (533962248428075109889) (4734608839257414460788225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P08LogY ^ 2) = (q11EdgeS005G038082P08LogY * q11EdgeS005G038082P08LogY) := pow_two q11EdgeS005G038082P08LogY
  have hBridge8 : (q11EdgeS005G038082P08LogY ^ 2) = N3.frac (533962248428075109889) (4734608839257414460788225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082P08LogH0 = N3.frac (61066962774482172565982668312687338756943006719158971447075013739043603784795122619810570717722488478038189405798902469282356) (61064667024572075881561121553837440373165623934154171912787339259048471518120965665105712543843272546277195319746699130859375) := by simp only [q11EdgeS005G038082P08LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G038082P08LogH1 = N3.frac (4299461088972327765429308095264642940152457552874455218628751352467814202202620453636737746825925829) (12897510459206083145065090233661791552025903124397220453867508703011402619810018066511189692530859375) := by simp only [q11EdgeS005G038082P08LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4734608839257414460788225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (12897510459206083145065090233661791552025903124397220453867508703011402619810018066511189692530859375 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (61064667024572075881561121553837440373165623934154171912787339259048471518120965665105712543843272546277195319746699130859375 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (533962248428075109889 : Int) * (4299461088972327765429308095264642940152457552874455218628751352467814202202620453636737746825925829 : Int) * (61064667024572075881561121553837440373165623934154171912787339259048471518120965665105712543843272546277195319746699130859375 : Int) = (2295749910096684421546758849898383777382785004799534287674479995132266674156954704858173879215931760994086052203338422981 : Int) * 4734608839257414460788225 * 12897510459206083145065090233661791552025903124397220453867508703011402619810018066511189692530859375 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G038082P08LogY ^ 2) * q11EdgeS005G038082P08LogH1) = N3.frac (2295749910096684421546758849898383777382785004799534287674479995132266674156954704858173879215931760994086052203338422981) (61064667024572075881561121553837440373165623934154171912787339259048471518120965665105712543843272546277195319746699130859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (61064667024572075881561121553837440373165623934154171912787339259048471518120965665105712543843272546277195319746699130859375 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (61064667024572075881561121553837440373165623934154171912787339259048471518120965665105712543843272546277195319746699130859375 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 61064667024572075881561121553837440373165623934154171912787339259048471518120965665105712543843272546277195319746699130859375 + (2295749910096684421546758849898383777382785004799534287674479995132266674156954704858173879215931760994086052203338422981 : Int) * 1) * (61064667024572075881561121553837440373165623934154171912787339259048471518120965665105712543843272546277195319746699130859375 : Int) = (61066962774482172565982668312687338756943006719158971447075013739043603784795122619810570717722488478038189405798902469282356 : Int) * 1 * 61064667024572075881561121553837440373165623934154171912787339259048471518120965665105712543843272546277195319746699130859375 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G038082P08LogY ^ 2) * q11EdgeS005G038082P08LogH1)) = N3.frac (61066962774482172565982668312687338756943006719158971447075013739043603784795122619810570717722488478038189405798902469282356) (61064667024572075881561121553837440373165623934154171912787339259048471518120965665105712543843272546277195319746699130859375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (61064667024572075881561121553837440373165623934154171912787339259048471518120965665105712543843272546277195319746699130859375 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (61064667024572075881561121553837440373165623934154171912787339259048471518120965665105712543843272546277195319746699130859375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (61066962774482172565982668312687338756943006719158971447075013739043603784795122619810570717722488478038189405798902469282356 : Int) * 61064667024572075881561121553837440373165623934154171912787339259048471518120965665105712543843272546277195319746699130859375 = (61066962774482172565982668312687338756943006719158971447075013739043603784795122619810570717722488478038189405798902469282356 : Int) * 61064667024572075881561121553837440373165623934154171912787339259048471518120965665105712543843272546277195319746699130859375 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G038082P08LogY ^ 2) * q11EdgeS005G038082P08LogH1)) = q11EdgeS005G038082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G038082P08LogY ^ 2) 0 5 q11EdgeS005G038082P08LogH1 q11EdgeS005G038082P08LogH0 q11EdgeS005G038082P08LogH1_exact hBridge32
theorem q11EdgeS005G038082P08LogP0_exact : (q11EdgeS005G038082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G038082P08LogP0 := by
  have hBridge1 : q11EdgeS005G038082P08LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G038082P08LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G038082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G038082P08LogP1_exact : (q11EdgeS005G038082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G038082P08LogP1 := by
  have hBridge1 : q11EdgeS005G038082P08LogP1 = N3.frac (533962248428075109889) (4734608839257414460788225) := by simp only [q11EdgeS005G038082P08LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082P08LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G038082P08LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082P08LogY = N3.frac (-23107623167) (2175915632385) := by simp only [q11EdgeS005G038082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2175915632385 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2175915632385 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4734608839257414460788225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-23107623167 : Int) * (-23107623167 : Int) * (4734608839257414460788225 : Int) = (533962248428075109889 : Int) * 2175915632385 * 2175915632385 := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082P08LogY * q11EdgeS005G038082P08LogY) = N3.frac (533962248428075109889) (4734608839257414460788225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P08LogY ^ 2) = (q11EdgeS005G038082P08LogY * q11EdgeS005G038082P08LogY) := pow_two q11EdgeS005G038082P08LogY
  have hBridge10 : (q11EdgeS005G038082P08LogY ^ 2) = N3.frac (533962248428075109889) (4734608839257414460788225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4734608839257414460788225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4734608839257414460788225 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (533962248428075109889 : Int) * (4734608839257414460788225 : Int) = (533962248428075109889 : Int) * 1 * 4734608839257414460788225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082P08LogP0 * (q11EdgeS005G038082P08LogY ^ 2)) = N3.frac (533962248428075109889) (4734608839257414460788225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4734608839257414460788225 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4734608839257414460788225 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (533962248428075109889 : Int) * 4734608839257414460788225 = (533962248428075109889 : Int) * 4734608839257414460788225 := by decide +kernel
  have hBridge19 : (q11EdgeS005G038082P08LogP0 * (q11EdgeS005G038082P08LogY ^ 2)) = q11EdgeS005G038082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P08LogY ^ 2) 0 q11EdgeS005G038082P08LogP0 q11EdgeS005G038082P08LogP1 q11EdgeS005G038082P08LogP0_exact hBridge19
theorem q11EdgeS005G038082P08LogP2_exact : (q11EdgeS005G038082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G038082P08LogP2 := by
  have hBridge1 : q11EdgeS005G038082P08LogP2 = N3.frac (285115682746365400161603240650479425592321) (22416520860774441483734960188864442626088298650625) := by simp only [q11EdgeS005G038082P08LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082P08LogP1 = N3.frac (533962248428075109889) (4734608839257414460788225) := by simp only [q11EdgeS005G038082P08LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082P08LogY = N3.frac (-23107623167) (2175915632385) := by simp only [q11EdgeS005G038082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2175915632385 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2175915632385 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4734608839257414460788225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-23107623167 : Int) * (-23107623167 : Int) * (4734608839257414460788225 : Int) = (533962248428075109889 : Int) * 2175915632385 * 2175915632385 := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082P08LogY * q11EdgeS005G038082P08LogY) = N3.frac (533962248428075109889) (4734608839257414460788225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P08LogY ^ 2) = (q11EdgeS005G038082P08LogY * q11EdgeS005G038082P08LogY) := pow_two q11EdgeS005G038082P08LogY
  have hBridge10 : (q11EdgeS005G038082P08LogY ^ 2) = N3.frac (533962248428075109889) (4734608839257414460788225) := hBridge9.trans hBridge8
  have hInt11 : (4734608839257414460788225 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4734608839257414460788225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (22416520860774441483734960188864442626088298650625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (533962248428075109889 : Int) * (533962248428075109889 : Int) * (22416520860774441483734960188864442626088298650625 : Int) = (285115682746365400161603240650479425592321 : Int) * 4734608839257414460788225 * 4734608839257414460788225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082P08LogP1 * (q11EdgeS005G038082P08LogY ^ 2)) = N3.frac (285115682746365400161603240650479425592321) (22416520860774441483734960188864442626088298650625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22416520860774441483734960188864442626088298650625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (22416520860774441483734960188864442626088298650625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (285115682746365400161603240650479425592321 : Int) * 22416520860774441483734960188864442626088298650625 = (285115682746365400161603240650479425592321 : Int) * 22416520860774441483734960188864442626088298650625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G038082P08LogP1 * (q11EdgeS005G038082P08LogY ^ 2)) = q11EdgeS005G038082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P08LogY ^ 2) 1 q11EdgeS005G038082P08LogP1 q11EdgeS005G038082P08LogP2 q11EdgeS005G038082P08LogP1_exact hBridge19
theorem q11EdgeS005G038082P08LogP3_exact : (q11EdgeS005G038082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G038082P08LogP3 := by
  have hBridge1 : q11EdgeS005G038082P08LogP3 = N3.frac (152241011021355010122436859651340741966896944648574410989562369) (106133457812820895664304067435331867128941058292384074472792812241388890625) := by simp only [q11EdgeS005G038082P08LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082P08LogP2 = N3.frac (285115682746365400161603240650479425592321) (22416520860774441483734960188864442626088298650625) := by simp only [q11EdgeS005G038082P08LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082P08LogY = N3.frac (-23107623167) (2175915632385) := by simp only [q11EdgeS005G038082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2175915632385 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2175915632385 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4734608839257414460788225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-23107623167 : Int) * (-23107623167 : Int) * (4734608839257414460788225 : Int) = (533962248428075109889 : Int) * 2175915632385 * 2175915632385 := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082P08LogY * q11EdgeS005G038082P08LogY) = N3.frac (533962248428075109889) (4734608839257414460788225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P08LogY ^ 2) = (q11EdgeS005G038082P08LogY * q11EdgeS005G038082P08LogY) := pow_two q11EdgeS005G038082P08LogY
  have hBridge10 : (q11EdgeS005G038082P08LogY ^ 2) = N3.frac (533962248428075109889) (4734608839257414460788225) := hBridge9.trans hBridge8
  have hInt11 : (22416520860774441483734960188864442626088298650625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4734608839257414460788225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (106133457812820895664304067435331867128941058292384074472792812241388890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (285115682746365400161603240650479425592321 : Int) * (533962248428075109889 : Int) * (106133457812820895664304067435331867128941058292384074472792812241388890625 : Int) = (152241011021355010122436859651340741966896944648574410989562369 : Int) * 22416520860774441483734960188864442626088298650625 * 4734608839257414460788225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082P08LogP2 * (q11EdgeS005G038082P08LogY ^ 2)) = N3.frac (152241011021355010122436859651340741966896944648574410989562369) (106133457812820895664304067435331867128941058292384074472792812241388890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (106133457812820895664304067435331867128941058292384074472792812241388890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (106133457812820895664304067435331867128941058292384074472792812241388890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (152241011021355010122436859651340741966896944648574410989562369 : Int) * 106133457812820895664304067435331867128941058292384074472792812241388890625 = (152241011021355010122436859651340741966896944648574410989562369 : Int) * 106133457812820895664304067435331867128941058292384074472792812241388890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G038082P08LogP2 * (q11EdgeS005G038082P08LogY ^ 2)) = q11EdgeS005G038082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P08LogY ^ 2) 2 q11EdgeS005G038082P08LogP2 q11EdgeS005G038082P08LogP3 q11EdgeS005G038082P08LogP2_exact hBridge19
theorem q11EdgeS005G038082P08LogP4_exact : (q11EdgeS005G038082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G038082P08LogP4 := by
  have hBridge1 : q11EdgeS005G038082P08LogP4 = N3.frac (81290952547926084733618146901333264834343992492546566068039468558995872341694167041) (502500407501535706950587931181628242286723498353138459241591248169275426745844859734202195812890625) := by simp only [q11EdgeS005G038082P08LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082P08LogP3 = N3.frac (152241011021355010122436859651340741966896944648574410989562369) (106133457812820895664304067435331867128941058292384074472792812241388890625) := by simp only [q11EdgeS005G038082P08LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082P08LogY = N3.frac (-23107623167) (2175915632385) := by simp only [q11EdgeS005G038082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2175915632385 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2175915632385 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4734608839257414460788225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-23107623167 : Int) * (-23107623167 : Int) * (4734608839257414460788225 : Int) = (533962248428075109889 : Int) * 2175915632385 * 2175915632385 := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082P08LogY * q11EdgeS005G038082P08LogY) = N3.frac (533962248428075109889) (4734608839257414460788225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P08LogY ^ 2) = (q11EdgeS005G038082P08LogY * q11EdgeS005G038082P08LogY) := pow_two q11EdgeS005G038082P08LogY
  have hBridge10 : (q11EdgeS005G038082P08LogY ^ 2) = N3.frac (533962248428075109889) (4734608839257414460788225) := hBridge9.trans hBridge8
  have hInt11 : (106133457812820895664304067435331867128941058292384074472792812241388890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4734608839257414460788225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (502500407501535706950587931181628242286723498353138459241591248169275426745844859734202195812890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (152241011021355010122436859651340741966896944648574410989562369 : Int) * (533962248428075109889 : Int) * (502500407501535706950587931181628242286723498353138459241591248169275426745844859734202195812890625 : Int) = (81290952547926084733618146901333264834343992492546566068039468558995872341694167041 : Int) * 106133457812820895664304067435331867128941058292384074472792812241388890625 * 4734608839257414460788225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082P08LogP3 * (q11EdgeS005G038082P08LogY ^ 2)) = N3.frac (81290952547926084733618146901333264834343992492546566068039468558995872341694167041) (502500407501535706950587931181628242286723498353138459241591248169275426745844859734202195812890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (502500407501535706950587931181628242286723498353138459241591248169275426745844859734202195812890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (502500407501535706950587931181628242286723498353138459241591248169275426745844859734202195812890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (81290952547926084733618146901333264834343992492546566068039468558995872341694167041 : Int) * 502500407501535706950587931181628242286723498353138459241591248169275426745844859734202195812890625 = (81290952547926084733618146901333264834343992492546566068039468558995872341694167041 : Int) * 502500407501535706950587931181628242286723498353138459241591248169275426745844859734202195812890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G038082P08LogP3 * (q11EdgeS005G038082P08LogY ^ 2)) = q11EdgeS005G038082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P08LogY ^ 2) 3 q11EdgeS005G038082P08LogP3 q11EdgeS005G038082P08LogP4 q11EdgeS005G038082P08LogP3_exact hBridge19
theorem q11EdgeS005G038082P08LogP5_exact : (q11EdgeS005G038082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G038082P08LogP5 := by
  have hBridge1 : q11EdgeS005G038082P08LogP5 = N3.frac (43406299799350573387136170154423257815478448021188231629844737867512350772473360093868014480506396968449) (2379142871087223735645238502097562611941517815616396308290415815287602786420297363575547241967919709595215402068053212890625) := by simp only [q11EdgeS005G038082P08LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082P08LogP4 = N3.frac (81290952547926084733618146901333264834343992492546566068039468558995872341694167041) (502500407501535706950587931181628242286723498353138459241591248169275426745844859734202195812890625) := by simp only [q11EdgeS005G038082P08LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082P08LogY = N3.frac (-23107623167) (2175915632385) := by simp only [q11EdgeS005G038082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2175915632385 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2175915632385 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4734608839257414460788225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-23107623167 : Int) * (-23107623167 : Int) * (4734608839257414460788225 : Int) = (533962248428075109889 : Int) * 2175915632385 * 2175915632385 := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082P08LogY * q11EdgeS005G038082P08LogY) = N3.frac (533962248428075109889) (4734608839257414460788225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P08LogY ^ 2) = (q11EdgeS005G038082P08LogY * q11EdgeS005G038082P08LogY) := pow_two q11EdgeS005G038082P08LogY
  have hBridge10 : (q11EdgeS005G038082P08LogY ^ 2) = N3.frac (533962248428075109889) (4734608839257414460788225) := hBridge9.trans hBridge8
  have hInt11 : (502500407501535706950587931181628242286723498353138459241591248169275426745844859734202195812890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4734608839257414460788225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2379142871087223735645238502097562611941517815616396308290415815287602786420297363575547241967919709595215402068053212890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (81290952547926084733618146901333264834343992492546566068039468558995872341694167041 : Int) * (533962248428075109889 : Int) * (2379142871087223735645238502097562611941517815616396308290415815287602786420297363575547241967919709595215402068053212890625 : Int) = (43406299799350573387136170154423257815478448021188231629844737867512350772473360093868014480506396968449 : Int) * 502500407501535706950587931181628242286723498353138459241591248169275426745844859734202195812890625 * 4734608839257414460788225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082P08LogP4 * (q11EdgeS005G038082P08LogY ^ 2)) = N3.frac (43406299799350573387136170154423257815478448021188231629844737867512350772473360093868014480506396968449) (2379142871087223735645238502097562611941517815616396308290415815287602786420297363575547241967919709595215402068053212890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2379142871087223735645238502097562611941517815616396308290415815287602786420297363575547241967919709595215402068053212890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2379142871087223735645238502097562611941517815616396308290415815287602786420297363575547241967919709595215402068053212890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (43406299799350573387136170154423257815478448021188231629844737867512350772473360093868014480506396968449 : Int) * 2379142871087223735645238502097562611941517815616396308290415815287602786420297363575547241967919709595215402068053212890625 = (43406299799350573387136170154423257815478448021188231629844737867512350772473360093868014480506396968449 : Int) * 2379142871087223735645238502097562611941517815616396308290415815287602786420297363575547241967919709595215402068053212890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G038082P08LogP4 * (q11EdgeS005G038082P08LogY ^ 2)) = q11EdgeS005G038082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P08LogY ^ 2) 4 q11EdgeS005G038082P08LogP4 q11EdgeS005G038082P08LogP5 q11EdgeS005G038082P08LogP4_exact hBridge19
theorem q11EdgeS005G038082P08LogP6_exact : (q11EdgeS005G038082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G038082P08LogP6 := by
  have hBridge1 : q11EdgeS005G038082P08LogP6 = N3.frac (23177325436804337662366079051299824864497779489723134513997926978006992720878160955826503685815365557458432243988262140892161) (11264310867305832818055612780667268732471858266278328844443648801104880370076500088559129501293746463391817068909316325677021326576971517168212890625) := by simp only [q11EdgeS005G038082P08LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082P08LogP5 = N3.frac (43406299799350573387136170154423257815478448021188231629844737867512350772473360093868014480506396968449) (2379142871087223735645238502097562611941517815616396308290415815287602786420297363575547241967919709595215402068053212890625) := by simp only [q11EdgeS005G038082P08LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082P08LogY = N3.frac (-23107623167) (2175915632385) := by simp only [q11EdgeS005G038082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2175915632385 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2175915632385 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4734608839257414460788225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-23107623167 : Int) * (-23107623167 : Int) * (4734608839257414460788225 : Int) = (533962248428075109889 : Int) * 2175915632385 * 2175915632385 := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082P08LogY * q11EdgeS005G038082P08LogY) = N3.frac (533962248428075109889) (4734608839257414460788225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P08LogY ^ 2) = (q11EdgeS005G038082P08LogY * q11EdgeS005G038082P08LogY) := pow_two q11EdgeS005G038082P08LogY
  have hBridge10 : (q11EdgeS005G038082P08LogY ^ 2) = N3.frac (533962248428075109889) (4734608839257414460788225) := hBridge9.trans hBridge8
  have hInt11 : (2379142871087223735645238502097562611941517815616396308290415815287602786420297363575547241967919709595215402068053212890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4734608839257414460788225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (11264310867305832818055612780667268732471858266278328844443648801104880370076500088559129501293746463391817068909316325677021326576971517168212890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (43406299799350573387136170154423257815478448021188231629844737867512350772473360093868014480506396968449 : Int) * (533962248428075109889 : Int) * (11264310867305832818055612780667268732471858266278328844443648801104880370076500088559129501293746463391817068909316325677021326576971517168212890625 : Int) = (23177325436804337662366079051299824864497779489723134513997926978006992720878160955826503685815365557458432243988262140892161 : Int) * 2379142871087223735645238502097562611941517815616396308290415815287602786420297363575547241967919709595215402068053212890625 * 4734608839257414460788225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082P08LogP5 * (q11EdgeS005G038082P08LogY ^ 2)) = N3.frac (23177325436804337662366079051299824864497779489723134513997926978006992720878160955826503685815365557458432243988262140892161) (11264310867305832818055612780667268732471858266278328844443648801104880370076500088559129501293746463391817068909316325677021326576971517168212890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11264310867305832818055612780667268732471858266278328844443648801104880370076500088559129501293746463391817068909316325677021326576971517168212890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (11264310867305832818055612780667268732471858266278328844443648801104880370076500088559129501293746463391817068909316325677021326576971517168212890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (23177325436804337662366079051299824864497779489723134513997926978006992720878160955826503685815365557458432243988262140892161 : Int) * 11264310867305832818055612780667268732471858266278328844443648801104880370076500088559129501293746463391817068909316325677021326576971517168212890625 = (23177325436804337662366079051299824864497779489723134513997926978006992720878160955826503685815365557458432243988262140892161 : Int) * 11264310867305832818055612780667268732471858266278328844443648801104880370076500088559129501293746463391817068909316325677021326576971517168212890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G038082P08LogP5 * (q11EdgeS005G038082P08LogY ^ 2)) = q11EdgeS005G038082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P08LogY ^ 2) 5 q11EdgeS005G038082P08LogP5 q11EdgeS005G038082P08LogP6 q11EdgeS005G038082P08LogP5_exact hBridge19
def q11EdgeS005G038082P08LogPositive : QI := ⟨((738769487075 : Rat) / 1099511627776), ((738769487077 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G038082P08LogPositive_exact : logPos q11EdgeS005G038082P08LogArgument q11EdgeS005G038082P08LogK = q11EdgeS005G038082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G038082P08LogArgument q11EdgeS005G038082P08LogK q11EdgeS005G038082P08LogDown q11EdgeS005G038082P08LogUp q11EdgeS005G038082P08LogY q11EdgeS005G038082P08LogH0 q11EdgeS005G038082P08LogP6 q11EdgeS005G038082P08LogPositive
    q11EdgeS005G038082P08LogDown_exact q11EdgeS005G038082P08LogUp_exact q11EdgeS005G038082P08LogY_exact q11EdgeS005G038082P08LogH0_exact q11EdgeS005G038082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082P08LogDown = N3.frac (1076404004609) (1099511627776) := by simp only [q11EdgeS005G038082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G038082P08LogUp = N3.frac (538202002305) (549755813888) := by simp only [q11EdgeS005G038082P08LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G038082P08LogY = N3.frac (-23107623167) (2175915632385) := by simp only [q11EdgeS005G038082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G038082P08LogH0 = N3.frac (61066962774482172565982668312687338756943006719158971447075013739043603784795122619810570717722488478038189405798902469282356) (61064667024572075881561121553837440373165623934154171912787339259048471518120965665105712543843272546277195319746699130859375) := by simp only [q11EdgeS005G038082P08LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G038082P08LogP6 = N3.frac (23177325436804337662366079051299824864497779489723134513997926978006992720878160955826503685815365557458432243988262140892161) (11264310867305832818055612780667268732471858266278328844443648801104880370076500088559129501293746463391817068909316325677021326576971517168212890625) := by simp only [q11EdgeS005G038082P08LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1076404004609 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G038082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2175915632385 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-23107623167 : Int) * 1 < (0 : Int) * 2175915632385 := by decide +kernel
  have hBridge16 : q11EdgeS005G038082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G038082P08LogY) = N3.frac (23107623167) (2175915632385) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-23107623167) (2175915632385))
  have hInt18 : (2175915632385 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (61064667024572075881561121553837440373165623934154171912787339259048471518120965665105712543843272546277195319746699130859375 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (132871563565151204825839274166848047893066408987028166577698668371873992236719841992115368637712761420860652631670801117340206821630859375 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-23107623167 : Int) * (61066962774482172565982668312687338756943006719158971447075013739043603784795122619810570717722488478038189405798902469282356 : Int) * (132871563565151204825839274166848047893066408987028166577698668371873992236719841992115368637712761420860652631670801117340206821630859375 : Int) = (-1411112363745950847214192942422730749087513204162274511366322101863167271240700657798140477068335992232005836224172682842362475369941452 : Int) * 2175915632385 * 61064667024572075881561121553837440373165623934154171912787339259048471518120965665105712543843272546277195319746699130859375 := by decide +kernel
  have hBridge22 : (q11EdgeS005G038082P08LogY * q11EdgeS005G038082P08LogH0) = N3.frac (-1411112363745950847214192942422730749087513204162274511366322101863167271240700657798140477068335992232005836224172682842362475369941452) (132871563565151204825839274166848047893066408987028166577698668371873992236719841992115368637712761420860652631670801117340206821630859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (132871563565151204825839274166848047893066408987028166577698668371873992236719841992115368637712761420860652631670801117340206821630859375 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (132871563565151204825839274166848047893066408987028166577698668371873992236719841992115368637712761420860652631670801117340206821630859375 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-1411112363745950847214192942422730749087513204162274511366322101863167271240700657798140477068335992232005836224172682842362475369941452 : Int) * (132871563565151204825839274166848047893066408987028166577698668371873992236719841992115368637712761420860652631670801117340206821630859375 : Int) = (-2822224727491901694428385884845461498175026408324549022732644203726334542481401315596280954136671984464011672448345365684724950739882904 : Int) * 1 * 132871563565151204825839274166848047893066408987028166577698668371873992236719841992115368637712761420860652631670801117340206821630859375 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G038082P08LogY * q11EdgeS005G038082P08LogH0)) = N3.frac (-2822224727491901694428385884845461498175026408324549022732644203726334542481401315596280954136671984464011672448345365684724950739882904) (132871563565151204825839274166848047893066408987028166577698668371873992236719841992115368637712761420860652631670801117340206821630859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2175915632385 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (11264310867305832818055612780667268732471858266278328844443648801104880370076500088559129501293746463391817068909316325677021326576971517168212890625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (24510190104214999037498565329744308346287240863685099627978588374552972857164780521024646772272692011537062889530052155003520473081862586157204836324605712890625 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (23107623167 : Int) * (23177325436804337662366079051299824864497779489723134513997926978006992720878160955826503685815365557458432243988262140892161 : Int) * (24510190104214999037498565329744308346287240863685099627978588374552972857164780521024646772272692011537062889530052155003520473081862586157204836324605712890625 : Int) = (535572902212598307412981032320769214501911525156783741511515783226968684484964556687211380202958030440100338560682962722948717572293887 : Int) * 2175915632385 * 11264310867305832818055612780667268732471858266278328844443648801104880370076500088559129501293746463391817068909316325677021326576971517168212890625 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G038082P08LogY) * q11EdgeS005G038082P08LogP6) = N3.frac (535572902212598307412981032320769214501911525156783741511515783226968684484964556687211380202958030440100338560682962722948717572293887) (24510190104214999037498565329744308346287240863685099627978588374552972857164780521024646772272692011537062889530052155003520473081862586157204836324605712890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2175915632385 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2175915632385 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4734608839257414460788225 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-23107623167 : Int) * (-23107623167 : Int) * (4734608839257414460788225 : Int) = (533962248428075109889 : Int) * 2175915632385 * 2175915632385 := by decide +kernel
  have hBridge37 : (q11EdgeS005G038082P08LogY * q11EdgeS005G038082P08LogY) = N3.frac (533962248428075109889) (4734608839257414460788225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G038082P08LogY ^ 2) = (q11EdgeS005G038082P08LogY * q11EdgeS005G038082P08LogY) := pow_two q11EdgeS005G038082P08LogY
  have hBridge39 : (q11EdgeS005G038082P08LogY ^ 2) = N3.frac (533962248428075109889) (4734608839257414460788225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4734608839257414460788225 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (4734608839257414460788225 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 4734608839257414460788225 - (533962248428075109889 : Int) * 1) * (4734608839257414460788225 : Int) = (4734074877008986385678336 : Int) * 1 * 4734608839257414460788225 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G038082P08LogY ^ 2)) = N3.frac (4734074877008986385678336) (4734608839257414460788225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (24510190104214999037498565329744308346287240863685099627978588374552972857164780521024646772272692011537062889530052155003520473081862586157204836324605712890625 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4734608839257414460788225 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (24507425880883827529409098228266222356477253115098920777305337342843346666591242635196598342411335259325333341630748000953669773451528520376038037913600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (4734074877008986385678336 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (535572902212598307412981032320769214501911525156783741511515783226968684484964556687211380202958030440100338560682962722948717572293887 : Int) * 4734608839257414460788225 * (24507425880883827529409098228266222356477253115098920777305337342843346666591242635196598342411335259325333341630748000953669773451528520376038037913600000000000 : Int) = (535572902212598307412981032320769214501911525156783741511515783226968684484964556687211380202958030440100338560682962722948717572293887 : Int) * 24510190104214999037498565329744308346287240863685099627978588374552972857164780521024646772272692011537062889530052155003520473081862586157204836324605712890625 * (4734074877008986385678336 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G038082P08LogY) * q11EdgeS005G038082P08LogP6) / ((1 : Rat) - (q11EdgeS005G038082P08LogY ^ 2))) = N3.frac (535572902212598307412981032320769214501911525156783741511515783226968684484964556687211380202958030440100338560682962722948717572293887) (24507425880883827529409098228266222356477253115098920777305337342843346666591242635196598342411335259325333341630748000953669773451528520376038037913600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (24507425880883827529409098228266222356477253115098920777305337342843346666591242635196598342411335259325333341630748000953669773451528520376038037913600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (12253712940441913764704549114133111178238626557549460388652668671421673333295621317598299171205667629662666670815374000476834886725764260188019018956800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (535572902212598307412981032320769214501911525156783741511515783226968684484964556687211380202958030440100338560682962722948717572293887 : Int) * (12253712940441913764704549114133111178238626557549460388652668671421673333295621317598299171205667629662666670815374000476834886725764260188019018956800000000000 : Int) = (535572902212598307412981032320769214501911525156783741511515783226968684484964556687211380202958030440100338560682962722948717572293887 : Int) * 1 * 24507425880883827529409098228266222356477253115098920777305337342843346666591242635196598342411335259325333341630748000953669773451528520376038037913600000000000 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G038082P08LogY) * q11EdgeS005G038082P08LogP6) / ((1 : Rat) - (q11EdgeS005G038082P08LogY ^ 2)))) = N3.frac (535572902212598307412981032320769214501911525156783741511515783226968684484964556687211380202958030440100338560682962722948717572293887) (12253712940441913764704549114133111178238626557549460388652668671421673333295621317598299171205667629662666670815374000476834886725764260188019018956800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G038082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G038082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G038082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G038082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((538202002305 : Int) * 1099511627776 - (1076404004609 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G038082P08LogUp - q11EdgeS005G038082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1076404004609 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1076404004609 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (1076404004609 : Int) = (1 : Int) * 1099511627776 * (1076404004609 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G038082P08LogUp - q11EdgeS005G038082P08LogDown) / q11EdgeS005G038082P08LogDown) = N3.frac (1) (1076404004609) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (132871563565151204825839274166848047893066408987028166577698668371873992236719841992115368637712761420860652631670801117340206821630859375 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (12253712940441913764704549114133111178238626557549460388652668671421673333295621317598299171205667629662666670815374000476834886725764260188019018956800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (188707179282805471976450056357649912144874848986261689985251097539893769332752568291013807236567281496805066730556759607343257255576769606895492891934720000000000 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-2822224727491901694428385884845461498175026408324549022732644203726334542481401315596280954136671984464011672448345365684724950739882904 : Int) * 12253712940441913764704549114133111178238626557549460388652668671421673333295621317598299171205667629662666670815374000476834886725764260188019018956800000000000 - (535572902212598307412981032320769214501911525156783741511515783226968684484964556687211380202958030440100338560682962722948717572293887 : Int) * 132871563565151204825839274166848047893066408987028166577698668371873992236719841992115368637712761420860652631670801117340206821630859375) * (188707179282805471976450056357649912144874848986261689985251097539893769332752568291013807236567281496805066730556759607343257255576769606895492891934720000000000 : Int) = (-4008186953907883389725807679482058103292754485478477663762885068085707630357288904343725355932379046677924068119902934761847428904315358543157237854855988196183 : Int) * 132871563565151204825839274166848047893066408987028166577698668371873992236719841992115368637712761420860652631670801117340206821630859375 * 12253712940441913764704549114133111178238626557549460388652668671421673333295621317598299171205667629662666670815374000476834886725764260188019018956800000000000 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G038082P08LogY * q11EdgeS005G038082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G038082P08LogY) * q11EdgeS005G038082P08LogP6) / ((1 : Rat) - (q11EdgeS005G038082P08LogY ^ 2))))) = N3.frac (-4008186953907883389725807679482058103292754485478477663762885068085707630357288904343725355932379046677924068119902934761847428904315358543157237854855988196183) (188707179282805471976450056357649912144874848986261689985251097539893769332752568291013807236567281496805066730556759607343257255576769606895492891934720000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G038082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (188707179282805471976450056357649912144874848986261689985251097539893769332752568291013807236567281496805066730556759607343257255576769606895492891934720000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (9214217738418235936350100408088374616448967235657309081311088747065125455700808998584658556473011791836184898952966777702307483182459453461693988864000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-4008186953907883389725807679482058103292754485478477663762885068085707630357288904343725355932379046677924068119902934761847428904315358543157237854855988196183 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 188707179282805471976450056357649912144874848986261689985251097539893769332752568291013807236567281496805066730556759607343257255576769606895492891934720000000000) * (9214217738418235936350100408088374616448967235657309081311088747065125455700808998584658556473011791836184898952966777702307483182459453461693988864000000000000000000000 : Int) = (6191096792841252533790985227018461878496404619785131100483476834205144143585219707747484226326707724453005229518768886932664841641990692250426109435066315822779684285413 : Int) * 188707179282805471976450056357649912144874848986261689985251097539893769332752568291013807236567281496805066730556759607343257255576769606895492891934720000000000 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G038082P08LogY * q11EdgeS005G038082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G038082P08LogY) * q11EdgeS005G038082P08LogP6) / ((1 : Rat) - (q11EdgeS005G038082P08LogY ^ 2))))) + ((q11EdgeS005G038082P08LogK : Rat) * L2.lo)) = N3.frac (6191096792841252533790985227018461878496404619785131100483476834205144143585219707747484226326707724453005229518768886932664841641990692250426109435066315822779684285413) (9214217738418235936350100408088374616448967235657309081311088747065125455700808998584658556473011791836184898952966777702307483182459453461693988864000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (132871563565151204825839274166848047893066408987028166577698668371873992236719841992115368637712761420860652631670801117340206821630859375 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (12253712940441913764704549114133111178238626557549460388652668671421673333295621317598299171205667629662666670815374000476834886725764260188019018956800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (943535896414027359882250281788249560724374244931308449926255487699468846663762841455069036182836407484025333652783798036716286277883848034477464459673600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-2822224727491901694428385884845461498175026408324549022732644203726334542481401315596280954136671984464011672448345365684724950739882904 : Int) * 12253712940441913764704549114133111178238626557549460388652668671421673333295621317598299171205667629662666670815374000476834886725764260188019018956800000000000 + (535572902212598307412981032320769214501911525156783741511515783226968684484964556687211380202958030440100338560682962722948717572293887 : Int) * 132871563565151204825839274166848047893066408987028166577698668371873992236719841992115368637712761420860652631670801117340206821630859375) * (943535896414027359882250281788249560724374244931308449926255487699468846663762841455069036182836407484025333652783798036716286277883848034477464459673600000000000 : Int) = (-20040934769539416948628955919183349776324430828313410920355392046053664007090251748288009826484484548847890510046963418272549369069438447539526855171773807722317 : Int) * 132871563565151204825839274166848047893066408987028166577698668371873992236719841992115368637712761420860652631670801117340206821630859375 * 12253712940441913764704549114133111178238626557549460388652668671421673333295621317598299171205667629662666670815374000476834886725764260188019018956800000000000 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G038082P08LogY * q11EdgeS005G038082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G038082P08LogY) * q11EdgeS005G038082P08LogP6) / ((1 : Rat) - (q11EdgeS005G038082P08LogY ^ 2))))) = N3.frac (-20040934769539416948628955919183349776324430828313410920355392046053664007090251748288009826484484548847890510046963418272549369069438447539526855171773807722317) (943535896414027359882250281788249560724374244931308449926255487699468846663762841455069036182836407484025333652783798036716286277883848034477464459673600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (943535896414027359882250281788249560724374244931308449926255487699468846663762841455069036182836407484025333652783798036716286277883848034477464459673600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1076404004609 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (943535896414027359882250281788249560724374244931308449926255487699468846663762841455069036182836407484025333652783798036716286277883848034477464459673600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-20040934769539416948628955919183349776324430828313410920355392046053664007090251748288009826484484548847890510046963418272549369069438447539526855171773807722317 : Int) * 1076404004609 + (1 : Int) * 943535896414027359882250281788249560724374244931308449926255487699468846663762841455069036182836407484025333652783798036716286277883848034477464459673600000000000) * (943535896414027359882250281788249560724374244931308449926255487699468846663762841455069036182836407484025333652783798036716286277883848034477464459673600000000000 : Int) = (-20040934768662853973784985988909593014777182168188490193179026277838025954840731062889477302958714823677263362458692833605041004826858305247383782301373807722317 : Int) * 943535896414027359882250281788249560724374244931308449926255487699468846663762841455069036182836407484025333652783798036716286277883848034477464459673600000000000 * 1076404004609 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G038082P08LogY * q11EdgeS005G038082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G038082P08LogY) * q11EdgeS005G038082P08LogP6) / ((1 : Rat) - (q11EdgeS005G038082P08LogY ^ 2))))) + ((q11EdgeS005G038082P08LogUp - q11EdgeS005G038082P08LogDown) / q11EdgeS005G038082P08LogDown)) = N3.frac (-20040934768662853973784985988909593014777182168188490193179026277838025954840731062889477302958714823677263362458692833605041004826858305247383782301373807722317) (943535896414027359882250281788249560724374244931308449926255487699468846663762841455069036182836407484025333652783798036716286277883848034477464459673600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G038082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (943535896414027359882250281788249560724374244931308449926255487699468846663762841455069036182836407484025333652783798036716286277883848034477464459673600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (9214217738418235936350100408088374616448967235657309081311088747065125455700808998584658556473011791836184898952966777702307483182459453461693988864000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-20040934768662853973784985988909593014777182168188490193179026277838025954840731062889477302958714823677263362458692833605041004826858305247383782301373807722317 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 943535896414027359882250281788249560724374244931308449926255487699468846663762841455069036182836407484025333652783798036716286277883848034477464459673600000000000) * (9214217738418235936350100408088374616448967235657309081311088747065125455700808998584658556473011791836184898952966777702307483182459453461693988864000000000000000000000 : Int) = (6191096792849812719101410894058644738472662828193257542733083995411411923339828779490927764640838029640187124189898362007745129467649894257312034173843561733844874368027 : Int) * 943535896414027359882250281788249560724374244931308449926255487699468846663762841455069036182836407484025333652783798036716286277883848034477464459673600000000000 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G038082P08LogY * q11EdgeS005G038082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G038082P08LogY) * q11EdgeS005G038082P08LogP6) / ((1 : Rat) - (q11EdgeS005G038082P08LogY ^ 2))))) + ((q11EdgeS005G038082P08LogUp - q11EdgeS005G038082P08LogDown) / q11EdgeS005G038082P08LogDown)) + ((q11EdgeS005G038082P08LogK : Rat) * L2.hi)) = N3.frac (6191096792849812719101410894058644738472662828193257542733083995411411923339828779490927764640838029640187124189898362007745129467649894257312034173843561733844874368027) (9214217738418235936350100408088374616448967235657309081311088747065125455700808998584658556473011791836184898952966777702307483182459453461693988864000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (9214217738418235936350100408088374616448967235657309081311088747065125455700808998584658556473011791836184898952966777702307483182459453461693988864000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (738769487075 : Int) * 9214217738418235936350100408088374616448967235657309081311088747065125455700808998584658556473011791836184898952966777702307483182459453461693988864000000000000000000000 ≤ (6191096792841252533790985227018461878496404619785131100483476834205144143585219707747484226326707724453005229518768886932664841641990692250426109435066315822779684285413 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (6191096792841252533790985227018461878496404619785131100483476834205144143585219707747484226326707724453005229518768886932664841641990692250426109435066315822779684285413 : Int) * 1099511627776 < ((738769487075 : Int)+1) * 9214217738418235936350100408088374616448967235657309081311088747065125455700808998584658556473011791836184898952966777702307483182459453461693988864000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G038082P08LogY * q11EdgeS005G038082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G038082P08LogY) * q11EdgeS005G038082P08LogP6) / ((1 : Rat) - (q11EdgeS005G038082P08LogY ^ 2))))) + ((q11EdgeS005G038082P08LogK : Rat) * L2.lo))) = N3.frac (738769487075) 1099511627776 := root129_rdn_cert (738769487075 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (9214217738418235936350100408088374616448967235657309081311088747065125455700808998584658556473011791836184898952966777702307483182459453461693988864000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((738769487077 : Int)-1) * 9214217738418235936350100408088374616448967235657309081311088747065125455700808998584658556473011791836184898952966777702307483182459453461693988864000000000000000000000 < (6191096792849812719101410894058644738472662828193257542733083995411411923339828779490927764640838029640187124189898362007745129467649894257312034173843561733844874368027 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (6191096792849812719101410894058644738472662828193257542733083995411411923339828779490927764640838029640187124189898362007745129467649894257312034173843561733844874368027 : Int) * 1099511627776 ≤ (738769487077 : Int) * 9214217738418235936350100408088374616448967235657309081311088747065125455700808998584658556473011791836184898952966777702307483182459453461693988864000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G038082P08LogY * q11EdgeS005G038082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G038082P08LogY) * q11EdgeS005G038082P08LogP6) / ((1 : Rat) - (q11EdgeS005G038082P08LogY ^ 2))))) + ((q11EdgeS005G038082P08LogUp - q11EdgeS005G038082P08LogDown) / q11EdgeS005G038082P08LogDown)) + ((q11EdgeS005G038082P08LogK : Rat) * L2.hi))) = N3.frac (738769487077) 1099511627776 := root129_rup_cert (738769487077 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G038082P08LogPositive.lo = N3.frac (738769487075) (1099511627776) := by simp only [q11EdgeS005G038082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G038082P08LogPositive.hi = N3.frac (738769487077) (1099511627776) := by simp only [q11EdgeS005G038082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (738769487075 : Int) * 1099511627776 = (738769487075 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G038082P08LogY * q11EdgeS005G038082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G038082P08LogY) * q11EdgeS005G038082P08LogP6) / ((1 : Rat) - (q11EdgeS005G038082P08LogY ^ 2))))) + ((q11EdgeS005G038082P08LogK : Rat) * L2.lo))) = q11EdgeS005G038082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (738769487077 : Int) * 1099511627776 = (738769487077 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G038082P08LogY * q11EdgeS005G038082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G038082P08LogY) * q11EdgeS005G038082P08LogP6) / ((1 : Rat) - (q11EdgeS005G038082P08LogY ^ 2))))) + ((q11EdgeS005G038082P08LogUp - q11EdgeS005G038082P08LogDown) / q11EdgeS005G038082P08LogDown)) + ((q11EdgeS005G038082P08LogK : Rat) * L2.hi))) = q11EdgeS005G038082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G038082P08LogValue : QI := ⟨((738769487075 : Rat) / 1099511627776), ((738769487077 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G038082P08LogValue_exact : logI q11EdgeS005G038082P08LogArgument = q11EdgeS005G038082P08LogValue := by
  refine q11LogI082_exact q11EdgeS005G038082P08LogArgument q11EdgeS005G038082P08LogK q11EdgeS005G038082P08LogPositive q11EdgeS005G038082P08LogValue q11EdgeS005G038082P08LogK_exact q11EdgeS005G038082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082P08LogArgument = N3.frac (1666837617459214633235598195621934681565432444321) (851310165217739393686262233285359973758025000000) := by simp only [q11EdgeS005G038082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (851310165217739393686262233285359973758025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 851310165217739393686262233285359973758025000000 < (1666837617459214633235598195621934681565432444321 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G038082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G038082P08LogPositive.lo = N3.frac (738769487075) (1099511627776) := by simp only [q11EdgeS005G038082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G038082P08LogPositive.hi = N3.frac (738769487077) (1099511627776) := by simp only [q11EdgeS005G038082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G038082P08LogValue.lo = N3.frac (738769487075) (1099511627776) := by simp only [q11EdgeS005G038082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G038082P08LogValue.hi = N3.frac (738769487077) (1099511627776) := by simp only [q11EdgeS005G038082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (738769487075 : Int) * 1099511627776 = (738769487075 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G038082P08LogPositive.lo = q11EdgeS005G038082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (738769487077 : Int) * 1099511627776 = (738769487077 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G038082P08LogPositive.hi = q11EdgeS005G038082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G038082P08AtanMagnitude : Rat := ((1288719375529420277943889 : Rat) / 77717363531425000000000)
def q11EdgeS005G038082P08AtanReduced : Rat := ((77717363531425000000000 : Rat) / 1288719375529420277943889)
def q11EdgeS005G038082P08AtanRatio : Rat := ((77717363531425000000000 : Rat) / 1288719375529420277943889)
def q11EdgeS005G038082P08AtanDown : Rat := ((8288377837 : Rat) / 137438953472)
def q11EdgeS005G038082P08AtanUp : Rat := ((66307022697 : Rat) / 1099511627776)
def q11EdgeS005G038082P08AtanIndex : Nat := 0
theorem q11EdgeS005G038082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G038082P08AtanArgument = q11EdgeS005G038082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS005G038082P08AtanArgument = N3.frac (-1288719375529420277943889) (77717363531425000000000) := by simp only [q11EdgeS005G038082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (77717363531425000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-1288719375529420277943889 : Int) * 1 < (0 : Int) * 77717363531425000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G038082P08AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G038082P08AtanArgument) = N3.frac (1288719375529420277943889) (77717363531425000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-1288719375529420277943889) (77717363531425000000000))
  have hBridge8 : q11EdgeS005G038082P08AtanMagnitude = N3.frac (1288719375529420277943889) (77717363531425000000000) := by simp only [q11EdgeS005G038082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (77717363531425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (77717363531425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1288719375529420277943889 : Int) * 77717363531425000000000 = (1288719375529420277943889 : Int) * 77717363531425000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G038082P08AtanArgument) = q11EdgeS005G038082P08AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G038082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS005G038082P08AtanMagnitude = q11EdgeS005G038082P08AtanReduced := by
  have hBridge1 : q11EdgeS005G038082P08AtanMagnitude = N3.frac (1288719375529420277943889) (77717363531425000000000) := by simp only [q11EdgeS005G038082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (77717363531425000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 77717363531425000000000 < (1288719375529420277943889 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G038082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (77717363531425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1288719375529420277943889 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1288719375529420277943889 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 77717363531425000000000 * (1288719375529420277943889 : Int) = (77717363531425000000000 : Int) * 1 * (1288719375529420277943889 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G038082P08AtanMagnitude) = N3.frac (77717363531425000000000) (1288719375529420277943889) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G038082P08AtanReduced = N3.frac (77717363531425000000000) (1288719375529420277943889) := by simp only [q11EdgeS005G038082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (1288719375529420277943889 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1288719375529420277943889 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (77717363531425000000000 : Int) * 1288719375529420277943889 = (77717363531425000000000 : Int) * 1288719375529420277943889 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G038082P08AtanMagnitude) = q11EdgeS005G038082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G038082P08AtanIndex_exact : atIdx q11EdgeS005G038082P08AtanReduced = q11EdgeS005G038082P08AtanIndex := by
  have hBridge1 : q11EdgeS005G038082P08AtanReduced = N3.frac (77717363531425000000000) (1288719375529420277943889) := by simp only [q11EdgeS005G038082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1288719375529420277943889 : Int) := by decide +kernel
  have hInt11 : 0 < (8 : Int) := by decide +kernel
  have hInt12 : (77717363531425000000000 : Int) * 8 < (1 : Int) * 1288719375529420277943889 := by decide +kernel
  have hBridge13 : q11EdgeS005G038082P08AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS005G038082P08AtanIndex]
theorem q11EdgeS005G038082P08AtanRatio_exact : (q11EdgeS005G038082P08AtanReduced - (q11EdgeS005G038082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS005G038082P08AtanReduced * ((q11EdgeS005G038082P08AtanIndex : Rat) / 4)) = q11EdgeS005G038082P08AtanRatio := by
  have hBridge1 : q11EdgeS005G038082P08AtanReduced = N3.frac (77717363531425000000000) (1288719375529420277943889) := by simp only [q11EdgeS005G038082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS005G038082P08AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS005G038082P08AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS005G038082P08AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G038082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1288719375529420277943889 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1288719375529420277943889 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((77717363531425000000000 : Int) * 1 - (0 : Int) * 1288719375529420277943889) * (1288719375529420277943889 : Int) = (77717363531425000000000 : Int) * 1288719375529420277943889 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeS005G038082P08AtanReduced - ((q11EdgeS005G038082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (77717363531425000000000) (1288719375529420277943889) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1288719375529420277943889 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (77717363531425000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1288719375529420277943889 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeS005G038082P08AtanReduced * ((q11EdgeS005G038082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G038082P08AtanReduced * ((q11EdgeS005G038082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1288719375529420277943889 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1288719375529420277943889 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (77717363531425000000000 : Int) * 1 * (1288719375529420277943889 : Int) = (77717363531425000000000 : Int) * 1288719375529420277943889 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G038082P08AtanReduced - ((q11EdgeS005G038082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G038082P08AtanReduced * ((q11EdgeS005G038082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (77717363531425000000000) (1288719375529420277943889) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G038082P08AtanRatio = N3.frac (77717363531425000000000) (1288719375529420277943889) := by simp only [q11EdgeS005G038082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1288719375529420277943889 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1288719375529420277943889 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (77717363531425000000000 : Int) * 1288719375529420277943889 = (77717363531425000000000 : Int) * 1288719375529420277943889 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G038082P08AtanReduced - ((q11EdgeS005G038082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G038082P08AtanReduced * ((q11EdgeS005G038082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G038082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G038082P08AtanDown_exact : rdn q11EdgeS005G038082P08AtanRatio = q11EdgeS005G038082P08AtanDown := by
  have hBridge1 : q11EdgeS005G038082P08AtanRatio = N3.frac (77717363531425000000000) (1288719375529420277943889) := by simp only [q11EdgeS005G038082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1288719375529420277943889 : Nat) := by decide +kernel
  have hInt3 : (66307022696 : Int) * 1288719375529420277943889 ≤ (77717363531425000000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (77717363531425000000000 : Int) * 1099511627776 < ((66307022696 : Int)+1) * 1288719375529420277943889 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G038082P08AtanRatio) = N3.frac (66307022696) 1099511627776 := root129_rdn_cert (66307022696 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G038082P08AtanDown = N3.frac (8288377837) (137438953472) := by simp only [q11EdgeS005G038082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (66307022696 : Int) * 137438953472 = (8288377837 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G038082P08AtanRatio) = q11EdgeS005G038082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G038082P08AtanUp_exact : rup q11EdgeS005G038082P08AtanRatio = q11EdgeS005G038082P08AtanUp := by
  have hBridge1 : q11EdgeS005G038082P08AtanRatio = N3.frac (77717363531425000000000) (1288719375529420277943889) := by simp only [q11EdgeS005G038082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1288719375529420277943889 : Nat) := by decide +kernel
  have hInt3 : ((66307022697 : Int)-1) * 1288719375529420277943889 < (77717363531425000000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (77717363531425000000000 : Int) * 1099511627776 ≤ (66307022697 : Int) * 1288719375529420277943889 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G038082P08AtanRatio) = N3.frac (66307022697) 1099511627776 := root129_rup_cert (66307022697 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G038082P08AtanUp = N3.frac (66307022697) (1099511627776) := by simp only [q11EdgeS005G038082P08AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (66307022697 : Int) * 1099511627776 = (66307022697 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G038082P08AtanRatio) = q11EdgeS005G038082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G038082P08AtanH0 : Rat := ((8322925012740146639379921002802753019405469204855808149603308602570949027885067913539266374136319882906778617115757 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS005G038082P08AtanH1 : Rat := ((146728494069329704555759380188600858378575797001912411566751792317854284001217882067031884187 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS005G038082P08AtanH2 : Rat := ((4658711547461895212107182612154317176630520220923958242419133438378397 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS005G038082P08AtanH3 : Rat := ((35224758387078574184722487243104418059580872495 : Rat) / (693 * 2 ^ 148))
def q11EdgeS005G038082P08AtanH4 : Rat := ((207165850381744534215503 : Rat) / (99 * 2 ^ 74))
def q11EdgeS005G038082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G038082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G038082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G038082P08AtanP1 : Rat := ((68697207168872798569 : Rat) / (1 * 2 ^ 74))
def q11EdgeS005G038082P08AtanP2 : Rat := ((4719306272803028228445815662526048447761 : Rat) / (1 * 2 ^ 148))
def q11EdgeS005G038082P08AtanP3 : Rat := ((324203160716110558028869435887945237416532764761278472054009 : Rat) / (1 * 2 ^ 222))
def q11EdgeS005G038082P08AtanP4 : Rat := ((22271851696518010294839627672310856712973332296632872313258012234955757545913121 : Rat) / (1 * 2 ^ 296))
def q11EdgeS005G038082P08AtanP5 : Rat := ((1530014010030108857757455805208787836023578238703340826306439714014005680252426822030835251807123849 : Rat) / (1 * 2 ^ 370))
def q11EdgeS005G038082P08AtanP6 : Rat := ((105107689418316212157460016004997283441337140366365946175485609574842359207705925331494345466517164114638561991412972081 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS005G038082P08AtanH6_exact : hsum (-q11EdgeS005G038082P08AtanDown ^ 2) 6 0 = q11EdgeS005G038082P08AtanH6 := by
  have hBridge1 : q11EdgeS005G038082P08AtanDown = N3.frac (8288377837) (137438953472) := by simp only [q11EdgeS005G038082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8288377837 : Int) * (8288377837 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (68697207168872798569 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G038082P08AtanDown * q11EdgeS005G038082P08AtanDown) = N3.frac (68697207168872798569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P08AtanDown ^ 2) = (q11EdgeS005G038082P08AtanDown * q11EdgeS005G038082P08AtanDown) := pow_two q11EdgeS005G038082P08AtanDown
  have hBridge8 : (q11EdgeS005G038082P08AtanDown ^ 2) = N3.frac (68697207168872798569) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082P08AtanDown ^ 2)) = N3.frac (-68697207168872798569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (68697207168872798569) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082P08AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G038082P08AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G038082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G038082P08AtanH5_exact : hsum (-q11EdgeS005G038082P08AtanDown ^ 2) 5 1 = q11EdgeS005G038082P08AtanH5 := by
  have hBridge1 : q11EdgeS005G038082P08AtanDown = N3.frac (8288377837) (137438953472) := by simp only [q11EdgeS005G038082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8288377837 : Int) * (8288377837 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (68697207168872798569 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G038082P08AtanDown * q11EdgeS005G038082P08AtanDown) = N3.frac (68697207168872798569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P08AtanDown ^ 2) = (q11EdgeS005G038082P08AtanDown * q11EdgeS005G038082P08AtanDown) := pow_two q11EdgeS005G038082P08AtanDown
  have hBridge8 : (q11EdgeS005G038082P08AtanDown ^ 2) = N3.frac (68697207168872798569) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082P08AtanDown ^ 2)) = N3.frac (-68697207168872798569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (68697207168872798569) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082P08AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G038082P08AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G038082P08AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G038082P08AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-68697207168872798569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G038082P08AtanDown ^ 2)) * q11EdgeS005G038082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G038082P08AtanDown ^ 2)) * q11EdgeS005G038082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G038082P08AtanDown ^ 2)) * q11EdgeS005G038082P08AtanH6)) = q11EdgeS005G038082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G038082P08AtanDown ^ 2) 5 0 q11EdgeS005G038082P08AtanH6 q11EdgeS005G038082P08AtanH5 q11EdgeS005G038082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_fbabb9f39acf2c27 : q11EdgeS005G038082P08AtanH4 = N3.frac (207165850381744534215503) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS005G038082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P08AtanH4_exact : hsum (-q11EdgeS005G038082P08AtanDown ^ 2) 4 2 = q11EdgeS005G038082P08AtanH4 := by
  have hBridge1 : q11EdgeS005G038082P08AtanDown = N3.frac (8288377837) (137438953472) := by simp only [q11EdgeS005G038082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8288377837 : Int) * (8288377837 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (68697207168872798569 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G038082P08AtanDown * q11EdgeS005G038082P08AtanDown) = N3.frac (68697207168872798569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P08AtanDown ^ 2) = (q11EdgeS005G038082P08AtanDown * q11EdgeS005G038082P08AtanDown) := pow_two q11EdgeS005G038082P08AtanDown
  have hBridge8 : (q11EdgeS005G038082P08AtanDown ^ 2) = N3.frac (68697207168872798569) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082P08AtanDown ^ 2)) = N3.frac (-68697207168872798569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (68697207168872798569) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082P08AtanH4 = N3.frac (207165850381744534215503) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_fbabb9f39acf2c27
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G038082P08AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G038082P08AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-68697207168872798569 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-68697207168872798569 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G038082P08AtanDown ^ 2)) * q11EdgeS005G038082P08AtanH5) = N3.frac (-68697207168872798569) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-68697207168872798569 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207165850381744534215503 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G038082P08AtanDown ^ 2)) * q11EdgeS005G038082P08AtanH5)) = N3.frac (207165850381744534215503) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207165850381744534215503 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207165850381744534215503 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G038082P08AtanDown ^ 2)) * q11EdgeS005G038082P08AtanH5)) = q11EdgeS005G038082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G038082P08AtanDown ^ 2) 4 1 q11EdgeS005G038082P08AtanH5 q11EdgeS005G038082P08AtanH4 q11EdgeS005G038082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5b06ce80696f14e3 : q11EdgeS005G038082P08AtanH3 = N3.frac (35224758387078574184722487243104418059580872495) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS005G038082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P08AtanH3_exact : hsum (-q11EdgeS005G038082P08AtanDown ^ 2) 3 3 = q11EdgeS005G038082P08AtanH3 := by
  have hBridge1 : q11EdgeS005G038082P08AtanDown = N3.frac (8288377837) (137438953472) := by simp only [q11EdgeS005G038082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8288377837 : Int) * (8288377837 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (68697207168872798569 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G038082P08AtanDown * q11EdgeS005G038082P08AtanDown) = N3.frac (68697207168872798569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P08AtanDown ^ 2) = (q11EdgeS005G038082P08AtanDown * q11EdgeS005G038082P08AtanDown) := pow_two q11EdgeS005G038082P08AtanDown
  have hBridge8 : (q11EdgeS005G038082P08AtanDown ^ 2) = N3.frac (68697207168872798569) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082P08AtanDown ^ 2)) = N3.frac (-68697207168872798569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (68697207168872798569) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082P08AtanH3 = N3.frac (35224758387078574184722487243104418059580872495) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_5b06ce80696f14e3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G038082P08AtanH4 = N3.frac (207165850381744534215503) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_fbabb9f39acf2c27
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-68697207168872798569 : Int) * (207165850381744534215503 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-14231715341990410210012928681512366556015207 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G038082P08AtanDown ^ 2)) * q11EdgeS005G038082P08AtanH4) = N3.frac (-14231715341990410210012928681512366556015207) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-14231715341990410210012928681512366556015207 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35224758387078574184722487243104418059580872495 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G038082P08AtanDown ^ 2)) * q11EdgeS005G038082P08AtanH4)) = N3.frac (35224758387078574184722487243104418059580872495) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35224758387078574184722487243104418059580872495 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35224758387078574184722487243104418059580872495 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G038082P08AtanDown ^ 2)) * q11EdgeS005G038082P08AtanH4)) = q11EdgeS005G038082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G038082P08AtanDown ^ 2) 3 2 q11EdgeS005G038082P08AtanH4 q11EdgeS005G038082P08AtanH3 q11EdgeS005G038082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7717a156d1bcb9eb : q11EdgeS005G038082P08AtanH2 = N3.frac (4658711547461895212107182612154317176630520220923958242419133438378397) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS005G038082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P08AtanH2_exact : hsum (-q11EdgeS005G038082P08AtanDown ^ 2) 2 4 = q11EdgeS005G038082P08AtanH2 := by
  have hBridge1 : q11EdgeS005G038082P08AtanDown = N3.frac (8288377837) (137438953472) := by simp only [q11EdgeS005G038082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8288377837 : Int) * (8288377837 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (68697207168872798569 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G038082P08AtanDown * q11EdgeS005G038082P08AtanDown) = N3.frac (68697207168872798569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P08AtanDown ^ 2) = (q11EdgeS005G038082P08AtanDown * q11EdgeS005G038082P08AtanDown) := pow_two q11EdgeS005G038082P08AtanDown
  have hBridge8 : (q11EdgeS005G038082P08AtanDown ^ 2) = N3.frac (68697207168872798569) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082P08AtanDown ^ 2)) = N3.frac (-68697207168872798569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (68697207168872798569) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082P08AtanH2 = N3.frac (4658711547461895212107182612154317176630520220923958242419133438378397) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_7717a156d1bcb9eb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G038082P08AtanH3 = N3.frac (35224758387078574184722487243104418059580872495) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_5b06ce80696f14e3
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-68697207168872798569 : Int) * (35224758387078574184722487243104418059580872495 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-2419842524390626463775550334366767515423010056239187986413407459655 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G038082P08AtanDown ^ 2)) * q11EdgeS005G038082P08AtanH3) = N3.frac (-2419842524390626463775550334366767515423010056239187986413407459655) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-2419842524390626463775550334366767515423010056239187986413407459655 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4658711547461895212107182612154317176630520220923958242419133438378397 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G038082P08AtanDown ^ 2)) * q11EdgeS005G038082P08AtanH3)) = N3.frac (4658711547461895212107182612154317176630520220923958242419133438378397) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4658711547461895212107182612154317176630520220923958242419133438378397 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4658711547461895212107182612154317176630520220923958242419133438378397 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G038082P08AtanDown ^ 2)) * q11EdgeS005G038082P08AtanH3)) = q11EdgeS005G038082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G038082P08AtanDown ^ 2) 2 3 q11EdgeS005G038082P08AtanH3 q11EdgeS005G038082P08AtanH2 q11EdgeS005G038082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2f7399a5b9387619 : q11EdgeS005G038082P08AtanH1 = N3.frac (146728494069329704555759380188600858378575797001912411566751792317854284001217882067031884187) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS005G038082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P08AtanH1_exact : hsum (-q11EdgeS005G038082P08AtanDown ^ 2) 1 5 = q11EdgeS005G038082P08AtanH1 := by
  have hBridge1 : q11EdgeS005G038082P08AtanDown = N3.frac (8288377837) (137438953472) := by simp only [q11EdgeS005G038082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8288377837 : Int) * (8288377837 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (68697207168872798569 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G038082P08AtanDown * q11EdgeS005G038082P08AtanDown) = N3.frac (68697207168872798569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P08AtanDown ^ 2) = (q11EdgeS005G038082P08AtanDown * q11EdgeS005G038082P08AtanDown) := pow_two q11EdgeS005G038082P08AtanDown
  have hBridge8 : (q11EdgeS005G038082P08AtanDown ^ 2) = N3.frac (68697207168872798569) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082P08AtanDown ^ 2)) = N3.frac (-68697207168872798569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (68697207168872798569) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082P08AtanH1 = N3.frac (146728494069329704555759380188600858378575797001912411566751792317854284001217882067031884187) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_2f7399a5b9387619
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G038082P08AtanH2 = N3.frac (4658711547461895212107182612154317176630520220923958242419133438378397) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_7717a156d1bcb9eb
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-68697207168872798569 : Int) * (4658711547461895212107182612154317176630520220923958242419133438378397 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-320040472316009796744042943451127622327077665847361526044596369915116075447986410582113893 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G038082P08AtanDown ^ 2)) * q11EdgeS005G038082P08AtanH2) = N3.frac (-320040472316009796744042943451127622327077665847361526044596369915116075447986410582113893) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-320040472316009796744042943451127622327077665847361526044596369915116075447986410582113893 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (146728494069329704555759380188600858378575797001912411566751792317854284001217882067031884187 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G038082P08AtanDown ^ 2)) * q11EdgeS005G038082P08AtanH2)) = N3.frac (146728494069329704555759380188600858378575797001912411566751792317854284001217882067031884187) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (146728494069329704555759380188600858378575797001912411566751792317854284001217882067031884187 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (146728494069329704555759380188600858378575797001912411566751792317854284001217882067031884187 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G038082P08AtanDown ^ 2)) * q11EdgeS005G038082P08AtanH2)) = q11EdgeS005G038082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G038082P08AtanDown ^ 2) 1 4 q11EdgeS005G038082P08AtanH2 q11EdgeS005G038082P08AtanH1 q11EdgeS005G038082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_bc18b54eedd5555b : q11EdgeS005G038082P08AtanH0 = N3.frac (8322925012740146639379921002802753019405469204855808149603308602570949027885067913539266374136319882906778617115757) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS005G038082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P08AtanH0_exact : hsum (-q11EdgeS005G038082P08AtanDown ^ 2) 0 6 = q11EdgeS005G038082P08AtanH0 := by
  have hBridge1 : q11EdgeS005G038082P08AtanDown = N3.frac (8288377837) (137438953472) := by simp only [q11EdgeS005G038082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8288377837 : Int) * (8288377837 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (68697207168872798569 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G038082P08AtanDown * q11EdgeS005G038082P08AtanDown) = N3.frac (68697207168872798569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P08AtanDown ^ 2) = (q11EdgeS005G038082P08AtanDown * q11EdgeS005G038082P08AtanDown) := pow_two q11EdgeS005G038082P08AtanDown
  have hBridge8 : (q11EdgeS005G038082P08AtanDown ^ 2) = N3.frac (68697207168872798569) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082P08AtanDown ^ 2)) = N3.frac (-68697207168872798569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (68697207168872798569) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082P08AtanH0 = N3.frac (8322925012740146639379921002802753019405469204855808149603308602570949027885067913539266374136319882906778617115757) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_bc18b54eedd5555b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G038082P08AtanH1 = N3.frac (146728494069329704555759380188600858378575797001912411566751792317854284001217882067031884187) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_2f7399a5b9387619
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-68697207168872798569 : Int) * (146728494069329704555759380188600858378575797001912411566751792317854284001217882067031884187 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-10079837754657466488418471501301047647832587878736082845472930980773746665581181220891863972581038443011787328403 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G038082P08AtanDown ^ 2)) * q11EdgeS005G038082P08AtanH1) = N3.frac (-10079837754657466488418471501301047647832587878736082845472930980773746665581181220891863972581038443011787328403) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-10079837754657466488418471501301047647832587878736082845472930980773746665581181220891863972581038443011787328403 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8322925012740146639379921002802753019405469204855808149603308602570949027885067913539266374136319882906778617115757 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G038082P08AtanDown ^ 2)) * q11EdgeS005G038082P08AtanH1)) = N3.frac (8322925012740146639379921002802753019405469204855808149603308602570949027885067913539266374136319882906778617115757) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8322925012740146639379921002802753019405469204855808149603308602570949027885067913539266374136319882906778617115757 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8322925012740146639379921002802753019405469204855808149603308602570949027885067913539266374136319882906778617115757 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G038082P08AtanDown ^ 2)) * q11EdgeS005G038082P08AtanH1)) = q11EdgeS005G038082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G038082P08AtanDown ^ 2) 0 5 q11EdgeS005G038082P08AtanH1 q11EdgeS005G038082P08AtanH0 q11EdgeS005G038082P08AtanH1_exact hBridge33
theorem q11EdgeS005G038082P08AtanP0_exact : (q11EdgeS005G038082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G038082P08AtanP0 := by
  have hBridge1 : q11EdgeS005G038082P08AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G038082P08AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G038082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_df81dec7498e91ec : q11EdgeS005G038082P08AtanP1 = N3.frac (68697207168872798569) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS005G038082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P08AtanP1_exact : (q11EdgeS005G038082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G038082P08AtanP1 := by
  have hBridge1 : q11EdgeS005G038082P08AtanP1 = N3.frac (68697207168872798569) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_df81dec7498e91ec
  have hBridge2 : q11EdgeS005G038082P08AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G038082P08AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082P08AtanDown = N3.frac (8288377837) (137438953472) := by simp only [q11EdgeS005G038082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8288377837 : Int) * (8288377837 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (68697207168872798569 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G038082P08AtanDown * q11EdgeS005G038082P08AtanDown) = N3.frac (68697207168872798569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P08AtanDown ^ 2) = (q11EdgeS005G038082P08AtanDown * q11EdgeS005G038082P08AtanDown) := pow_two q11EdgeS005G038082P08AtanDown
  have hBridge10 : (q11EdgeS005G038082P08AtanDown ^ 2) = N3.frac (68697207168872798569) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (68697207168872798569 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (68697207168872798569 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G038082P08AtanP0 * (q11EdgeS005G038082P08AtanDown ^ 2)) = N3.frac (68697207168872798569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (68697207168872798569 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (68697207168872798569 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G038082P08AtanP0 * (q11EdgeS005G038082P08AtanDown ^ 2)) = q11EdgeS005G038082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P08AtanDown ^ 2) 0 q11EdgeS005G038082P08AtanP0 q11EdgeS005G038082P08AtanP1 q11EdgeS005G038082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1d07ceadf09af878 : q11EdgeS005G038082P08AtanP2 = N3.frac (4719306272803028228445815662526048447761) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS005G038082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P08AtanP2_exact : (q11EdgeS005G038082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G038082P08AtanP2 := by
  have hBridge1 : q11EdgeS005G038082P08AtanP2 = N3.frac (4719306272803028228445815662526048447761) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_1d07ceadf09af878
  have hBridge2 : q11EdgeS005G038082P08AtanP1 = N3.frac (68697207168872798569) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_df81dec7498e91ec
  have hBridge3 : q11EdgeS005G038082P08AtanDown = N3.frac (8288377837) (137438953472) := by simp only [q11EdgeS005G038082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8288377837 : Int) * (8288377837 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (68697207168872798569 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G038082P08AtanDown * q11EdgeS005G038082P08AtanDown) = N3.frac (68697207168872798569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P08AtanDown ^ 2) = (q11EdgeS005G038082P08AtanDown * q11EdgeS005G038082P08AtanDown) := pow_two q11EdgeS005G038082P08AtanDown
  have hBridge10 : (q11EdgeS005G038082P08AtanDown ^ 2) = N3.frac (68697207168872798569) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (68697207168872798569 : Int) * (68697207168872798569 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (4719306272803028228445815662526048447761 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G038082P08AtanP1 * (q11EdgeS005G038082P08AtanDown ^ 2)) = N3.frac (4719306272803028228445815662526048447761) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4719306272803028228445815662526048447761 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (4719306272803028228445815662526048447761 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G038082P08AtanP1 * (q11EdgeS005G038082P08AtanDown ^ 2)) = q11EdgeS005G038082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P08AtanDown ^ 2) 1 q11EdgeS005G038082P08AtanP1 q11EdgeS005G038082P08AtanP2 q11EdgeS005G038082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_06f40a943d88a6af : q11EdgeS005G038082P08AtanP3 = N3.frac (324203160716110558028869435887945237416532764761278472054009) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS005G038082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P08AtanP3_exact : (q11EdgeS005G038082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G038082P08AtanP3 := by
  have hBridge1 : q11EdgeS005G038082P08AtanP3 = N3.frac (324203160716110558028869435887945237416532764761278472054009) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_06f40a943d88a6af
  have hBridge2 : q11EdgeS005G038082P08AtanP2 = N3.frac (4719306272803028228445815662526048447761) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_1d07ceadf09af878
  have hBridge3 : q11EdgeS005G038082P08AtanDown = N3.frac (8288377837) (137438953472) := by simp only [q11EdgeS005G038082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8288377837 : Int) * (8288377837 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (68697207168872798569 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G038082P08AtanDown * q11EdgeS005G038082P08AtanDown) = N3.frac (68697207168872798569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P08AtanDown ^ 2) = (q11EdgeS005G038082P08AtanDown * q11EdgeS005G038082P08AtanDown) := pow_two q11EdgeS005G038082P08AtanDown
  have hBridge10 : (q11EdgeS005G038082P08AtanDown ^ 2) = N3.frac (68697207168872798569) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4719306272803028228445815662526048447761 : Int) * (68697207168872798569 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (324203160716110558028869435887945237416532764761278472054009 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G038082P08AtanP2 * (q11EdgeS005G038082P08AtanDown ^ 2)) = N3.frac (324203160716110558028869435887945237416532764761278472054009) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (324203160716110558028869435887945237416532764761278472054009 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (324203160716110558028869435887945237416532764761278472054009 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G038082P08AtanP2 * (q11EdgeS005G038082P08AtanDown ^ 2)) = q11EdgeS005G038082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P08AtanDown ^ 2) 2 q11EdgeS005G038082P08AtanP2 q11EdgeS005G038082P08AtanP3 q11EdgeS005G038082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_eea5a4f53cbc11fe : q11EdgeS005G038082P08AtanP4 = N3.frac (22271851696518010294839627672310856712973332296632872313258012234955757545913121) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS005G038082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P08AtanP4_exact : (q11EdgeS005G038082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G038082P08AtanP4 := by
  have hBridge1 : q11EdgeS005G038082P08AtanP4 = N3.frac (22271851696518010294839627672310856712973332296632872313258012234955757545913121) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_eea5a4f53cbc11fe
  have hBridge2 : q11EdgeS005G038082P08AtanP3 = N3.frac (324203160716110558028869435887945237416532764761278472054009) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_06f40a943d88a6af
  have hBridge3 : q11EdgeS005G038082P08AtanDown = N3.frac (8288377837) (137438953472) := by simp only [q11EdgeS005G038082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8288377837 : Int) * (8288377837 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (68697207168872798569 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G038082P08AtanDown * q11EdgeS005G038082P08AtanDown) = N3.frac (68697207168872798569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P08AtanDown ^ 2) = (q11EdgeS005G038082P08AtanDown * q11EdgeS005G038082P08AtanDown) := pow_two q11EdgeS005G038082P08AtanDown
  have hBridge10 : (q11EdgeS005G038082P08AtanDown ^ 2) = N3.frac (68697207168872798569) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (324203160716110558028869435887945237416532764761278472054009 : Int) * (68697207168872798569 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (22271851696518010294839627672310856712973332296632872313258012234955757545913121 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G038082P08AtanP3 * (q11EdgeS005G038082P08AtanDown ^ 2)) = N3.frac (22271851696518010294839627672310856712973332296632872313258012234955757545913121) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22271851696518010294839627672310856712973332296632872313258012234955757545913121 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (22271851696518010294839627672310856712973332296632872313258012234955757545913121 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G038082P08AtanP3 * (q11EdgeS005G038082P08AtanDown ^ 2)) = q11EdgeS005G038082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P08AtanDown ^ 2) 3 q11EdgeS005G038082P08AtanP3 q11EdgeS005G038082P08AtanP4 q11EdgeS005G038082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f4846ddf082557f6 : q11EdgeS005G038082P08AtanP5 = N3.frac (1530014010030108857757455805208787836023578238703340826306439714014005680252426822030835251807123849) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS005G038082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P08AtanP5_exact : (q11EdgeS005G038082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G038082P08AtanP5 := by
  have hBridge1 : q11EdgeS005G038082P08AtanP5 = N3.frac (1530014010030108857757455805208787836023578238703340826306439714014005680252426822030835251807123849) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_f4846ddf082557f6
  have hBridge2 : q11EdgeS005G038082P08AtanP4 = N3.frac (22271851696518010294839627672310856712973332296632872313258012234955757545913121) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_eea5a4f53cbc11fe
  have hBridge3 : q11EdgeS005G038082P08AtanDown = N3.frac (8288377837) (137438953472) := by simp only [q11EdgeS005G038082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8288377837 : Int) * (8288377837 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (68697207168872798569 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G038082P08AtanDown * q11EdgeS005G038082P08AtanDown) = N3.frac (68697207168872798569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P08AtanDown ^ 2) = (q11EdgeS005G038082P08AtanDown * q11EdgeS005G038082P08AtanDown) := pow_two q11EdgeS005G038082P08AtanDown
  have hBridge10 : (q11EdgeS005G038082P08AtanDown ^ 2) = N3.frac (68697207168872798569) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (22271851696518010294839627672310856712973332296632872313258012234955757545913121 : Int) * (68697207168872798569 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (1530014010030108857757455805208787836023578238703340826306439714014005680252426822030835251807123849 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G038082P08AtanP4 * (q11EdgeS005G038082P08AtanDown ^ 2)) = N3.frac (1530014010030108857757455805208787836023578238703340826306439714014005680252426822030835251807123849) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1530014010030108857757455805208787836023578238703340826306439714014005680252426822030835251807123849 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (1530014010030108857757455805208787836023578238703340826306439714014005680252426822030835251807123849 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G038082P08AtanP4 * (q11EdgeS005G038082P08AtanDown ^ 2)) = q11EdgeS005G038082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P08AtanDown ^ 2) 4 q11EdgeS005G038082P08AtanP4 q11EdgeS005G038082P08AtanP5 q11EdgeS005G038082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_85f0d79e4ad610c3 : q11EdgeS005G038082P08AtanP6 = N3.frac (105107689418316212157460016004997283441337140366365946175485609574842359207705925331494345466517164114638561991412972081) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS005G038082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P08AtanP6_exact : (q11EdgeS005G038082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G038082P08AtanP6 := by
  have hBridge1 : q11EdgeS005G038082P08AtanP6 = N3.frac (105107689418316212157460016004997283441337140366365946175485609574842359207705925331494345466517164114638561991412972081) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_85f0d79e4ad610c3
  have hBridge2 : q11EdgeS005G038082P08AtanP5 = N3.frac (1530014010030108857757455805208787836023578238703340826306439714014005680252426822030835251807123849) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_f4846ddf082557f6
  have hBridge3 : q11EdgeS005G038082P08AtanDown = N3.frac (8288377837) (137438953472) := by simp only [q11EdgeS005G038082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8288377837 : Int) * (8288377837 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (68697207168872798569 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G038082P08AtanDown * q11EdgeS005G038082P08AtanDown) = N3.frac (68697207168872798569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P08AtanDown ^ 2) = (q11EdgeS005G038082P08AtanDown * q11EdgeS005G038082P08AtanDown) := pow_two q11EdgeS005G038082P08AtanDown
  have hBridge10 : (q11EdgeS005G038082P08AtanDown ^ 2) = N3.frac (68697207168872798569) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1530014010030108857757455805208787836023578238703340826306439714014005680252426822030835251807123849 : Int) * (68697207168872798569 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (105107689418316212157460016004997283441337140366365946175485609574842359207705925331494345466517164114638561991412972081 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G038082P08AtanP5 * (q11EdgeS005G038082P08AtanDown ^ 2)) = N3.frac (105107689418316212157460016004997283441337140366365946175485609574842359207705925331494345466517164114638561991412972081) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (105107689418316212157460016004997283441337140366365946175485609574842359207705925331494345466517164114638561991412972081 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (105107689418316212157460016004997283441337140366365946175485609574842359207705925331494345466517164114638561991412972081 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G038082P08AtanP5 * (q11EdgeS005G038082P08AtanDown ^ 2)) = q11EdgeS005G038082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P08AtanDown ^ 2) 5 q11EdgeS005G038082P08AtanP5 q11EdgeS005G038082P08AtanP6 q11EdgeS005G038082P08AtanP5_exact hBridge19
def q11EdgeS005G038082P08AtanSeries : QI := ⟨((16939810744257554397915844086415908791571057980846969371816757461219500707890737906508754538488073118910854789357072257249689616082767071065163627323 : Rat) / (45045 * 2 ^ 481)), ((16939810744513345203388675826419111085946042727079203784998157284833569608577115899765579946147567462981533465008905477909447185198289513197578290373 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS005G038082P08AtanShifted : QI := ⟨((16939810744257554397915844086415908791571057980846969371816757461219500707890737906508754538488073118910854789357072257249689616082767071065163627323 : Rat) / (45045 * 2 ^ 481)), ((16939810744513345203388675826419111085946042727079203784998157284833569608577115899765579946147567462981533465008905477909447185198289513197578290373 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS005G038082P08AtanPositive : QI := ⟨((8102957155242095052735219513377973695469912828776591194940873151796962665645163272901473213940082411312145488142994214609647457428366765881062957963261215534106639 : Rat) / (859165191650390625 * 2 ^ 481)), ((8102957155246973875193086627912219014741016215052694523180425761373712565615997723541580828598645219685670546122135129127406811261358557709517341883830357076850673 : Rat) / (859165191650390625 * 2 ^ 481))⟩
def q11EdgeS005G038082P08AtanValue : QI := ⟨((-1660882010329 : Rat) / 1099511627776), ((-1660882010327 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_64fa640dc2aef0a3 : q11EdgeS005G038082P08AtanSeries.lo = N3.frac (16939810744257554397915844086415908791571057980846969371816757461219500707890737906508754538488073118910854789357072257249689616082767071065163627323) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G038082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0921f2e637904726 : q11EdgeS005G038082P08AtanSeries.hi = N3.frac (16939810744513345203388675826419111085946042727079203784998157284833569608577115899765579946147567462981533465008905477909447185198289513197578290373) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G038082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P08AtanSeries_exact : atser q11EdgeS005G038082P08AtanRatio = q11EdgeS005G038082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G038082P08AtanRatio q11EdgeS005G038082P08AtanDown q11EdgeS005G038082P08AtanUp q11EdgeS005G038082P08AtanH0 q11EdgeS005G038082P08AtanP6 q11EdgeS005G038082P08AtanSeries
    q11EdgeS005G038082P08AtanDown_exact q11EdgeS005G038082P08AtanUp_exact q11EdgeS005G038082P08AtanH0_exact q11EdgeS005G038082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082P08AtanDown = N3.frac (8288377837) (137438953472) := by simp only [q11EdgeS005G038082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G038082P08AtanUp = N3.frac (66307022697) (1099511627776) := by simp only [q11EdgeS005G038082P08AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G038082P08AtanH0 = N3.frac (8322925012740146639379921002802753019405469204855808149603308602570949027885067913539266374136319882906778617115757) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_bc18b54eedd5555b
  have hBridge7 : q11EdgeS005G038082P08AtanP6 = N3.frac (105107689418316212157460016004997283441337140366365946175485609574842359207705925331494345466517164114638561991412972081) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_85f0d79e4ad610c3
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (137438953472 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 137438953472 ≤ (8288377837 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G038082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (8288377837 : Int) * (8322925012740146639379921002802753019405469204855808149603308602570949027885067913539266374136319882906778617115757 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (68983547214608374045966568662441153008625121874112893047896043363420495142779291877818687644630823734226979027167749182277609 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G038082P08AtanDown * q11EdgeS005G038082P08AtanH0) = N3.frac (68983547214608374045966568662441153008625121874112893047896043363420495142779291877818687644630823734226979027167749182277609) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (8288377837 : Int) * (105107689418316212157460016004997283441337140366365946175485609574842359207705925331494345466517164114638561991412972081 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (871172243473051514703681550869484765320385843857545568512429839112558402825942671131134611055502288627861984475177862110460168797 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G038082P08AtanDown * q11EdgeS005G038082P08AtanP6) = N3.frac (871172243473051514703681550869484765320385843857545568512429839112558402825942671131134611055502288627861984475177862110460168797) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (871172243473051514703681550869484765320385843857545568512429839112558402825942671131134611055502288627861984475177862110460168797 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (871172243473051514703681550869484765320385843857545568512429839112558402825942671131134611055502288627861984475177862110460168797 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G038082P08AtanDown * q11EdgeS005G038082P08AtanP6) / (13 : Rat)) = N3.frac (871172243473051514703681550869484765320385843857545568512429839112558402825942671131134611055502288627861984475177862110460168797) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((68983547214608374045966568662441153008625121874112893047896043363420495142779291877818687644630823734226979027167749182277609 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (871172243473051514703681550869484765320385843857545568512429839112558402825942671131134611055502288627861984475177862110460168797 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (16939810744257554397915844086415908791571057980846969371816757461219500707890737906508754538488073118910854789357072257249689616082767071065163627323 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G038082P08AtanDown * q11EdgeS005G038082P08AtanH0) - ((q11EdgeS005G038082P08AtanDown * q11EdgeS005G038082P08AtanP6) / (13 : Rat))) = N3.frac (16939810744257554397915844086415908791571057980846969371816757461219500707890737906508754538488073118910854789357072257249689616082767071065163627323) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((68983547214608374045966568662441153008625121874112893047896043363420495142779291877818687644630823734226979027167749182277609 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (871172243473051514703681550869484765320385843857545568512429839112558402825942671131134611055502288627861984475177862110460168797 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (16939810744257560435139491354662905688084205506376393042090655394010290499029522956538486122270784057673709403987932448333242029065351496554133390533 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G038082P08AtanDown * q11EdgeS005G038082P08AtanH0) + ((q11EdgeS005G038082P08AtanDown * q11EdgeS005G038082P08AtanP6) / (13 : Rat))) = N3.frac (16939810744257560435139491354662905688084205506376393042090655394010290499029522956538486122270784057673709403987932448333242029065351496554133390533) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((66307022697 : Int) * 137438953472 - (8288377837 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := by decide +kernel
  have hBridge43 : (q11EdgeS005G038082P08AtanUp - q11EdgeS005G038082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((16939810744257560435139491354662905688084205506376393042090655394010290499029522956538486122270784057673709403987932448333242029065351496554133390533 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (16939810744513345203388675826419111085946042727079203784998157284833569608577115899765579946147567462981533465008905477909447185198289513197578290373 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G038082P08AtanDown * q11EdgeS005G038082P08AtanH0) + ((q11EdgeS005G038082P08AtanDown * q11EdgeS005G038082P08AtanP6) / (13 : Rat))) + (q11EdgeS005G038082P08AtanUp - q11EdgeS005G038082P08AtanDown)) = N3.frac (16939810744513345203388675826419111085946042727079203784998157284833569608577115899765579946147567462981533465008905477909447185198289513197578290373) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G038082P08AtanSeries.lo = N3.frac (16939810744257554397915844086415908791571057980846969371816757461219500707890737906508754538488073118910854789357072257249689616082767071065163627323) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_64fa640dc2aef0a3
  have hBridge52 : q11EdgeS005G038082P08AtanSeries.hi = N3.frac (16939810744513345203388675826419111085946042727079203784998157284833569608577115899765579946147567462981533465008905477909447185198289513197578290373) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_0921f2e637904726
  have hInt53 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (16939810744257554397915844086415908791571057980846969371816757461219500707890737906508754538488073118910854789357072257249689616082767071065163627323 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (16939810744257554397915844086415908791571057980846969371816757461219500707890737906508754538488073118910854789357072257249689616082767071065163627323 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G038082P08AtanDown * q11EdgeS005G038082P08AtanH0) - ((q11EdgeS005G038082P08AtanDown * q11EdgeS005G038082P08AtanP6) / (13 : Rat))) = q11EdgeS005G038082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (16939810744513345203388675826419111085946042727079203784998157284833569608577115899765579946147567462981533465008905477909447185198289513197578290373 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (16939810744513345203388675826419111085946042727079203784998157284833569608577115899765579946147567462981533465008905477909447185198289513197578290373 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G038082P08AtanDown * q11EdgeS005G038082P08AtanH0) + ((q11EdgeS005G038082P08AtanDown * q11EdgeS005G038082P08AtanP6) / (13 : Rat))) + (q11EdgeS005G038082P08AtanUp - q11EdgeS005G038082P08AtanDown)) = q11EdgeS005G038082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_2d884aeaf61a6e39 : q11EdgeS005G038082P08AtanShifted.lo = N3.frac (16939810744257554397915844086415908791571057980846969371816757461219500707890737906508754538488073118910854789357072257249689616082767071065163627323) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G038082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e042b62cb91543b4 : q11EdgeS005G038082P08AtanShifted.hi = N3.frac (16939810744513345203388675826419111085946042727079203784998157284833569608577115899765579946147567462981533465008905477909447185198289513197578290373) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G038082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P08AtanShifted_exact : atanS q11EdgeS005G038082P08AtanReduced = q11EdgeS005G038082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G038082P08AtanReduced q11EdgeS005G038082P08AtanRatio q11EdgeS005G038082P08AtanIndex q11EdgeS005G038082P08AtanSeries q11EdgeS005G038082P08AtanShifted
    q11EdgeS005G038082P08AtanIndex_exact q11EdgeS005G038082P08AtanRatio_exact q11EdgeS005G038082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082P08AtanSeries.lo = N3.frac (16939810744257554397915844086415908791571057980846969371816757461219500707890737906508754538488073118910854789357072257249689616082767071065163627323) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_64fa640dc2aef0a3
  have hBridge5 : q11EdgeS005G038082P08AtanSeries.hi = N3.frac (16939810744513345203388675826419111085946042727079203784998157284833569608577115899765579946147567462981533465008905477909447185198289513197578290373) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_0921f2e637904726
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (16939810744257554397915844086415908791571057980846969371816757461219500707890737906508754538488073118910854789357072257249689616082767071065163627323 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (16939810744257554397915844086415908791571057980846969371816757461219500707890737906508754538488073118910854789357072257249689616082767071065163627323 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS005G038082P08AtanSeries.lo) = N3.frac (16939810744257554397915844086415908791571057980846969371816757461219500707890737906508754538488073118910854789357072257249689616082767071065163627323) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (16939810744513345203388675826419111085946042727079203784998157284833569608577115899765579946147567462981533465008905477909447185198289513197578290373 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (16939810744513345203388675826419111085946042727079203784998157284833569608577115899765579946147567462981533465008905477909447185198289513197578290373 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS005G038082P08AtanSeries.hi) = N3.frac (16939810744513345203388675826419111085946042727079203784998157284833569608577115899765579946147567462981533465008905477909447185198289513197578290373) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS005G038082P08AtanShifted.lo = N3.frac (16939810744257554397915844086415908791571057980846969371816757461219500707890737906508754538488073118910854789357072257249689616082767071065163627323) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_2d884aeaf61a6e39
  have hBridge17 : q11EdgeS005G038082P08AtanShifted.hi = N3.frac (16939810744513345203388675826419111085946042727079203784998157284833569608577115899765579946147567462981533465008905477909447185198289513197578290373) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e042b62cb91543b4
  have hInt18 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (16939810744257554397915844086415908791571057980846969371816757461219500707890737906508754538488073118910854789357072257249689616082767071065163627323 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (16939810744257554397915844086415908791571057980846969371816757461219500707890737906508754538488073118910854789357072257249689616082767071065163627323 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS005G038082P08AtanSeries.lo) = q11EdgeS005G038082P08AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (16939810744513345203388675826419111085946042727079203784998157284833569608577115899765579946147567462981533465008905477909447185198289513197578290373 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (16939810744513345203388675826419111085946042727079203784998157284833569608577115899765579946147567462981533465008905477909447185198289513197578290373 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS005G038082P08AtanSeries.hi) = q11EdgeS005G038082P08AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS005G038082P08AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_57e9d1def3f30a02 : q11EdgeS005G038082P08AtanPositive.lo = N3.frac (8102957155242095052735219513377973695469912828776591194940873151796962665645163272901473213940082411312145488142994214609647457428366765881062957963261215534106639) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G038082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6e5e3cb33f33df16 : q11EdgeS005G038082P08AtanPositive.hi = N3.frac (8102957155246973875193086627912219014741016215052694523180425761373712565615997723541580828598645219685670546122135129127406811261358557709517341883830357076850673) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G038082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P08AtanPositive_exact : atanP q11EdgeS005G038082P08AtanMagnitude = q11EdgeS005G038082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G038082P08AtanMagnitude q11EdgeS005G038082P08AtanReduced q11EdgeS005G038082P08AtanShifted q11EdgeS005G038082P08AtanPositive
    q11EdgeS005G038082P08AtanReduced_exact q11EdgeS005G038082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082P08AtanMagnitude = N3.frac (1288719375529420277943889) (77717363531425000000000) := by simp only [q11EdgeS005G038082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (77717363531425000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 77717363531425000000000 < (1288719375529420277943889 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G038082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G038082P08AtanShifted.lo = N3.frac (16939810744257554397915844086415908791571057980846969371816757461219500707890737906508754538488073118910854789357072257249689616082767071065163627323) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_2d884aeaf61a6e39
  have hBridge24 : q11EdgeS005G038082P08AtanShifted.hi = N3.frac (16939810744513345203388675826419111085946042727079203784998157284833569608577115899765579946147567462981533465008905477909447185198289513197578290373) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e042b62cb91543b4
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (16939810744513345203388675826419111085946042727079203784998157284833569608577115899765579946147567462981533465008905477909447185198289513197578290373 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8102957155242095052735219513377973695469912828776591194940873151796962665645163272901473213940082411312145488142994214609647457428366765881062957963261215534106639 : Int) * 100000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G038082P08AtanShifted.hi) = N3.frac (8102957155242095052735219513377973695469912828776591194940873151796962665645163272901473213940082411312145488142994214609647457428366765881062957963261215534106639) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (16939810744257554397915844086415908791571057980846969371816757461219500707890737906508754538488073118910854789357072257249689616082767071065163627323 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8102957155246973875193086627912219014741016215052694523180425761373712565615997723541580828598645219685670546122135129127406811261358557709517341883830357076850673 : Int) * 200000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G038082P08AtanShifted.lo) = N3.frac (8102957155246973875193086627912219014741016215052694523180425761373712565615997723541580828598645219685670546122135129127406811261358557709517341883830357076850673) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G038082P08AtanPositive.lo = N3.frac (8102957155242095052735219513377973695469912828776591194940873151796962665645163272901473213940082411312145488142994214609647457428366765881062957963261215534106639) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_57e9d1def3f30a02
  have hBridge46 : q11EdgeS005G038082P08AtanPositive.hi = N3.frac (8102957155246973875193086627912219014741016215052694523180425761373712565615997723541580828598645219685670546122135129127406811261358557709517341883830357076850673) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6e5e3cb33f33df16
  have hInt47 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (8102957155242095052735219513377973695469912828776591194940873151796962665645163272901473213940082411312145488142994214609647457428366765881062957963261215534106639 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8102957155242095052735219513377973695469912828776591194940873151796962665645163272901473213940082411312145488142994214609647457428366765881062957963261215534106639 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G038082P08AtanShifted.hi) = q11EdgeS005G038082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (8102957155246973875193086627912219014741016215052694523180425761373712565615997723541580828598645219685670546122135129127406811261358557709517341883830357076850673 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8102957155246973875193086627912219014741016215052694523180425761373712565615997723541580828598645219685670546122135129127406811261358557709517341883830357076850673 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G038082P08AtanShifted.lo) = q11EdgeS005G038082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G038082P08AtanValue_exact : atanI q11EdgeS005G038082P08AtanArgument = q11EdgeS005G038082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G038082P08AtanArgument q11EdgeS005G038082P08AtanMagnitude q11EdgeS005G038082P08AtanPositive q11EdgeS005G038082P08AtanValue
    q11EdgeS005G038082P08AtanMagnitude_exact q11EdgeS005G038082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082P08AtanArgument = N3.frac (-1288719375529420277943889) (77717363531425000000000) := by simp only [q11EdgeS005G038082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (77717363531425000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-1288719375529420277943889 : Int) * 1 < (0 : Int) * 77717363531425000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G038082P08AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G038082P08AtanPositive.lo = N3.frac (8102957155242095052735219513377973695469912828776591194940873151796962665645163272901473213940082411312145488142994214609647457428366765881062957963261215534106639) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_57e9d1def3f30a02
  have hBridge10 : q11EdgeS005G038082P08AtanPositive.hi = N3.frac (8102957155246973875193086627912219014741016215052694523180425761373712565615997723541580828598645219685670546122135129127406811261358557709517341883830357076850673) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6e5e3cb33f33df16
  have hBridge11 : (-q11EdgeS005G038082P08AtanPositive.hi) = N3.frac (-8102957155246973875193086627912219014741016215052694523180425761373712565615997723541580828598645219685670546122135129127406811261358557709517341883830357076850673) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (8102957155246973875193086627912219014741016215052694523180425761373712565615997723541580828598645219685670546122135129127406811261358557709517341883830357076850673) (((859165191650390625 * 2 ^ 481 : Nat) : Int)))
  have hInt12 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt13 : (-1660882010329 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) ≤ (-8102957155246973875193086627912219014741016215052694523180425761373712565615997723541580828598645219685670546122135129127406811261358557709517341883830357076850673 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4830394475988484021033800149260283523104942252665406580118444097070086912843178863914333971034819331390101006884388044124937168051401039828168996588595402088906752 rfl
  have hInt14 : (-8102957155246973875193086627912219014741016215052694523180425761373712565615997723541580828598645219685670546122135129127406811261358557709517341883830357076850673 : Int) * 1099511627776 < ((-1660882010329 : Int)+1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 533800907044653112090896476107192987608467298434127473319770214389449447902683805394106749046319120792455302333589911820095106746936546064387803411404597911093247 rfl
  have hBridge15 : (rdn (-q11EdgeS005G038082P08AtanPositive.hi)) = N3.frac (-1660882010329) 1099511627776 := root129_rdn_cert (-1660882010329 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G038082P08AtanPositive.lo) = N3.frac (-8102957155242095052735219513377973695469912828776591194940873151796962665645163272901473213940082411312145488142994214609647457428366765881062957963261215534106639) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (8102957155242095052735219513377973695469912828776591194940873151796962665645163272901473213940082411312145488142994214609647457428366765881062957963261215534106639) (((859165191650390625 * 2 ^ 481 : Nat) : Int)))
  have hInt17 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((-1660882010327 : Int)-1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) < (-8102957155242095052735219513377973695469912828776591194940873151796962665645163272901473213940082411312145488142994214609647457428366765881062957963261215534106639 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4830521115234923166557402611372513096415602104607590748401118706187912300420764739654845142462180400977548673169267281342654778603878472603829702606032107141595135 rfl
  have hInt19 : (-8102957155242095052735219513377973695469912828776591194940873151796962665645163272901473213940082411312145488142994214609647457428366765881062957963261215534106639 : Int) * 1099511627776 ≤ (-1660882010327 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 533674267798213966567294013994963414297807446491943305037095605271624060325097929653595577618958051205007636048710674602377496194459113288727097393967892858404864 rfl
  have hBridge20 : (rup (-q11EdgeS005G038082P08AtanPositive.lo)) = N3.frac (-1660882010327) 1099511627776 := root129_rup_cert (-1660882010327 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G038082P08AtanValue.lo = N3.frac (-1660882010329) (1099511627776) := by simp only [q11EdgeS005G038082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G038082P08AtanValue.hi = N3.frac (-1660882010327) (1099511627776) := by simp only [q11EdgeS005G038082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1660882010329 : Int) * 1099511627776 = (-1660882010329 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G038082P08AtanPositive.hi)) = q11EdgeS005G038082P08AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1660882010327 : Int) * 1099511627776 = (-1660882010327 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G038082P08AtanPositive.lo)) = q11EdgeS005G038082P08AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G038082P08 : EV := ⟨⟨((219974082519 : Rat) / 274877906944), ((439948165039 : Rat) / 549755813888)⟩, ⟨((738769487075 : Rat) / 2199023255552), ((738769487077 : Rat) / 2199023255552)⟩, ⟨((-1660882010329 : Rat) / 1099511627776), ((-1660882010327 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G038082P08AtU_exact : edge q11EdgeS005G038082P08U q11EdgeS005G038082Y = q11EdgeS005G038082P08 := by
  refine q11Edge082_exact q11EdgeS005G038082P08U q11EdgeS005G038082Y q11EdgeS005G038082P08LogArgument q11EdgeS005G038082P08AtanArgument q11EdgeS005G038082P08LogValue q11EdgeS005G038082P08AtanValue q11EdgeS005G038082P08
    q11EdgeS005G038082P08LogArgument_exact q11EdgeS005G038082P08AtanArgument_exact q11EdgeS005G038082P08LogValue_exact q11EdgeS005G038082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082P08U = N3.frac (-1288719375529420277943889) (922664708991158604445000) := by simp only [q11EdgeS005G038082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G038082Y = N3.frac (15543472706285000000) (184532941798231720889) := by simp only [q11EdgeS005G038082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (922664708991158604445000 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-1288719375529420277943889 : Int) * 1 < (0 : Int) * 922664708991158604445000 := by decide +kernel
  have hBridge19 : q11EdgeS005G038082P08U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (184532941798231720889 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 184532941798231720889 ≤ (15543472706285000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G038082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G038082P08LogValue.lo = N3.frac (738769487075) (1099511627776) := by simp only [q11EdgeS005G038082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G038082P08LogValue.hi = N3.frac (738769487077) (1099511627776) := by simp only [q11EdgeS005G038082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (738769487075 : Int) * (2199023255552 : Int) = (738769487075 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P08LogValue.lo) = N3.frac (738769487075) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (738769487077 : Int) * (2199023255552 : Int) = (738769487077 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P08LogValue.hi) = N3.frac (738769487077) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G038082P08AtanValue.lo = N3.frac (-1660882010329) (1099511627776) := by simp only [q11EdgeS005G038082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G038082P08AtanValue.hi = N3.frac (-1660882010327) (1099511627776) := by simp only [q11EdgeS005G038082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((738769487077 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1460253768475 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1460253768475) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (81158446085947051197240836725145600 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-1288719375529420277943889 : Int) * (-1460253768475 : Int) * (81158446085947051197240836725145600 : Int) = (75274292984943386363985833473883971 : Int) * 922664708991158604445000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G038082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P08LogValue.hi) - (1 : Rat))) = N3.frac (75274292984943386363985833473883971) (81158446085947051197240836725145600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (3170251800232306687392220184576 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (15543472706285000000 : Int) * (-1660882010329 : Int) * (3170251800232306687392220184576 : Int) = (-403373034311071452394027578125 : Int) * 184532941798231720889 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G038082Y * q11EdgeS005G038082P08AtanValue.lo) = N3.frac (-403373034311071452394027578125) (3170251800232306687392220184576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (81158446085947051197240836725145600 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (3170251800232306687392220184576 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (81158446085947051197240836725145600 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((75274292984943386363985833473883971 : Int) * 3170251800232306687392220184576 + (-403373034311071452394027578125 : Int) * 81158446085947051197240836725145600) * (81158446085947051197240836725145600 : Int) = (64947943306579957182698727473883971 : Int) * 81158446085947051197240836725145600 * 3170251800232306687392220184576 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G038082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G038082Y * q11EdgeS005G038082P08AtanValue.lo)) = N3.frac (64947943306579957182698727473883971) (81158446085947051197240836725145600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((738769487075 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1460253768477 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1460253768477) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (2028961152148676279931020918128640000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-1288719375529420277943889 : Int) * (-1460253768477 : Int) * (2028961152148676279931020918128640000 : Int) = (1881857324626162097850704677402987053 : Int) * 922664708991158604445000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G038082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P08LogValue.lo) - (1 : Rat))) = N3.frac (1881857324626162097850704677402987053) (2028961152148676279931020918128640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (3170251800232306687392220184576 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (15543472706285000000 : Int) * (-1660882010327 : Int) * (3170251800232306687392220184576 : Int) = (-403373034310585718871956171875 : Int) * 184532941798231720889 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G038082Y * q11EdgeS005G038082P08AtanValue.hi) = N3.frac (-403373034310585718871956171875) (3170251800232306687392220184576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2028961152148676279931020918128640000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (3170251800232306687392220184576 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (2028961152148676279931020918128640000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((1881857324626162097850704677402987053 : Int) * 3170251800232306687392220184576 + (-403373034310585718871956171875 : Int) * 2028961152148676279931020918128640000) * (2028961152148676279931020918128640000 : Int) = (1623698582667387237772652727402987053 : Int) * 2028961152148676279931020918128640000 * 3170251800232306687392220184576 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G038082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G038082Y * q11EdgeS005G038082P08AtanValue.hi)) = N3.frac (1623698582667387237772652727402987053) (2028961152148676279931020918128640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (81158446085947051197240836725145600 : Nat) := by decide +kernel
  have hInt79 : (879896330076 : Int) * 81158446085947051197240836725145600 ≤ (64947943306579957182698727473883971 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (64947943306579957182698727473883971 : Int) * 1099511627776 < ((879896330076 : Int)+1) * 81158446085947051197240836725145600 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G038082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G038082Y * q11EdgeS005G038082P08AtanValue.lo))) = N3.frac (879896330076) 1099511627776 := root129_rdn_cert (879896330076 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2028961152148676279931020918128640000 : Nat) := by decide +kernel
  have hInt83 : ((879896330078 : Int)-1) * 2028961152148676279931020918128640000 < (1623698582667387237772652727402987053 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (1623698582667387237772652727402987053 : Int) * 1099511627776 ≤ (879896330078 : Int) * 2028961152148676279931020918128640000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G038082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G038082Y * q11EdgeS005G038082P08AtanValue.hi))) = N3.frac (879896330078) 1099511627776 := root129_rup_cert (879896330078 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G038082P08.g.lo = N3.frac (219974082519) (274877906944) := by simp only [q11EdgeS005G038082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (879896330076 : Int) * 274877906944 = (219974082519 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G038082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G038082Y * q11EdgeS005G038082P08AtanValue.lo))) = q11EdgeS005G038082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G038082P08.g.hi = N3.frac (439948165039) (549755813888) := by simp only [q11EdgeS005G038082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (879896330078 : Int) * 549755813888 = (439948165039 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G038082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G038082Y * q11EdgeS005G038082P08AtanValue.hi))) = q11EdgeS005G038082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G038082P08.l.lo = N3.frac (738769487075) (2199023255552) := by simp only [q11EdgeS005G038082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (738769487075 : Int) * 2199023255552 = (738769487075 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P08LogValue.lo) = q11EdgeS005G038082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G038082P08.l.hi = N3.frac (738769487077) (2199023255552) := by simp only [q11EdgeS005G038082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (738769487077 : Int) * 2199023255552 = (738769487077 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P08LogValue.hi) = q11EdgeS005G038082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G038082P08.a.lo = N3.frac (-1660882010329) (1099511627776) := by simp only [q11EdgeS005G038082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-1660882010329 : Int) * 1099511627776 = (-1660882010329 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G038082P08AtanValue.lo = q11EdgeS005G038082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G038082P08.a.hi = N3.frac (-1660882010327) (1099511627776) := by simp only [q11EdgeS005G038082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-1660882010327 : Int) * 1099511627776 = (-1660882010327 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G038082P08AtanValue.hi = q11EdgeS005G038082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G038082P08_exact : edge (q11EdgeS005G038082X - pinnedEdge 8) q11EdgeS005G038082Y = q11EdgeS005G038082P08 := by
  rw [q11EdgeS005G038082P08U_exact]
  exact q11EdgeS005G038082P08AtU_exact

end Li2Lean.P0.Q11Data
end
