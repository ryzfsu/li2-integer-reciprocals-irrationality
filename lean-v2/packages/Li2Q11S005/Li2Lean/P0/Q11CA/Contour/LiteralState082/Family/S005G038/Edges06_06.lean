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

def q11EdgeS005G038082P06U : Rat := ((-1058053198281630626832639 : Rat) / 922664708991158604445000)
def q11EdgeS005G038082P06LogArgument : Rat := ((1125516558988263243376314950054189162297315704321 : Rat) / 851310165217739393686262233285359973758025000000)
def q11EdgeS005G038082P06AtanArgument : Rat := ((-1058053198281630626832639 : Rat) / 77717363531425000000000)
theorem q11EdgeS005G038082P06U_exact : q11EdgeS005G038082X - pinnedEdge 6 = q11EdgeS005G038082P06U := by
  have hBridge1 : q11EdgeS005G038082X = N3.frac (-135388489290472022387639) (922664708991158604445000) := by simp only [q11EdgeS005G038082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-135388489290472022387639 : Int) * 32 - (32 : Int) * 922664708991158604445000) * (922664708991158604445000 : Int) = (-1058053198281630626832639 : Int) * 922664708991158604445000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G038082X - pinnedEdge 6) = N3.frac (-1058053198281630626832639) (922664708991158604445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G038082P06U = N3.frac (-1058053198281630626832639) (922664708991158604445000) := by simp only [q11EdgeS005G038082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-1058053198281630626832639 : Int) * 922664708991158604445000 = (-1058053198281630626832639 : Int) * 922664708991158604445000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G038082X - pinnedEdge 6) = q11EdgeS005G038082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G038082P06LogArgument_exact : q11EdgeS005G038082P06U ^ 2 + q11EdgeS005G038082Y ^ 2 = q11EdgeS005G038082P06LogArgument := by
  have hBridge1 : q11EdgeS005G038082P06U = N3.frac (-1058053198281630626832639) (922664708991158604445000) := by simp only [q11EdgeS005G038082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (851310165217739393686262233285359973758025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-1058053198281630626832639 : Int) * (-1058053198281630626832639 : Int) * (851310165217739393686262233285359973758025000000 : Int) = (1119476570393987574829352419429189162297315704321 : Int) * 922664708991158604445000 * 922664708991158604445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082P06U * q11EdgeS005G038082P06U) = N3.frac (1119476570393987574829352419429189162297315704321) (851310165217739393686262233285359973758025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P06U ^ 2) = (q11EdgeS005G038082P06U * q11EdgeS005G038082P06U) := pow_two q11EdgeS005G038082P06U
  have hBridge8 : (q11EdgeS005G038082P06U ^ 2) = N3.frac (1119476570393987574829352419429189162297315704321) (851310165217739393686262233285359973758025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1119476570393987574829352419429189162297315704321 : Int) * 34052406608709575747450489331414398950321 + (241599543771026741878501225000000000000 : Int) * 851310165217739393686262233285359973758025000000) * (851310165217739393686262233285359973758025000000 : Int) = (1125516558988263243376314950054189162297315704321 : Int) * 851310165217739393686262233285359973758025000000 * 34052406608709575747450489331414398950321 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G038082P06U ^ 2) + (q11EdgeS005G038082Y ^ 2)) = N3.frac (1125516558988263243376314950054189162297315704321) (851310165217739393686262233285359973758025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G038082P06LogArgument = N3.frac (1125516558988263243376314950054189162297315704321) (851310165217739393686262233285359973758025000000) := by simp only [q11EdgeS005G038082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (851310165217739393686262233285359973758025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (851310165217739393686262233285359973758025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1125516558988263243376314950054189162297315704321 : Int) * 851310165217739393686262233285359973758025000000 = (1125516558988263243376314950054189162297315704321 : Int) * 851310165217739393686262233285359973758025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G038082P06U ^ 2) + (q11EdgeS005G038082Y ^ 2)) = q11EdgeS005G038082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G038082P06AtanArgument_exact : q11EdgeS005G038082P06U / q11EdgeS005G038082Y = q11EdgeS005G038082P06AtanArgument := by
  have hBridge1 : q11EdgeS005G038082P06U = N3.frac (-1058053198281630626832639) (922664708991158604445000) := by simp only [q11EdgeS005G038082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082Y = N3.frac (15543472706285000000) (184532941798231720889) := by simp only [q11EdgeS005G038082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (77717363531425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (15543472706285000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-1058053198281630626832639 : Int) * 184532941798231720889 * (77717363531425000000000 : Int) = (-1058053198281630626832639 : Int) * 922664708991158604445000 * (15543472706285000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082P06U / q11EdgeS005G038082Y) = N3.frac (-1058053198281630626832639) (77717363531425000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G038082P06AtanArgument = N3.frac (-1058053198281630626832639) (77717363531425000000000) := by simp only [q11EdgeS005G038082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (77717363531425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (77717363531425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-1058053198281630626832639 : Int) * 77717363531425000000000 = (-1058053198281630626832639 : Int) * 77717363531425000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G038082P06U / q11EdgeS005G038082Y) = q11EdgeS005G038082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G038082P06LogK : Int := 0
def q11EdgeS005G038082P06LogDown : Rat := ((1453663534659 : Rat) / 1099511627776)
def q11EdgeS005G038082P06LogUp : Rat := ((363415883665 : Rat) / 274877906944)
def q11EdgeS005G038082P06LogY : Rat := ((354151906883 : Rat) / 2553175162435)
theorem q11EdgeS005G038082P06LogK_exact : logRed q11EdgeS005G038082P06LogArgument = q11EdgeS005G038082P06LogK := by
  have hBridge1 : q11EdgeS005G038082P06LogArgument = N3.frac (1125516558988263243376314950054189162297315704321) (851310165217739393686262233285359973758025000000) := by simp only [q11EdgeS005G038082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (851310165217739393686262233285359973758025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (347574555973510526314404156847429398566563950081 : Int) * 1125516558988263243376314950054189162297315704321 + (-459528071218463250872488888803201775203155858096 : Int) * 851310165217739393686262233285359973758025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G038082P06LogArgument.num = (1125516558988263243376314950054189162297315704321 : Int) ∧ q11EdgeS005G038082P06LogArgument.den = (851310165217739393686262233285359973758025000000 : Nat) := N3.canonical hInt2 (347574555973510526314404156847429398566563950081) (-459528071218463250872488888803201775203155858096) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 159 ≤ 1125516558988263243376314950054189162297315704321 := by decide +kernel
  have hInt6 : (1125516558988263243376314950054189162297315704321 : Nat) < 2 ^ (159 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 1125516558988263243376314950054189162297315704321 = 159 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 159 ≤ 851310165217739393686262233285359973758025000000 := by decide +kernel
  have hInt9 : (851310165217739393686262233285359973758025000000 : Nat) < 2 ^ (159 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 851310165217739393686262233285359973758025000000 = 159 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (851310165217739393686262233285359973758025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (851310165217739393686262233285359973758025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1125516558988263243376314950054189162297315704321 : Int) * 1 * (851310165217739393686262233285359973758025000000 : Int) = (1125516558988263243376314950054189162297315704321 : Int) * 851310165217739393686262233285359973758025000000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G038082P06LogArgument / pow2z (0 : Int)) = N3.frac (1125516558988263243376314950054189162297315704321) (851310165217739393686262233285359973758025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (851310165217739393686262233285359973758025000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (1125516558988263243376314950054189162297315704321 : Int) * 3 ≤ (4 : Int) * 851310165217739393686262233285359973758025000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G038082P06LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (851310165217739393686262233285359973758025000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 851310165217739393686262233285359973758025000000 ≤ (1125516558988263243376314950054189162297315704321 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G038082P06LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (159 : Int) - 159 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G038082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G038082P06LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1125516558988263243376314950054189162297315704321 : Int) - (Nat.log2 851310165217739393686262233285359973758025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G038082P06LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G038082P06LogDown_exact : rdn (q11EdgeS005G038082P06LogArgument / pow2z q11EdgeS005G038082P06LogK) = q11EdgeS005G038082P06LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G038082P06LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G038082P06LogK]
  have hBridge8 : pow2z q11EdgeS005G038082P06LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082P06LogArgument = N3.frac (1125516558988263243376314950054189162297315704321) (851310165217739393686262233285359973758025000000) := by simp only [q11EdgeS005G038082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (851310165217739393686262233285359973758025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (851310165217739393686262233285359973758025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1125516558988263243376314950054189162297315704321 : Int) * 1 * (851310165217739393686262233285359973758025000000 : Int) = (1125516558988263243376314950054189162297315704321 : Int) * 851310165217739393686262233285359973758025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082P06LogArgument / pow2z q11EdgeS005G038082P06LogK) = N3.frac (1125516558988263243376314950054189162297315704321) (851310165217739393686262233285359973758025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (851310165217739393686262233285359973758025000000 : Nat) := by decide +kernel
  have hInt17 : (1453663534659 : Int) * 851310165217739393686262233285359973758025000000 ≤ (1125516558988263243376314950054189162297315704321 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1125516558988263243376314950054189162297315704321 : Int) * 1099511627776 < ((1453663534659 : Int)+1) * 851310165217739393686262233285359973758025000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G038082P06LogArgument / pow2z q11EdgeS005G038082P06LogK)) = N3.frac (1453663534659) 1099511627776 := root129_rdn_cert (1453663534659 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G038082P06LogDown = N3.frac (1453663534659) (1099511627776) := by simp only [q11EdgeS005G038082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1453663534659 : Int) * 1099511627776 = (1453663534659 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G038082P06LogArgument / pow2z q11EdgeS005G038082P06LogK)) = q11EdgeS005G038082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G038082P06LogUp_exact : rup (q11EdgeS005G038082P06LogArgument / pow2z q11EdgeS005G038082P06LogK) = q11EdgeS005G038082P06LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G038082P06LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G038082P06LogK]
  have hBridge8 : pow2z q11EdgeS005G038082P06LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082P06LogArgument = N3.frac (1125516558988263243376314950054189162297315704321) (851310165217739393686262233285359973758025000000) := by simp only [q11EdgeS005G038082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (851310165217739393686262233285359973758025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (851310165217739393686262233285359973758025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1125516558988263243376314950054189162297315704321 : Int) * 1 * (851310165217739393686262233285359973758025000000 : Int) = (1125516558988263243376314950054189162297315704321 : Int) * 851310165217739393686262233285359973758025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082P06LogArgument / pow2z q11EdgeS005G038082P06LogK) = N3.frac (1125516558988263243376314950054189162297315704321) (851310165217739393686262233285359973758025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (851310165217739393686262233285359973758025000000 : Nat) := by decide +kernel
  have hInt17 : ((1453663534660 : Int)-1) * 851310165217739393686262233285359973758025000000 < (1125516558988263243376314950054189162297315704321 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1125516558988263243376314950054189162297315704321 : Int) * 1099511627776 ≤ (1453663534660 : Int) * 851310165217739393686262233285359973758025000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G038082P06LogArgument / pow2z q11EdgeS005G038082P06LogK)) = N3.frac (1453663534660) 1099511627776 := root129_rup_cert (1453663534660 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G038082P06LogUp = N3.frac (363415883665) (274877906944) := by simp only [q11EdgeS005G038082P06LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1453663534660 : Int) * 274877906944 = (363415883665 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G038082P06LogArgument / pow2z q11EdgeS005G038082P06LogK)) = q11EdgeS005G038082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G038082P06LogY_exact : logCoordinate q11EdgeS005G038082P06LogDown = q11EdgeS005G038082P06LogY := by
  have hBridge1 : q11EdgeS005G038082P06LogDown = N3.frac (1453663534659) (1099511627776) := by simp only [q11EdgeS005G038082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1453663534659 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (354151906883 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G038082P06LogDown - (1 : Rat)) = N3.frac (354151906883) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1453663534659 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2553175162435 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G038082P06LogDown + (1 : Rat)) = N3.frac (2553175162435) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2553175162435 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2553175162435 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (354151906883 : Int) * 1099511627776 * (2553175162435 : Int) = (354151906883 : Int) * 1099511627776 * (2553175162435 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G038082P06LogDown - (1 : Rat)) / (q11EdgeS005G038082P06LogDown + (1 : Rat))) = N3.frac (354151906883) (2553175162435) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G038082P06LogDown = ((q11EdgeS005G038082P06LogDown - (1 : Rat)) / (q11EdgeS005G038082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G038082P06LogDown = N3.frac (354151906883) (2553175162435) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G038082P06LogY = N3.frac (354151906883) (2553175162435) := by simp only [q11EdgeS005G038082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2553175162435 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2553175162435 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (354151906883 : Int) * 2553175162435 = (354151906883 : Int) * 2553175162435 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G038082P06LogDown = q11EdgeS005G038082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G038082P06LogH0 : Rat := ((8210095378466398299643648489090897074072873301183802750430619265218019408598344347042272902200993749781430533537804119519227612 : Rat) / 8157166814745813583767319057435167426216149674766931141920122486154329880508880487345594158859050689126787123815011487861328125)
def q11EdgeS005G038082P06LogH1 : Rat := ((421998531789266289442499328635983631027905261343931097910844995825521821741934712168793168987582815783 : Rat) / 1251348052150753810912363592700196190481492670479364724017011112872589887306076375350960665363145703125)
def q11EdgeS005G038082P06LogH2 : Rat := ((38928203710849751974106107576387525481487786978128756266932127162710358146272 : Rat) / 191962722251902359272241061484662508600441357455989296735000153737408963078125)
def q11EdgeS005G038082P06LogH3 : Rat := ((4270802106981171115795864894237233068620138337368223 : Rat) / 29447991444926636812041877913957139518148587226733125)
def q11EdgeS005G038082P06LogH4 : Rat := ((72834549669164660911402676 : Rat) / 645351637597423874877793275)
def q11EdgeS005G038082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G038082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G038082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G038082P06LogP1 : Rat := ((125423573148865102775689 : Rat) / 6518703410074988635129225)
def q11EdgeS005G038082P06LogP2 : Rat := ((15731072701428715192439082658010448812249424721 : Rat) / 42493494148523285443061872891713044037732449100625)
def q11EdgeS005G038082P06LogP3 : Rat := ((1973047347677759418705113617359939888944965183113104622257930554407769 : Rat) / 277002485211980316410160261882629882540319419128411683600288822131903265625)
def q11EdgeS005G038082P06LogP4 : Rat := ((247466648337635735121748626330049460242528032644620171732817072772612600564097975595445927841 : Rat) / 1805697044950582699729240393506776609641403564905288202044749080624227831610499820131256371375390625)
def q11EdgeS005G038082P06LogP5 : Rat := ((31038151269679932309788733852273097988176081180327517250170557352878195584464523572622428992092559268190961103057449 : Rat) / 11770803484481693483069724469603416199446103426792108429899166646687344704919019462259154630388240532650486470151531728515625)
def q11EdgeS005G038082P06LogP6 : Rat := ((3892915836178241255420131025774698598273356691776428747955578646139876189996975879975025595864581655050310939197064464113735084314327557361 : Rat) / 76730376813613373878336998124830171615129898836160255093490828931176401038127387003599644767335521496086125425842706390712389647367158982539306640625)
theorem q11EdgeS005G038082P06LogH6_exact : hsum (q11EdgeS005G038082P06LogY ^ 2) 6 0 = q11EdgeS005G038082P06LogH6 := by
  have hBridge1 : q11EdgeS005G038082P06LogY = N3.frac (354151906883) (2553175162435) := by simp only [q11EdgeS005G038082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2553175162435 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2553175162435 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6518703410074988635129225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (354151906883 : Int) * (354151906883 : Int) * (6518703410074988635129225 : Int) = (125423573148865102775689 : Int) * 2553175162435 * 2553175162435 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082P06LogY * q11EdgeS005G038082P06LogY) = N3.frac (125423573148865102775689) (6518703410074988635129225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P06LogY ^ 2) = (q11EdgeS005G038082P06LogY * q11EdgeS005G038082P06LogY) := pow_two q11EdgeS005G038082P06LogY
  have hBridge8 : (q11EdgeS005G038082P06LogY ^ 2) = N3.frac (125423573148865102775689) (6518703410074988635129225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082P06LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G038082P06LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G038082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G038082P06LogH5_exact : hsum (q11EdgeS005G038082P06LogY ^ 2) 5 1 = q11EdgeS005G038082P06LogH5 := by
  have hBridge1 : q11EdgeS005G038082P06LogY = N3.frac (354151906883) (2553175162435) := by simp only [q11EdgeS005G038082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2553175162435 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2553175162435 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6518703410074988635129225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (354151906883 : Int) * (354151906883 : Int) * (6518703410074988635129225 : Int) = (125423573148865102775689 : Int) * 2553175162435 * 2553175162435 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082P06LogY * q11EdgeS005G038082P06LogY) = N3.frac (125423573148865102775689) (6518703410074988635129225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P06LogY ^ 2) = (q11EdgeS005G038082P06LogY * q11EdgeS005G038082P06LogY) := pow_two q11EdgeS005G038082P06LogY
  have hBridge8 : (q11EdgeS005G038082P06LogY ^ 2) = N3.frac (125423573148865102775689) (6518703410074988635129225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082P06LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G038082P06LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G038082P06LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G038082P06LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6518703410074988635129225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (125423573148865102775689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6518703410074988635129225 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G038082P06LogY ^ 2) * q11EdgeS005G038082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G038082P06LogY ^ 2) * q11EdgeS005G038082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G038082P06LogY ^ 2) * q11EdgeS005G038082P06LogH6)) = q11EdgeS005G038082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G038082P06LogY ^ 2) 5 0 q11EdgeS005G038082P06LogH6 q11EdgeS005G038082P06LogH5 q11EdgeS005G038082P06LogH6_exact hBridge32
theorem q11EdgeS005G038082P06LogH4_exact : hsum (q11EdgeS005G038082P06LogY ^ 2) 4 2 = q11EdgeS005G038082P06LogH4 := by
  have hBridge1 : q11EdgeS005G038082P06LogY = N3.frac (354151906883) (2553175162435) := by simp only [q11EdgeS005G038082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2553175162435 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2553175162435 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6518703410074988635129225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (354151906883 : Int) * (354151906883 : Int) * (6518703410074988635129225 : Int) = (125423573148865102775689 : Int) * 2553175162435 * 2553175162435 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082P06LogY * q11EdgeS005G038082P06LogY) = N3.frac (125423573148865102775689) (6518703410074988635129225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P06LogY ^ 2) = (q11EdgeS005G038082P06LogY * q11EdgeS005G038082P06LogY) := pow_two q11EdgeS005G038082P06LogY
  have hBridge8 : (q11EdgeS005G038082P06LogY ^ 2) = N3.frac (125423573148865102775689) (6518703410074988635129225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082P06LogH4 = N3.frac (72834549669164660911402676) (645351637597423874877793275) := by simp only [q11EdgeS005G038082P06LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G038082P06LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G038082P06LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6518703410074988635129225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (71705737510824874986421475 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (125423573148865102775689 : Int) * (1 : Int) * (71705737510824874986421475 : Int) = (125423573148865102775689 : Int) * 6518703410074988635129225 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G038082P06LogY ^ 2) * q11EdgeS005G038082P06LogH5) = N3.frac (125423573148865102775689) (71705737510824874986421475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (71705737510824874986421475 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (645351637597423874877793275 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 71705737510824874986421475 + (125423573148865102775689 : Int) * 9) * (645351637597423874877793275 : Int) = (72834549669164660911402676 : Int) * 9 * 71705737510824874986421475 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G038082P06LogY ^ 2) * q11EdgeS005G038082P06LogH5)) = N3.frac (72834549669164660911402676) (645351637597423874877793275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (645351637597423874877793275 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (645351637597423874877793275 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (72834549669164660911402676 : Int) * 645351637597423874877793275 = (72834549669164660911402676 : Int) * 645351637597423874877793275 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G038082P06LogY ^ 2) * q11EdgeS005G038082P06LogH5)) = q11EdgeS005G038082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G038082P06LogY ^ 2) 4 1 q11EdgeS005G038082P06LogH5 q11EdgeS005G038082P06LogH4 q11EdgeS005G038082P06LogH5_exact hBridge32
theorem q11EdgeS005G038082P06LogH3_exact : hsum (q11EdgeS005G038082P06LogY ^ 2) 3 3 = q11EdgeS005G038082P06LogH3 := by
  have hBridge1 : q11EdgeS005G038082P06LogY = N3.frac (354151906883) (2553175162435) := by simp only [q11EdgeS005G038082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2553175162435 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2553175162435 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6518703410074988635129225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (354151906883 : Int) * (354151906883 : Int) * (6518703410074988635129225 : Int) = (125423573148865102775689 : Int) * 2553175162435 * 2553175162435 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082P06LogY * q11EdgeS005G038082P06LogY) = N3.frac (125423573148865102775689) (6518703410074988635129225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P06LogY ^ 2) = (q11EdgeS005G038082P06LogY * q11EdgeS005G038082P06LogY) := pow_two q11EdgeS005G038082P06LogY
  have hBridge8 : (q11EdgeS005G038082P06LogY ^ 2) = N3.frac (125423573148865102775689) (6518703410074988635129225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082P06LogH3 = N3.frac (4270802106981171115795864894237233068620138337368223) (29447991444926636812041877913957139518148587226733125) := by simp only [q11EdgeS005G038082P06LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G038082P06LogH4 = N3.frac (72834549669164660911402676) (645351637597423874877793275) := by simp only [q11EdgeS005G038082P06LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6518703410074988635129225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (645351637597423874877793275 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4206855920703805258863125416279591359735512460961875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (125423573148865102775689 : Int) * (72834549669164660911402676 : Int) * (4206855920703805258863125416279591359735512460961875 : Int) = (9135169468195122418962782565377386983517982343764 : Int) * 6518703410074988635129225 * 645351637597423874877793275 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G038082P06LogY ^ 2) * q11EdgeS005G038082P06LogH4) = N3.frac (9135169468195122418962782565377386983517982343764) (4206855920703805258863125416279591359735512460961875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4206855920703805258863125416279591359735512460961875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (29447991444926636812041877913957139518148587226733125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4206855920703805258863125416279591359735512460961875 + (9135169468195122418962782565377386983517982343764 : Int) * 7) * (29447991444926636812041877913957139518148587226733125 : Int) = (4270802106981171115795864894237233068620138337368223 : Int) * 7 * 4206855920703805258863125416279591359735512460961875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G038082P06LogY ^ 2) * q11EdgeS005G038082P06LogH4)) = N3.frac (4270802106981171115795864894237233068620138337368223) (29447991444926636812041877913957139518148587226733125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29447991444926636812041877913957139518148587226733125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (29447991444926636812041877913957139518148587226733125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4270802106981171115795864894237233068620138337368223 : Int) * 29447991444926636812041877913957139518148587226733125 = (4270802106981171115795864894237233068620138337368223 : Int) * 29447991444926636812041877913957139518148587226733125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G038082P06LogY ^ 2) * q11EdgeS005G038082P06LogH4)) = q11EdgeS005G038082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G038082P06LogY ^ 2) 3 2 q11EdgeS005G038082P06LogH4 q11EdgeS005G038082P06LogH3 q11EdgeS005G038082P06LogH4_exact hBridge32
theorem q11EdgeS005G038082P06LogH2_exact : hsum (q11EdgeS005G038082P06LogY ^ 2) 2 4 = q11EdgeS005G038082P06LogH2 := by
  have hBridge1 : q11EdgeS005G038082P06LogY = N3.frac (354151906883) (2553175162435) := by simp only [q11EdgeS005G038082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2553175162435 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2553175162435 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6518703410074988635129225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (354151906883 : Int) * (354151906883 : Int) * (6518703410074988635129225 : Int) = (125423573148865102775689 : Int) * 2553175162435 * 2553175162435 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082P06LogY * q11EdgeS005G038082P06LogY) = N3.frac (125423573148865102775689) (6518703410074988635129225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P06LogY ^ 2) = (q11EdgeS005G038082P06LogY * q11EdgeS005G038082P06LogY) := pow_two q11EdgeS005G038082P06LogY
  have hBridge8 : (q11EdgeS005G038082P06LogY ^ 2) = N3.frac (125423573148865102775689) (6518703410074988635129225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082P06LogH2 = N3.frac (38928203710849751974106107576387525481487786978128756266932127162710358146272) (191962722251902359272241061484662508600441357455989296735000153737408963078125) := by simp only [q11EdgeS005G038082P06LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G038082P06LogH3 = N3.frac (4270802106981171115795864894237233068620138337368223) (29447991444926636812041877913957139518148587226733125) := by simp only [q11EdgeS005G038082P06LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6518703410074988635129225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (29447991444926636812041877913957139518148587226733125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (191962722251902359272241061484662508600441357455989296735000153737408963078125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (125423573148865102775689 : Int) * (4270802106981171115795864894237233068620138337368223 : Int) * (191962722251902359272241061484662508600441357455989296735000153737408963078125 : Int) = (535659260469280119657895279455023761399515486930896919932096415228565530647 : Int) * 6518703410074988635129225 * 29447991444926636812041877913957139518148587226733125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G038082P06LogY ^ 2) * q11EdgeS005G038082P06LogH3) = N3.frac (535659260469280119657895279455023761399515486930896919932096415228565530647) (191962722251902359272241061484662508600441357455989296735000153737408963078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (191962722251902359272241061484662508600441357455989296735000153737408963078125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (191962722251902359272241061484662508600441357455989296735000153737408963078125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 191962722251902359272241061484662508600441357455989296735000153737408963078125 + (535659260469280119657895279455023761399515486930896919932096415228565530647 : Int) * 5) * (191962722251902359272241061484662508600441357455989296735000153737408963078125 : Int) = (38928203710849751974106107576387525481487786978128756266932127162710358146272 : Int) * 5 * 191962722251902359272241061484662508600441357455989296735000153737408963078125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G038082P06LogY ^ 2) * q11EdgeS005G038082P06LogH3)) = N3.frac (38928203710849751974106107576387525481487786978128756266932127162710358146272) (191962722251902359272241061484662508600441357455989296735000153737408963078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (191962722251902359272241061484662508600441357455989296735000153737408963078125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (191962722251902359272241061484662508600441357455989296735000153737408963078125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (38928203710849751974106107576387525481487786978128756266932127162710358146272 : Int) * 191962722251902359272241061484662508600441357455989296735000153737408963078125 = (38928203710849751974106107576387525481487786978128756266932127162710358146272 : Int) * 191962722251902359272241061484662508600441357455989296735000153737408963078125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G038082P06LogY ^ 2) * q11EdgeS005G038082P06LogH3)) = q11EdgeS005G038082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G038082P06LogY ^ 2) 2 3 q11EdgeS005G038082P06LogH3 q11EdgeS005G038082P06LogH2 q11EdgeS005G038082P06LogH3_exact hBridge32
theorem q11EdgeS005G038082P06LogH1_exact : hsum (q11EdgeS005G038082P06LogY ^ 2) 1 5 = q11EdgeS005G038082P06LogH1 := by
  have hBridge1 : q11EdgeS005G038082P06LogY = N3.frac (354151906883) (2553175162435) := by simp only [q11EdgeS005G038082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2553175162435 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2553175162435 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6518703410074988635129225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (354151906883 : Int) * (354151906883 : Int) * (6518703410074988635129225 : Int) = (125423573148865102775689 : Int) * 2553175162435 * 2553175162435 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082P06LogY * q11EdgeS005G038082P06LogY) = N3.frac (125423573148865102775689) (6518703410074988635129225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P06LogY ^ 2) = (q11EdgeS005G038082P06LogY * q11EdgeS005G038082P06LogY) := pow_two q11EdgeS005G038082P06LogY
  have hBridge8 : (q11EdgeS005G038082P06LogY ^ 2) = N3.frac (125423573148865102775689) (6518703410074988635129225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082P06LogH1 = N3.frac (421998531789266289442499328635983631027905261343931097910844995825521821741934712168793168987582815783) (1251348052150753810912363592700196190481492670479364724017011112872589887306076375350960665363145703125) := by simp only [q11EdgeS005G038082P06LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G038082P06LogH2 = N3.frac (38928203710849751974106107576387525481487786978128756266932127162710358146272) (191962722251902359272241061484662508600441357455989296735000153737408963078125) := by simp only [q11EdgeS005G038082P06LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6518703410074988635129225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (191962722251902359272241061484662508600441357455989296735000153737408963078125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1251348052150753810912363592700196190481492670479364724017011112872589887306076375350960665363145703125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (125423573148865102775689 : Int) * (38928203710849751974106107576387525481487786978128756266932127162710358146272 : Int) * (1251348052150753810912363592700196190481492670479364724017011112872589887306076375350960665363145703125 : Int) = (4882514405681685805044797735918234200741037850809523238507958201325192639909253718472947199867581408 : Int) * 6518703410074988635129225 * 191962722251902359272241061484662508600441357455989296735000153737408963078125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G038082P06LogY ^ 2) * q11EdgeS005G038082P06LogH2) = N3.frac (4882514405681685805044797735918234200741037850809523238507958201325192639909253718472947199867581408) (1251348052150753810912363592700196190481492670479364724017011112872589887306076375350960665363145703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1251348052150753810912363592700196190481492670479364724017011112872589887306076375350960665363145703125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1251348052150753810912363592700196190481492670479364724017011112872589887306076375350960665363145703125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1251348052150753810912363592700196190481492670479364724017011112872589887306076375350960665363145703125 + (4882514405681685805044797735918234200741037850809523238507958201325192639909253718472947199867581408 : Int) * 3) * (1251348052150753810912363592700196190481492670479364724017011112872589887306076375350960665363145703125 : Int) = (421998531789266289442499328635983631027905261343931097910844995825521821741934712168793168987582815783 : Int) * 3 * 1251348052150753810912363592700196190481492670479364724017011112872589887306076375350960665363145703125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G038082P06LogY ^ 2) * q11EdgeS005G038082P06LogH2)) = N3.frac (421998531789266289442499328635983631027905261343931097910844995825521821741934712168793168987582815783) (1251348052150753810912363592700196190481492670479364724017011112872589887306076375350960665363145703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1251348052150753810912363592700196190481492670479364724017011112872589887306076375350960665363145703125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1251348052150753810912363592700196190481492670479364724017011112872589887306076375350960665363145703125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (421998531789266289442499328635983631027905261343931097910844995825521821741934712168793168987582815783 : Int) * 1251348052150753810912363592700196190481492670479364724017011112872589887306076375350960665363145703125 = (421998531789266289442499328635983631027905261343931097910844995825521821741934712168793168987582815783 : Int) * 1251348052150753810912363592700196190481492670479364724017011112872589887306076375350960665363145703125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G038082P06LogY ^ 2) * q11EdgeS005G038082P06LogH2)) = q11EdgeS005G038082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G038082P06LogY ^ 2) 1 4 q11EdgeS005G038082P06LogH2 q11EdgeS005G038082P06LogH1 q11EdgeS005G038082P06LogH2_exact hBridge32
theorem q11EdgeS005G038082P06LogH0_exact : hsum (q11EdgeS005G038082P06LogY ^ 2) 0 6 = q11EdgeS005G038082P06LogH0 := by
  have hBridge1 : q11EdgeS005G038082P06LogY = N3.frac (354151906883) (2553175162435) := by simp only [q11EdgeS005G038082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2553175162435 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2553175162435 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6518703410074988635129225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (354151906883 : Int) * (354151906883 : Int) * (6518703410074988635129225 : Int) = (125423573148865102775689 : Int) * 2553175162435 * 2553175162435 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082P06LogY * q11EdgeS005G038082P06LogY) = N3.frac (125423573148865102775689) (6518703410074988635129225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P06LogY ^ 2) = (q11EdgeS005G038082P06LogY * q11EdgeS005G038082P06LogY) := pow_two q11EdgeS005G038082P06LogY
  have hBridge8 : (q11EdgeS005G038082P06LogY ^ 2) = N3.frac (125423573148865102775689) (6518703410074988635129225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082P06LogH0 = N3.frac (8210095378466398299643648489090897074072873301183802750430619265218019408598344347042272902200993749781430533537804119519227612) (8157166814745813583767319057435167426216149674766931141920122486154329880508880487345594158859050689126787123815011487861328125) := by simp only [q11EdgeS005G038082P06LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G038082P06LogH1 = N3.frac (421998531789266289442499328635983631027905261343931097910844995825521821741934712168793168987582815783) (1251348052150753810912363592700196190481492670479364724017011112872589887306076375350960665363145703125) := by simp only [q11EdgeS005G038082P06LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6518703410074988635129225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1251348052150753810912363592700196190481492670479364724017011112872589887306076375350960665363145703125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (8157166814745813583767319057435167426216149674766931141920122486154329880508880487345594158859050689126787123815011487861328125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (125423573148865102775689 : Int) * (421998531789266289442499328635983631027905261343931097910844995825521821741934712168793168987582815783 : Int) * (8157166814745813583767319057435167426216149674766931141920122486154329880508880487345594158859050689126787123815011487861328125 : Int) = (52928563720584715876329431655729647856723626416871608510496779063689528089463859696678743341943060654643409722792631657899487 : Int) * 6518703410074988635129225 * 1251348052150753810912363592700196190481492670479364724017011112872589887306076375350960665363145703125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G038082P06LogY ^ 2) * q11EdgeS005G038082P06LogH1) = N3.frac (52928563720584715876329431655729647856723626416871608510496779063689528089463859696678743341943060654643409722792631657899487) (8157166814745813583767319057435167426216149674766931141920122486154329880508880487345594158859050689126787123815011487861328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (8157166814745813583767319057435167426216149674766931141920122486154329880508880487345594158859050689126787123815011487861328125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (8157166814745813583767319057435167426216149674766931141920122486154329880508880487345594158859050689126787123815011487861328125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 8157166814745813583767319057435167426216149674766931141920122486154329880508880487345594158859050689126787123815011487861328125 + (52928563720584715876329431655729647856723626416871608510496779063689528089463859696678743341943060654643409722792631657899487 : Int) * 1) * (8157166814745813583767319057435167426216149674766931141920122486154329880508880487345594158859050689126787123815011487861328125 : Int) = (8210095378466398299643648489090897074072873301183802750430619265218019408598344347042272902200993749781430533537804119519227612 : Int) * 1 * 8157166814745813583767319057435167426216149674766931141920122486154329880508880487345594158859050689126787123815011487861328125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G038082P06LogY ^ 2) * q11EdgeS005G038082P06LogH1)) = N3.frac (8210095378466398299643648489090897074072873301183802750430619265218019408598344347042272902200993749781430533537804119519227612) (8157166814745813583767319057435167426216149674766931141920122486154329880508880487345594158859050689126787123815011487861328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8157166814745813583767319057435167426216149674766931141920122486154329880508880487345594158859050689126787123815011487861328125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8157166814745813583767319057435167426216149674766931141920122486154329880508880487345594158859050689126787123815011487861328125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8210095378466398299643648489090897074072873301183802750430619265218019408598344347042272902200993749781430533537804119519227612 : Int) * 8157166814745813583767319057435167426216149674766931141920122486154329880508880487345594158859050689126787123815011487861328125 = (8210095378466398299643648489090897074072873301183802750430619265218019408598344347042272902200993749781430533537804119519227612 : Int) * 8157166814745813583767319057435167426216149674766931141920122486154329880508880487345594158859050689126787123815011487861328125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G038082P06LogY ^ 2) * q11EdgeS005G038082P06LogH1)) = q11EdgeS005G038082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G038082P06LogY ^ 2) 0 5 q11EdgeS005G038082P06LogH1 q11EdgeS005G038082P06LogH0 q11EdgeS005G038082P06LogH1_exact hBridge32
theorem q11EdgeS005G038082P06LogP0_exact : (q11EdgeS005G038082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G038082P06LogP0 := by
  have hBridge1 : q11EdgeS005G038082P06LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G038082P06LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G038082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G038082P06LogP1_exact : (q11EdgeS005G038082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G038082P06LogP1 := by
  have hBridge1 : q11EdgeS005G038082P06LogP1 = N3.frac (125423573148865102775689) (6518703410074988635129225) := by simp only [q11EdgeS005G038082P06LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082P06LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G038082P06LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082P06LogY = N3.frac (354151906883) (2553175162435) := by simp only [q11EdgeS005G038082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2553175162435 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2553175162435 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6518703410074988635129225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (354151906883 : Int) * (354151906883 : Int) * (6518703410074988635129225 : Int) = (125423573148865102775689 : Int) * 2553175162435 * 2553175162435 := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082P06LogY * q11EdgeS005G038082P06LogY) = N3.frac (125423573148865102775689) (6518703410074988635129225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P06LogY ^ 2) = (q11EdgeS005G038082P06LogY * q11EdgeS005G038082P06LogY) := pow_two q11EdgeS005G038082P06LogY
  have hBridge10 : (q11EdgeS005G038082P06LogY ^ 2) = N3.frac (125423573148865102775689) (6518703410074988635129225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6518703410074988635129225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6518703410074988635129225 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (125423573148865102775689 : Int) * (6518703410074988635129225 : Int) = (125423573148865102775689 : Int) * 1 * 6518703410074988635129225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082P06LogP0 * (q11EdgeS005G038082P06LogY ^ 2)) = N3.frac (125423573148865102775689) (6518703410074988635129225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6518703410074988635129225 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6518703410074988635129225 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (125423573148865102775689 : Int) * 6518703410074988635129225 = (125423573148865102775689 : Int) * 6518703410074988635129225 := by decide +kernel
  have hBridge19 : (q11EdgeS005G038082P06LogP0 * (q11EdgeS005G038082P06LogY ^ 2)) = q11EdgeS005G038082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P06LogY ^ 2) 0 q11EdgeS005G038082P06LogP0 q11EdgeS005G038082P06LogP1 q11EdgeS005G038082P06LogP0_exact hBridge19
theorem q11EdgeS005G038082P06LogP2_exact : (q11EdgeS005G038082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G038082P06LogP2 := by
  have hBridge1 : q11EdgeS005G038082P06LogP2 = N3.frac (15731072701428715192439082658010448812249424721) (42493494148523285443061872891713044037732449100625) := by simp only [q11EdgeS005G038082P06LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082P06LogP1 = N3.frac (125423573148865102775689) (6518703410074988635129225) := by simp only [q11EdgeS005G038082P06LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082P06LogY = N3.frac (354151906883) (2553175162435) := by simp only [q11EdgeS005G038082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2553175162435 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2553175162435 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6518703410074988635129225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (354151906883 : Int) * (354151906883 : Int) * (6518703410074988635129225 : Int) = (125423573148865102775689 : Int) * 2553175162435 * 2553175162435 := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082P06LogY * q11EdgeS005G038082P06LogY) = N3.frac (125423573148865102775689) (6518703410074988635129225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P06LogY ^ 2) = (q11EdgeS005G038082P06LogY * q11EdgeS005G038082P06LogY) := pow_two q11EdgeS005G038082P06LogY
  have hBridge10 : (q11EdgeS005G038082P06LogY ^ 2) = N3.frac (125423573148865102775689) (6518703410074988635129225) := hBridge9.trans hBridge8
  have hInt11 : (6518703410074988635129225 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6518703410074988635129225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (42493494148523285443061872891713044037732449100625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (125423573148865102775689 : Int) * (125423573148865102775689 : Int) * (42493494148523285443061872891713044037732449100625 : Int) = (15731072701428715192439082658010448812249424721 : Int) * 6518703410074988635129225 * 6518703410074988635129225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082P06LogP1 * (q11EdgeS005G038082P06LogY ^ 2)) = N3.frac (15731072701428715192439082658010448812249424721) (42493494148523285443061872891713044037732449100625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (42493494148523285443061872891713044037732449100625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (42493494148523285443061872891713044037732449100625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (15731072701428715192439082658010448812249424721 : Int) * 42493494148523285443061872891713044037732449100625 = (15731072701428715192439082658010448812249424721 : Int) * 42493494148523285443061872891713044037732449100625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G038082P06LogP1 * (q11EdgeS005G038082P06LogY ^ 2)) = q11EdgeS005G038082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P06LogY ^ 2) 1 q11EdgeS005G038082P06LogP1 q11EdgeS005G038082P06LogP2 q11EdgeS005G038082P06LogP1_exact hBridge19
theorem q11EdgeS005G038082P06LogP3_exact : (q11EdgeS005G038082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G038082P06LogP3 := by
  have hBridge1 : q11EdgeS005G038082P06LogP3 = N3.frac (1973047347677759418705113617359939888944965183113104622257930554407769) (277002485211980316410160261882629882540319419128411683600288822131903265625) := by simp only [q11EdgeS005G038082P06LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082P06LogP2 = N3.frac (15731072701428715192439082658010448812249424721) (42493494148523285443061872891713044037732449100625) := by simp only [q11EdgeS005G038082P06LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082P06LogY = N3.frac (354151906883) (2553175162435) := by simp only [q11EdgeS005G038082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2553175162435 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2553175162435 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6518703410074988635129225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (354151906883 : Int) * (354151906883 : Int) * (6518703410074988635129225 : Int) = (125423573148865102775689 : Int) * 2553175162435 * 2553175162435 := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082P06LogY * q11EdgeS005G038082P06LogY) = N3.frac (125423573148865102775689) (6518703410074988635129225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P06LogY ^ 2) = (q11EdgeS005G038082P06LogY * q11EdgeS005G038082P06LogY) := pow_two q11EdgeS005G038082P06LogY
  have hBridge10 : (q11EdgeS005G038082P06LogY ^ 2) = N3.frac (125423573148865102775689) (6518703410074988635129225) := hBridge9.trans hBridge8
  have hInt11 : (42493494148523285443061872891713044037732449100625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6518703410074988635129225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (277002485211980316410160261882629882540319419128411683600288822131903265625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (15731072701428715192439082658010448812249424721 : Int) * (125423573148865102775689 : Int) * (277002485211980316410160261882629882540319419128411683600288822131903265625 : Int) = (1973047347677759418705113617359939888944965183113104622257930554407769 : Int) * 42493494148523285443061872891713044037732449100625 * 6518703410074988635129225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082P06LogP2 * (q11EdgeS005G038082P06LogY ^ 2)) = N3.frac (1973047347677759418705113617359939888944965183113104622257930554407769) (277002485211980316410160261882629882540319419128411683600288822131903265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (277002485211980316410160261882629882540319419128411683600288822131903265625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (277002485211980316410160261882629882540319419128411683600288822131903265625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1973047347677759418705113617359939888944965183113104622257930554407769 : Int) * 277002485211980316410160261882629882540319419128411683600288822131903265625 = (1973047347677759418705113617359939888944965183113104622257930554407769 : Int) * 277002485211980316410160261882629882540319419128411683600288822131903265625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G038082P06LogP2 * (q11EdgeS005G038082P06LogY ^ 2)) = q11EdgeS005G038082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P06LogY ^ 2) 2 q11EdgeS005G038082P06LogP2 q11EdgeS005G038082P06LogP3 q11EdgeS005G038082P06LogP2_exact hBridge19
theorem q11EdgeS005G038082P06LogP4_exact : (q11EdgeS005G038082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G038082P06LogP4 := by
  have hBridge1 : q11EdgeS005G038082P06LogP4 = N3.frac (247466648337635735121748626330049460242528032644620171732817072772612600564097975595445927841) (1805697044950582699729240393506776609641403564905288202044749080624227831610499820131256371375390625) := by simp only [q11EdgeS005G038082P06LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082P06LogP3 = N3.frac (1973047347677759418705113617359939888944965183113104622257930554407769) (277002485211980316410160261882629882540319419128411683600288822131903265625) := by simp only [q11EdgeS005G038082P06LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082P06LogY = N3.frac (354151906883) (2553175162435) := by simp only [q11EdgeS005G038082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2553175162435 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2553175162435 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6518703410074988635129225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (354151906883 : Int) * (354151906883 : Int) * (6518703410074988635129225 : Int) = (125423573148865102775689 : Int) * 2553175162435 * 2553175162435 := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082P06LogY * q11EdgeS005G038082P06LogY) = N3.frac (125423573148865102775689) (6518703410074988635129225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P06LogY ^ 2) = (q11EdgeS005G038082P06LogY * q11EdgeS005G038082P06LogY) := pow_two q11EdgeS005G038082P06LogY
  have hBridge10 : (q11EdgeS005G038082P06LogY ^ 2) = N3.frac (125423573148865102775689) (6518703410074988635129225) := hBridge9.trans hBridge8
  have hInt11 : (277002485211980316410160261882629882540319419128411683600288822131903265625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6518703410074988635129225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1805697044950582699729240393506776609641403564905288202044749080624227831610499820131256371375390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1973047347677759418705113617359939888944965183113104622257930554407769 : Int) * (125423573148865102775689 : Int) * (1805697044950582699729240393506776609641403564905288202044749080624227831610499820131256371375390625 : Int) = (247466648337635735121748626330049460242528032644620171732817072772612600564097975595445927841 : Int) * 277002485211980316410160261882629882540319419128411683600288822131903265625 * 6518703410074988635129225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082P06LogP3 * (q11EdgeS005G038082P06LogY ^ 2)) = N3.frac (247466648337635735121748626330049460242528032644620171732817072772612600564097975595445927841) (1805697044950582699729240393506776609641403564905288202044749080624227831610499820131256371375390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1805697044950582699729240393506776609641403564905288202044749080624227831610499820131256371375390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1805697044950582699729240393506776609641403564905288202044749080624227831610499820131256371375390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (247466648337635735121748626330049460242528032644620171732817072772612600564097975595445927841 : Int) * 1805697044950582699729240393506776609641403564905288202044749080624227831610499820131256371375390625 = (247466648337635735121748626330049460242528032644620171732817072772612600564097975595445927841 : Int) * 1805697044950582699729240393506776609641403564905288202044749080624227831610499820131256371375390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G038082P06LogP3 * (q11EdgeS005G038082P06LogY ^ 2)) = q11EdgeS005G038082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P06LogY ^ 2) 3 q11EdgeS005G038082P06LogP3 q11EdgeS005G038082P06LogP4 q11EdgeS005G038082P06LogP3_exact hBridge19
theorem q11EdgeS005G038082P06LogP5_exact : (q11EdgeS005G038082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G038082P06LogP5 := by
  have hBridge1 : q11EdgeS005G038082P06LogP5 = N3.frac (31038151269679932309788733852273097988176081180327517250170557352878195584464523572622428992092559268190961103057449) (11770803484481693483069724469603416199446103426792108429899166646687344704919019462259154630388240532650486470151531728515625) := by simp only [q11EdgeS005G038082P06LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082P06LogP4 = N3.frac (247466648337635735121748626330049460242528032644620171732817072772612600564097975595445927841) (1805697044950582699729240393506776609641403564905288202044749080624227831610499820131256371375390625) := by simp only [q11EdgeS005G038082P06LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082P06LogY = N3.frac (354151906883) (2553175162435) := by simp only [q11EdgeS005G038082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2553175162435 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2553175162435 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6518703410074988635129225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (354151906883 : Int) * (354151906883 : Int) * (6518703410074988635129225 : Int) = (125423573148865102775689 : Int) * 2553175162435 * 2553175162435 := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082P06LogY * q11EdgeS005G038082P06LogY) = N3.frac (125423573148865102775689) (6518703410074988635129225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P06LogY ^ 2) = (q11EdgeS005G038082P06LogY * q11EdgeS005G038082P06LogY) := pow_two q11EdgeS005G038082P06LogY
  have hBridge10 : (q11EdgeS005G038082P06LogY ^ 2) = N3.frac (125423573148865102775689) (6518703410074988635129225) := hBridge9.trans hBridge8
  have hInt11 : (1805697044950582699729240393506776609641403564905288202044749080624227831610499820131256371375390625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6518703410074988635129225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (11770803484481693483069724469603416199446103426792108429899166646687344704919019462259154630388240532650486470151531728515625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (247466648337635735121748626330049460242528032644620171732817072772612600564097975595445927841 : Int) * (125423573148865102775689 : Int) * (11770803484481693483069724469603416199446103426792108429899166646687344704919019462259154630388240532650486470151531728515625 : Int) = (31038151269679932309788733852273097988176081180327517250170557352878195584464523572622428992092559268190961103057449 : Int) * 1805697044950582699729240393506776609641403564905288202044749080624227831610499820131256371375390625 * 6518703410074988635129225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082P06LogP4 * (q11EdgeS005G038082P06LogY ^ 2)) = N3.frac (31038151269679932309788733852273097988176081180327517250170557352878195584464523572622428992092559268190961103057449) (11770803484481693483069724469603416199446103426792108429899166646687344704919019462259154630388240532650486470151531728515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11770803484481693483069724469603416199446103426792108429899166646687344704919019462259154630388240532650486470151531728515625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (11770803484481693483069724469603416199446103426792108429899166646687344704919019462259154630388240532650486470151531728515625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (31038151269679932309788733852273097988176081180327517250170557352878195584464523572622428992092559268190961103057449 : Int) * 11770803484481693483069724469603416199446103426792108429899166646687344704919019462259154630388240532650486470151531728515625 = (31038151269679932309788733852273097988176081180327517250170557352878195584464523572622428992092559268190961103057449 : Int) * 11770803484481693483069724469603416199446103426792108429899166646687344704919019462259154630388240532650486470151531728515625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G038082P06LogP4 * (q11EdgeS005G038082P06LogY ^ 2)) = q11EdgeS005G038082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P06LogY ^ 2) 4 q11EdgeS005G038082P06LogP4 q11EdgeS005G038082P06LogP5 q11EdgeS005G038082P06LogP4_exact hBridge19
theorem q11EdgeS005G038082P06LogP6_exact : (q11EdgeS005G038082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G038082P06LogP6 := by
  have hBridge1 : q11EdgeS005G038082P06LogP6 = N3.frac (3892915836178241255420131025774698598273356691776428747955578646139876189996975879975025595864581655050310939197064464113735084314327557361) (76730376813613373878336998124830171615129898836160255093490828931176401038127387003599644767335521496086125425842706390712389647367158982539306640625) := by simp only [q11EdgeS005G038082P06LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082P06LogP5 = N3.frac (31038151269679932309788733852273097988176081180327517250170557352878195584464523572622428992092559268190961103057449) (11770803484481693483069724469603416199446103426792108429899166646687344704919019462259154630388240532650486470151531728515625) := by simp only [q11EdgeS005G038082P06LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082P06LogY = N3.frac (354151906883) (2553175162435) := by simp only [q11EdgeS005G038082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2553175162435 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2553175162435 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6518703410074988635129225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (354151906883 : Int) * (354151906883 : Int) * (6518703410074988635129225 : Int) = (125423573148865102775689 : Int) * 2553175162435 * 2553175162435 := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082P06LogY * q11EdgeS005G038082P06LogY) = N3.frac (125423573148865102775689) (6518703410074988635129225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P06LogY ^ 2) = (q11EdgeS005G038082P06LogY * q11EdgeS005G038082P06LogY) := pow_two q11EdgeS005G038082P06LogY
  have hBridge10 : (q11EdgeS005G038082P06LogY ^ 2) = N3.frac (125423573148865102775689) (6518703410074988635129225) := hBridge9.trans hBridge8
  have hInt11 : (11770803484481693483069724469603416199446103426792108429899166646687344704919019462259154630388240532650486470151531728515625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6518703410074988635129225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (76730376813613373878336998124830171615129898836160255093490828931176401038127387003599644767335521496086125425842706390712389647367158982539306640625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (31038151269679932309788733852273097988176081180327517250170557352878195584464523572622428992092559268190961103057449 : Int) * (125423573148865102775689 : Int) * (76730376813613373878336998124830171615129898836160255093490828931176401038127387003599644767335521496086125425842706390712389647367158982539306640625 : Int) = (3892915836178241255420131025774698598273356691776428747955578646139876189996975879975025595864581655050310939197064464113735084314327557361 : Int) * 11770803484481693483069724469603416199446103426792108429899166646687344704919019462259154630388240532650486470151531728515625 * 6518703410074988635129225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082P06LogP5 * (q11EdgeS005G038082P06LogY ^ 2)) = N3.frac (3892915836178241255420131025774698598273356691776428747955578646139876189996975879975025595864581655050310939197064464113735084314327557361) (76730376813613373878336998124830171615129898836160255093490828931176401038127387003599644767335521496086125425842706390712389647367158982539306640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (76730376813613373878336998124830171615129898836160255093490828931176401038127387003599644767335521496086125425842706390712389647367158982539306640625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (76730376813613373878336998124830171615129898836160255093490828931176401038127387003599644767335521496086125425842706390712389647367158982539306640625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3892915836178241255420131025774698598273356691776428747955578646139876189996975879975025595864581655050310939197064464113735084314327557361 : Int) * 76730376813613373878336998124830171615129898836160255093490828931176401038127387003599644767335521496086125425842706390712389647367158982539306640625 = (3892915836178241255420131025774698598273356691776428747955578646139876189996975879975025595864581655050310939197064464113735084314327557361 : Int) * 76730376813613373878336998124830171615129898836160255093490828931176401038127387003599644767335521496086125425842706390712389647367158982539306640625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G038082P06LogP5 * (q11EdgeS005G038082P06LogY ^ 2)) = q11EdgeS005G038082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P06LogY ^ 2) 5 q11EdgeS005G038082P06LogP5 q11EdgeS005G038082P06LogP6 q11EdgeS005G038082P06LogP5_exact hBridge19
def q11EdgeS005G038082P06LogPositive : QI := ⟨((307006559361 : Rat) / 1099511627776), ((153503279697 : Rat) / 549755813888)⟩
theorem q11EdgeS005G038082P06LogPositive_exact : logPos q11EdgeS005G038082P06LogArgument q11EdgeS005G038082P06LogK = q11EdgeS005G038082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G038082P06LogArgument q11EdgeS005G038082P06LogK q11EdgeS005G038082P06LogDown q11EdgeS005G038082P06LogUp q11EdgeS005G038082P06LogY q11EdgeS005G038082P06LogH0 q11EdgeS005G038082P06LogP6 q11EdgeS005G038082P06LogPositive
    q11EdgeS005G038082P06LogDown_exact q11EdgeS005G038082P06LogUp_exact q11EdgeS005G038082P06LogY_exact q11EdgeS005G038082P06LogH0_exact q11EdgeS005G038082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082P06LogDown = N3.frac (1453663534659) (1099511627776) := by simp only [q11EdgeS005G038082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G038082P06LogUp = N3.frac (363415883665) (274877906944) := by simp only [q11EdgeS005G038082P06LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G038082P06LogY = N3.frac (354151906883) (2553175162435) := by simp only [q11EdgeS005G038082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G038082P06LogH0 = N3.frac (8210095378466398299643648489090897074072873301183802750430619265218019408598344347042272902200993749781430533537804119519227612) (8157166814745813583767319057435167426216149674766931141920122486154329880508880487345594158859050689126787123815011487861328125) := by simp only [q11EdgeS005G038082P06LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G038082P06LogP6 = N3.frac (3892915836178241255420131025774698598273356691776428747955578646139876189996975879975025595864581655050310939197064464113735084314327557361) (76730376813613373878336998124830171615129898836160255093490828931176401038127387003599644767335521496086125425842706390712389647367158982539306640625) := by simp only [q11EdgeS005G038082P06LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1453663534659 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G038082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2553175162435 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2553175162435 ≤ (354151906883 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G038082P06LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2553175162435 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8157166814745813583767319057435167426216149674766931141920122486154329880508880487345594158859050689126787123815011487861328125 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (20826675707248034149971354313711504687910838823293331839038368766382177231146835078738589328526543937481183403156058412411737466301708984375 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (354151906883 : Int) * (8210095378466398299643648489090897074072873301183802750430619265218019408598344347042272902200993749781430533537804119519227612 : Int) * (20826675707248034149971354313711504687910838823293331839038368766382177231146835078738589328526543937481183403156058412411737466301708984375 : Int) = (2907620933975180533959786931790903021899993378917102925338343962167517890287607576741684469324960504222658187916013413096267299973106453396 : Int) * 2553175162435 * 8157166814745813583767319057435167426216149674766931141920122486154329880508880487345594158859050689126787123815011487861328125 := by decide +kernel
  have hBridge21 : (q11EdgeS005G038082P06LogY * q11EdgeS005G038082P06LogH0) = N3.frac (2907620933975180533959786931790903021899993378917102925338343962167517890287607576741684469324960504222658187916013413096267299973106453396) (20826675707248034149971354313711504687910838823293331839038368766382177231146835078738589328526543937481183403156058412411737466301708984375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (20826675707248034149971354313711504687910838823293331839038368766382177231146835078738589328526543937481183403156058412411737466301708984375 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (20826675707248034149971354313711504687910838823293331839038368766382177231146835078738589328526543937481183403156058412411737466301708984375 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (2907620933975180533959786931790903021899993378917102925338343962167517890287607576741684469324960504222658187916013413096267299973106453396 : Int) * (20826675707248034149971354313711504687910838823293331839038368766382177231146835078738589328526543937481183403156058412411737466301708984375 : Int) = (5815241867950361067919573863581806043799986757834205850676687924335035780575215153483368938649921008445316375832026826192534599946212906792 : Int) * 1 * 20826675707248034149971354313711504687910838823293331839038368766382177231146835078738589328526543937481183403156058412411737466301708984375 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G038082P06LogY * q11EdgeS005G038082P06LogH0)) = N3.frac (5815241867950361067919573863581806043799986757834205850676687924335035780575215153483368938649921008445316375832026826192534599946212906792) (20826675707248034149971354313711504687910838823293331839038368766382177231146835078738589328526543937481183403156058412411737466301708984375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2553175162435 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (76730376813613373878336998124830171615129898836160255093490828931176401038127387003599644767335521496086125425842706390712389647367158982539306640625 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (195906092284796083571111451115033563820248205764638576750014483267539105156159593941137630958550167877915127500875735435867118013283658505329263560950008544921875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (354151906883 : Int) * (3892915836178241255420131025774698598273356691776428747955578646139876189996975879975025595864581655050310939197064464113735084314327557361 : Int) * (195906092284796083571111451115033563820248205764638576750014483267539105156159593941137630958550167877915127500875735435867118013283658505329263560950008544921875 : Int) = (1378683566717552579680259262083820330913096443685850725800248365308112639832957817896512249192174912177127746418715048881755802701417886997273713215763 : Int) * 2553175162435 * 76730376813613373878336998124830171615129898836160255093490828931176401038127387003599644767335521496086125425842706390712389647367158982539306640625 := by decide +kernel
  have hBridge31 : (q11EdgeS005G038082P06LogY * q11EdgeS005G038082P06LogP6) = N3.frac (1378683566717552579680259262083820330913096443685850725800248365308112639832957817896512249192174912177127746418715048881755802701417886997273713215763) (195906092284796083571111451115033563820248205764638576750014483267539105156159593941137630958550167877915127500875735435867118013283658505329263560950008544921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2553175162435 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2553175162435 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (6518703410074988635129225 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (354151906883 : Int) * (354151906883 : Int) * (6518703410074988635129225 : Int) = (125423573148865102775689 : Int) * 2553175162435 * 2553175162435 := by decide +kernel
  have hBridge36 : (q11EdgeS005G038082P06LogY * q11EdgeS005G038082P06LogY) = N3.frac (125423573148865102775689) (6518703410074988635129225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G038082P06LogY ^ 2) = (q11EdgeS005G038082P06LogY * q11EdgeS005G038082P06LogY) := pow_two q11EdgeS005G038082P06LogY
  have hBridge38 : (q11EdgeS005G038082P06LogY ^ 2) = N3.frac (125423573148865102775689) (6518703410074988635129225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (6518703410074988635129225 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (6518703410074988635129225 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 6518703410074988635129225 - (125423573148865102775689 : Int) * 1) * (6518703410074988635129225 : Int) = (6393279836926123532353536 : Int) * 1 * 6518703410074988635129225 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G038082P06LogY ^ 2)) = N3.frac (6393279836926123532353536) (6518703410074988635129225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (195906092284796083571111451115033563820248205764638576750014483267539105156159593941137630958550167877915127500875735435867118013283658505329263560950008544921875 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (6518703410074988635129225 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (192136747286216407294126098876376782971893284681186262385623652717883794072375159370084086857845802144727174061758597407881889888530586940235486697881600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (6393279836926123532353536 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (1378683566717552579680259262083820330913096443685850725800248365308112639832957817896512249192174912177127746418715048881755802701417886997273713215763 : Int) * 6518703410074988635129225 * (192136747286216407294126098876376782971893284681186262385623652717883794072375159370084086857845802144727174061758597407881889888530586940235486697881600000000000 : Int) = (1378683566717552579680259262083820330913096443685850725800248365308112639832957817896512249192174912177127746418715048881755802701417886997273713215763 : Int) * 195906092284796083571111451115033563820248205764638576750014483267539105156159593941137630958550167877915127500875735435867118013283658505329263560950008544921875 * (6393279836926123532353536 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G038082P06LogY * q11EdgeS005G038082P06LogP6) / ((1 : Rat) - (q11EdgeS005G038082P06LogY ^ 2))) = N3.frac (1378683566717552579680259262083820330913096443685850725800248365308112639832957817896512249192174912177127746418715048881755802701417886997273713215763) (192136747286216407294126098876376782971893284681186262385623652717883794072375159370084086857845802144727174061758597407881889888530586940235486697881600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (192136747286216407294126098876376782971893284681186262385623652717883794072375159370084086857845802144727174061758597407881889888530586940235486697881600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (96068373643108203647063049438188391485946642340593131192811826358941897036187579685042043428922901072363587030879298703940944944265293470117743348940800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (1378683566717552579680259262083820330913096443685850725800248365308112639832957817896512249192174912177127746418715048881755802701417886997273713215763 : Int) * (96068373643108203647063049438188391485946642340593131192811826358941897036187579685042043428922901072363587030879298703940944944265293470117743348940800000000000 : Int) = (1378683566717552579680259262083820330913096443685850725800248365308112639832957817896512249192174912177127746418715048881755802701417886997273713215763 : Int) * 1 * 192136747286216407294126098876376782971893284681186262385623652717883794072375159370084086857845802144727174061758597407881889888530586940235486697881600000000000 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G038082P06LogY * q11EdgeS005G038082P06LogP6) / ((1 : Rat) - (q11EdgeS005G038082P06LogY ^ 2)))) = N3.frac (1378683566717552579680259262083820330913096443685850725800248365308112639832957817896512249192174912177127746418715048881755802701417886997273713215763) (96068373643108203647063049438188391485946642340593131192811826358941897036187579685042043428922901072363587030879298703940944944265293470117743348940800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G038082P06LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G038082P06LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G038082P06LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G038082P06LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((363415883665 : Int) * 1099511627776 - (1453663534659 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G038082P06LogUp - q11EdgeS005G038082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1453663534659 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1453663534659 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1453663534659 : Int) = (1 : Int) * 1099511627776 * (1453663534659 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G038082P06LogUp - q11EdgeS005G038082P06LogDown) / q11EdgeS005G038082P06LogDown) = N3.frac (1) (1453663534659) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (20826675707248034149971354313711504687910838823293331839038368766382177231146835078738589328526543937481183403156058412411737466301708984375 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (96068373643108203647063049438188391485946642340593131192811826358941897036187579685042043428922901072363587030879298703940944944265293470117743348940800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (3170256330222570720353080631460216919036239197239573329362790269845082602194190129606387433154455735387998372019016857230051183160754684513885530515046400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((5815241867950361067919573863581806043799986757834205850676687924335035780575215153483368938649921008445316375832026826192534599946212906792 : Int) * 96068373643108203647063049438188391485946642340593131192811826358941897036187579685042043428922901072363587030879298703940944944265293470117743348940800000000000 - (1378683566717552579680259262083820330913096443685850725800248365308112639832957817896512249192174912177127746418715048881755802701417886997273713215763 : Int) * 20826675707248034149971354313711504687910838823293331839038368766382177231146835078738589328526543937481183403156058412411737466301708984375) * (3170256330222570720353080631460216919036239197239573329362790269845082602194190129606387433154455735387998372019016857230051183160754684513885530515046400000000000 : Int) = (885201632840590356695606512339000058762488000641455701058938625409956341432017738899733207631906525669745831974450297115623536834682566923125558912441828310537357 : Int) * 20826675707248034149971354313711504687910838823293331839038368766382177231146835078738589328526543937481183403156058412411737466301708984375 * 96068373643108203647063049438188391485946642340593131192811826358941897036187579685042043428922901072363587030879298703940944944265293470117743348940800000000000 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G038082P06LogY * q11EdgeS005G038082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G038082P06LogY * q11EdgeS005G038082P06LogP6) / ((1 : Rat) - (q11EdgeS005G038082P06LogY ^ 2))))) = N3.frac (885201632840590356695606512339000058762488000641455701058938625409956341432017738899733207631906525669745831974450297115623536834682566923125558912441828310537357) (3170256330222570720353080631460216919036239197239573329362790269845082602194190129606387433154455735387998372019016857230051183160754684513885530515046400000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G038082P06LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (3170256330222570720353080631460216919036239197239573329362790269845082602194190129606387433154455735387998372019016857230051183160754684513885530515046400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (3170256330222570720353080631460216919036239197239573329362790269845082602194190129606387433154455735387998372019016857230051183160754684513885530515046400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((885201632840590356695606512339000058762488000641455701058938625409956341432017738899733207631906525669745831974450297115623536834682566923125558912441828310537357 : Int) * 1 + (0 : Int) * 3170256330222570720353080631460216919036239197239573329362790269845082602194190129606387433154455735387998372019016857230051183160754684513885530515046400000000000) * (3170256330222570720353080631460216919036239197239573329362790269845082602194190129606387433154455735387998372019016857230051183160754684513885530515046400000000000 : Int) = (885201632840590356695606512339000058762488000641455701058938625409956341432017738899733207631906525669745831974450297115623536834682566923125558912441828310537357 : Int) * 3170256330222570720353080631460216919036239197239573329362790269845082602194190129606387433154455735387998372019016857230051183160754684513885530515046400000000000 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G038082P06LogY * q11EdgeS005G038082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G038082P06LogY * q11EdgeS005G038082P06LogP6) / ((1 : Rat) - (q11EdgeS005G038082P06LogY ^ 2))))) + ((q11EdgeS005G038082P06LogK : Rat) * L2.lo)) = N3.frac (885201632840590356695606512339000058762488000641455701058938625409956341432017738899733207631906525669745831974450297115623536834682566923125558912441828310537357) (3170256330222570720353080631460216919036239197239573329362790269845082602194190129606387433154455735387998372019016857230051183160754684513885530515046400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (20826675707248034149971354313711504687910838823293331839038368766382177231146835078738589328526543937481183403156058412411737466301708984375 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (96068373643108203647063049438188391485946642340593131192811826358941897036187579685042043428922901072363587030879298703940944944265293470117743348940800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (634051266044514144070616126292043383807247839447914665872558053969016520438838025921277486630891147077599674403803371446010236632150936902777106103009280000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((5815241867950361067919573863581806043799986757834205850676687924335035780575215153483368938649921008445316375832026826192534599946212906792 : Int) * 96068373643108203647063049438188391485946642340593131192811826358941897036187579685042043428922901072363587030879298703940944944265293470117743348940800000000000 + (1378683566717552579680259262083820330913096443685850725800248365308112639832957817896512249192174912177127746418715048881755802701417886997273713215763 : Int) * 20826675707248034149971354313711504687910838823293331839038368766382177231146835078738589328526543937481183403156058412411737466301708984375) * (634051266044514144070616126292043383807247839447914665872558053969016520438838025921277486630891147077599674403803371446010236632150936902777106103009280000000000 : Int) = (177040326586316694419792996519579434012004028496344013268440954662554546708470634625741684722615266823285875235628145675851746012175689980283827890852378676555543 : Int) * 20826675707248034149971354313711504687910838823293331839038368766382177231146835078738589328526543937481183403156058412411737466301708984375 * 96068373643108203647063049438188391485946642340593131192811826358941897036187579685042043428922901072363587030879298703940944944265293470117743348940800000000000 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G038082P06LogY * q11EdgeS005G038082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G038082P06LogY * q11EdgeS005G038082P06LogP6) / ((1 : Rat) - (q11EdgeS005G038082P06LogY ^ 2))))) = N3.frac (177040326586316694419792996519579434012004028496344013268440954662554546708470634625741684722615266823285875235628145675851746012175689980283827890852378676555543) (634051266044514144070616126292043383807247839447914665872558053969016520438838025921277486630891147077599674403803371446010236632150936902777106103009280000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (634051266044514144070616126292043383807247839447914665872558053969016520438838025921277486630891147077599674403803371446010236632150936902777106103009280000000000 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1453663534659 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (634051266044514144070616126292043383807247839447914665872558053969016520438838025921277486630891147077599674403803371446010236632150936902777106103009280000000000 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((177040326586316694419792996519579434012004028496344013268440954662554546708470634625741684722615266823285875235628145675851746012175689980283827890852378676555543 : Int) * 1453663534659 + (1 : Int) * 634051266044514144070616126292043383807247839447914665872558053969016520438838025921277486630891147077599674403803371446010236632150936902777106103009280000000000) * (634051266044514144070616126292043383807247839447914665872558053969016520438838025921277486630891147077599674403803371446010236632150936902777106103009280000000000 : Int) = (177040326586752869126612790082810120493627650893971881863933389476182501079229579859149935793942780794360050533843831777584601498666870319017194709750298676555543 : Int) * 634051266044514144070616126292043383807247839447914665872558053969016520438838025921277486630891147077599674403803371446010236632150936902777106103009280000000000 * 1453663534659 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G038082P06LogY * q11EdgeS005G038082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G038082P06LogY * q11EdgeS005G038082P06LogP6) / ((1 : Rat) - (q11EdgeS005G038082P06LogY ^ 2))))) + ((q11EdgeS005G038082P06LogUp - q11EdgeS005G038082P06LogDown) / q11EdgeS005G038082P06LogDown)) = N3.frac (177040326586752869126612790082810120493627650893971881863933389476182501079229579859149935793942780794360050533843831777584601498666870319017194709750298676555543) (634051266044514144070616126292043383807247839447914665872558053969016520438838025921277486630891147077599674403803371446010236632150936902777106103009280000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G038082P06LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (634051266044514144070616126292043383807247839447914665872558053969016520438838025921277486630891147077599674403803371446010236632150936902777106103009280000000000 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (634051266044514144070616126292043383807247839447914665872558053969016520438838025921277486630891147077599674403803371446010236632150936902777106103009280000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((177040326586752869126612790082810120493627650893971881863933389476182501079229579859149935793942780794360050533843831777584601498666870319017194709750298676555543 : Int) * 1 + (0 : Int) * 634051266044514144070616126292043383807247839447914665872558053969016520438838025921277486630891147077599674403803371446010236632150936902777106103009280000000000) * (634051266044514144070616126292043383807247839447914665872558053969016520438838025921277486630891147077599674403803371446010236632150936902777106103009280000000000 : Int) = (177040326586752869126612790082810120493627650893971881863933389476182501079229579859149935793942780794360050533843831777584601498666870319017194709750298676555543 : Int) * 634051266044514144070616126292043383807247839447914665872558053969016520438838025921277486630891147077599674403803371446010236632150936902777106103009280000000000 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G038082P06LogY * q11EdgeS005G038082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G038082P06LogY * q11EdgeS005G038082P06LogP6) / ((1 : Rat) - (q11EdgeS005G038082P06LogY ^ 2))))) + ((q11EdgeS005G038082P06LogUp - q11EdgeS005G038082P06LogDown) / q11EdgeS005G038082P06LogDown)) + ((q11EdgeS005G038082P06LogK : Rat) * L2.hi)) = N3.frac (177040326586752869126612790082810120493627650893971881863933389476182501079229579859149935793942780794360050533843831777584601498666870319017194709750298676555543) (634051266044514144070616126292043383807247839447914665872558053969016520438838025921277486630891147077599674403803371446010236632150936902777106103009280000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (3170256330222570720353080631460216919036239197239573329362790269845082602194190129606387433154455735387998372019016857230051183160754684513885530515046400000000000 : Nat) := by decide +kernel
  have hInt113 : (307006559361 : Int) * 3170256330222570720353080631460216919036239197239573329362790269845082602194190129606387433154455735387998372019016857230051183160754684513885530515046400000000000 ≤ (885201632840590356695606512339000058762488000641455701058938625409956341432017738899733207631906525669745831974450297115623536834682566923125558912441828310537357 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (885201632840590356695606512339000058762488000641455701058938625409956341432017738899733207631906525669745831974450297115623536834682566923125558912441828310537357 : Int) * 1099511627776 < ((307006559361 : Int)+1) * 3170256330222570720353080631460216919036239197239573329362790269845082602194190129606387433154455735387998372019016857230051183160754684513885530515046400000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G038082P06LogY * q11EdgeS005G038082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G038082P06LogY * q11EdgeS005G038082P06LogP6) / ((1 : Rat) - (q11EdgeS005G038082P06LogY ^ 2))))) + ((q11EdgeS005G038082P06LogK : Rat) * L2.lo))) = N3.frac (307006559361) 1099511627776 := root129_rdn_cert (307006559361 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (634051266044514144070616126292043383807247839447914665872558053969016520438838025921277486630891147077599674403803371446010236632150936902777106103009280000000000 : Nat) := by decide +kernel
  have hInt117 : ((307006559394 : Int)-1) * 634051266044514144070616126292043383807247839447914665872558053969016520438838025921277486630891147077599674403803371446010236632150936902777106103009280000000000 < (177040326586752869126612790082810120493627650893971881863933389476182501079229579859149935793942780794360050533843831777584601498666870319017194709750298676555543 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (177040326586752869126612790082810120493627650893971881863933389476182501079229579859149935793942780794360050533843831777584601498666870319017194709750298676555543 : Int) * 1099511627776 ≤ (307006559394 : Int) * 634051266044514144070616126292043383807247839447914665872558053969016520438838025921277486630891147077599674403803371446010236632150936902777106103009280000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G038082P06LogY * q11EdgeS005G038082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G038082P06LogY * q11EdgeS005G038082P06LogP6) / ((1 : Rat) - (q11EdgeS005G038082P06LogY ^ 2))))) + ((q11EdgeS005G038082P06LogUp - q11EdgeS005G038082P06LogDown) / q11EdgeS005G038082P06LogDown)) + ((q11EdgeS005G038082P06LogK : Rat) * L2.hi))) = N3.frac (307006559394) 1099511627776 := root129_rup_cert (307006559394 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G038082P06LogPositive.lo = N3.frac (307006559361) (1099511627776) := by simp only [q11EdgeS005G038082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G038082P06LogPositive.hi = N3.frac (153503279697) (549755813888) := by simp only [q11EdgeS005G038082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (307006559361 : Int) * 1099511627776 = (307006559361 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G038082P06LogY * q11EdgeS005G038082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G038082P06LogY * q11EdgeS005G038082P06LogP6) / ((1 : Rat) - (q11EdgeS005G038082P06LogY ^ 2))))) + ((q11EdgeS005G038082P06LogK : Rat) * L2.lo))) = q11EdgeS005G038082P06LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (307006559394 : Int) * 549755813888 = (153503279697 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G038082P06LogY * q11EdgeS005G038082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G038082P06LogY * q11EdgeS005G038082P06LogP6) / ((1 : Rat) - (q11EdgeS005G038082P06LogY ^ 2))))) + ((q11EdgeS005G038082P06LogUp - q11EdgeS005G038082P06LogDown) / q11EdgeS005G038082P06LogDown)) + ((q11EdgeS005G038082P06LogK : Rat) * L2.hi))) = q11EdgeS005G038082P06LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G038082P06LogValue : QI := ⟨((307006559361 : Rat) / 1099511627776), ((153503279697 : Rat) / 549755813888)⟩
theorem q11EdgeS005G038082P06LogValue_exact : logI q11EdgeS005G038082P06LogArgument = q11EdgeS005G038082P06LogValue := by
  refine q11LogI082_exact q11EdgeS005G038082P06LogArgument q11EdgeS005G038082P06LogK q11EdgeS005G038082P06LogPositive q11EdgeS005G038082P06LogValue q11EdgeS005G038082P06LogK_exact q11EdgeS005G038082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082P06LogArgument = N3.frac (1125516558988263243376314950054189162297315704321) (851310165217739393686262233285359973758025000000) := by simp only [q11EdgeS005G038082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (851310165217739393686262233285359973758025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 851310165217739393686262233285359973758025000000 < (1125516558988263243376314950054189162297315704321 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G038082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G038082P06LogPositive.lo = N3.frac (307006559361) (1099511627776) := by simp only [q11EdgeS005G038082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G038082P06LogPositive.hi = N3.frac (153503279697) (549755813888) := by simp only [q11EdgeS005G038082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G038082P06LogValue.lo = N3.frac (307006559361) (1099511627776) := by simp only [q11EdgeS005G038082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G038082P06LogValue.hi = N3.frac (153503279697) (549755813888) := by simp only [q11EdgeS005G038082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (307006559361 : Int) * 1099511627776 = (307006559361 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G038082P06LogPositive.lo = q11EdgeS005G038082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (153503279697 : Int) * 549755813888 = (153503279697 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G038082P06LogPositive.hi = q11EdgeS005G038082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G038082P06AtanMagnitude : Rat := ((1058053198281630626832639 : Rat) / 77717363531425000000000)
def q11EdgeS005G038082P06AtanReduced : Rat := ((77717363531425000000000 : Rat) / 1058053198281630626832639)
def q11EdgeS005G038082P06AtanRatio : Rat := ((77717363531425000000000 : Rat) / 1058053198281630626832639)
def q11EdgeS005G038082P06AtanDown : Rat := ((40381308341 : Rat) / 549755813888)
def q11EdgeS005G038082P06AtanUp : Rat := ((80762616683 : Rat) / 1099511627776)
def q11EdgeS005G038082P06AtanIndex : Nat := 0
theorem q11EdgeS005G038082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G038082P06AtanArgument = q11EdgeS005G038082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS005G038082P06AtanArgument = N3.frac (-1058053198281630626832639) (77717363531425000000000) := by simp only [q11EdgeS005G038082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (77717363531425000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-1058053198281630626832639 : Int) * 1 < (0 : Int) * 77717363531425000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G038082P06AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G038082P06AtanArgument) = N3.frac (1058053198281630626832639) (77717363531425000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-1058053198281630626832639) (77717363531425000000000))
  have hBridge8 : q11EdgeS005G038082P06AtanMagnitude = N3.frac (1058053198281630626832639) (77717363531425000000000) := by simp only [q11EdgeS005G038082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (77717363531425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (77717363531425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1058053198281630626832639 : Int) * 77717363531425000000000 = (1058053198281630626832639 : Int) * 77717363531425000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G038082P06AtanArgument) = q11EdgeS005G038082P06AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G038082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS005G038082P06AtanMagnitude = q11EdgeS005G038082P06AtanReduced := by
  have hBridge1 : q11EdgeS005G038082P06AtanMagnitude = N3.frac (1058053198281630626832639) (77717363531425000000000) := by simp only [q11EdgeS005G038082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (77717363531425000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 77717363531425000000000 < (1058053198281630626832639 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G038082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (77717363531425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1058053198281630626832639 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1058053198281630626832639 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 77717363531425000000000 * (1058053198281630626832639 : Int) = (77717363531425000000000 : Int) * 1 * (1058053198281630626832639 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G038082P06AtanMagnitude) = N3.frac (77717363531425000000000) (1058053198281630626832639) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G038082P06AtanReduced = N3.frac (77717363531425000000000) (1058053198281630626832639) := by simp only [q11EdgeS005G038082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (1058053198281630626832639 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1058053198281630626832639 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (77717363531425000000000 : Int) * 1058053198281630626832639 = (77717363531425000000000 : Int) * 1058053198281630626832639 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G038082P06AtanMagnitude) = q11EdgeS005G038082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G038082P06AtanIndex_exact : atIdx q11EdgeS005G038082P06AtanReduced = q11EdgeS005G038082P06AtanIndex := by
  have hBridge1 : q11EdgeS005G038082P06AtanReduced = N3.frac (77717363531425000000000) (1058053198281630626832639) := by simp only [q11EdgeS005G038082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1058053198281630626832639 : Int) := by decide +kernel
  have hInt11 : 0 < (8 : Int) := by decide +kernel
  have hInt12 : (77717363531425000000000 : Int) * 8 < (1 : Int) * 1058053198281630626832639 := by decide +kernel
  have hBridge13 : q11EdgeS005G038082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS005G038082P06AtanIndex]
theorem q11EdgeS005G038082P06AtanRatio_exact : (q11EdgeS005G038082P06AtanReduced - (q11EdgeS005G038082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS005G038082P06AtanReduced * ((q11EdgeS005G038082P06AtanIndex : Rat) / 4)) = q11EdgeS005G038082P06AtanRatio := by
  have hBridge1 : q11EdgeS005G038082P06AtanReduced = N3.frac (77717363531425000000000) (1058053198281630626832639) := by simp only [q11EdgeS005G038082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS005G038082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS005G038082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS005G038082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G038082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1058053198281630626832639 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1058053198281630626832639 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((77717363531425000000000 : Int) * 1 - (0 : Int) * 1058053198281630626832639) * (1058053198281630626832639 : Int) = (77717363531425000000000 : Int) * 1058053198281630626832639 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeS005G038082P06AtanReduced - ((q11EdgeS005G038082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (77717363531425000000000) (1058053198281630626832639) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1058053198281630626832639 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (77717363531425000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1058053198281630626832639 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeS005G038082P06AtanReduced * ((q11EdgeS005G038082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G038082P06AtanReduced * ((q11EdgeS005G038082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1058053198281630626832639 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1058053198281630626832639 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (77717363531425000000000 : Int) * 1 * (1058053198281630626832639 : Int) = (77717363531425000000000 : Int) * 1058053198281630626832639 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G038082P06AtanReduced - ((q11EdgeS005G038082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G038082P06AtanReduced * ((q11EdgeS005G038082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (77717363531425000000000) (1058053198281630626832639) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G038082P06AtanRatio = N3.frac (77717363531425000000000) (1058053198281630626832639) := by simp only [q11EdgeS005G038082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1058053198281630626832639 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1058053198281630626832639 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (77717363531425000000000 : Int) * 1058053198281630626832639 = (77717363531425000000000 : Int) * 1058053198281630626832639 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G038082P06AtanReduced - ((q11EdgeS005G038082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G038082P06AtanReduced * ((q11EdgeS005G038082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G038082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G038082P06AtanDown_exact : rdn q11EdgeS005G038082P06AtanRatio = q11EdgeS005G038082P06AtanDown := by
  have hBridge1 : q11EdgeS005G038082P06AtanRatio = N3.frac (77717363531425000000000) (1058053198281630626832639) := by simp only [q11EdgeS005G038082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1058053198281630626832639 : Nat) := by decide +kernel
  have hInt3 : (80762616682 : Int) * 1058053198281630626832639 ≤ (77717363531425000000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (77717363531425000000000 : Int) * 1099511627776 < ((80762616682 : Int)+1) * 1058053198281630626832639 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G038082P06AtanRatio) = N3.frac (80762616682) 1099511627776 := root129_rdn_cert (80762616682 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G038082P06AtanDown = N3.frac (40381308341) (549755813888) := by simp only [q11EdgeS005G038082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (80762616682 : Int) * 549755813888 = (40381308341 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G038082P06AtanRatio) = q11EdgeS005G038082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G038082P06AtanUp_exact : rup q11EdgeS005G038082P06AtanRatio = q11EdgeS005G038082P06AtanUp := by
  have hBridge1 : q11EdgeS005G038082P06AtanRatio = N3.frac (77717363531425000000000) (1058053198281630626832639) := by simp only [q11EdgeS005G038082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1058053198281630626832639 : Nat) := by decide +kernel
  have hInt3 : ((80762616683 : Int)-1) * 1058053198281630626832639 < (77717363531425000000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (77717363531425000000000 : Int) * 1099511627776 ≤ (80762616683 : Int) * 1058053198281630626832639 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G038082P06AtanRatio) = N3.frac (80762616683) 1099511627776 := root129_rup_cert (80762616683 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G038082P06AtanUp = N3.frac (80762616683) (1099511627776) := by simp only [q11EdgeS005G038082P06AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (80762616683 : Int) * 1099511627776 = (80762616683 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G038082P06AtanRatio) = q11EdgeS005G038082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G038082P06AtanH0 : Rat := ((792920458186288716556905938139738914651094822274583519786545604381071891249049990111870573911332595999261804184452996247 : Rat) / (315 * 2 ^ 390))
def q11EdgeS005G038082P06AtanH1 : Rat := ((873263224922223817958719208896918646753999885701164708868287529842412436451118655271973237573873 : Rat) / (315 * 2 ^ 312))
def q11EdgeS005G038082P06AtanH2 : Rat := ((1732565338967287755482167246983557190154522293707944148252144818307679047 : Rat) / (315 * 2 ^ 234))
def q11EdgeS005G038082P06AtanH3 : Rat := ((818660063741680875638324831639484588054366299789 : Rat) / (63 * 2 ^ 156))
def q11EdgeS005G038082P06AtanH4 : Rat := ((300897286670022907717405 : Rat) / (9 * 2 ^ 78))
def q11EdgeS005G038082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G038082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G038082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G038082P06AtanP1 : Rat := ((1630650063330916172281 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G038082P06AtanP2 : Rat := ((2659019629041120923464968520483108472742961 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G038082P06AtanP3 : Rat := ((4335930526494053061101101378561484959906573138173163474906064041 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G038082P06AtanP4 : Rat := ((7070385387625980326313606910009959782592104918819810659520909629611476291483175047521 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G038082P06AtanP5 : Rat := ((11529324380106289108564747536818886391978650104018264433662446820745082044144388942247339970861339597965401 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G038082P06AtanP6 : Rat := ((18800293530582996174428105706234217823207057486754912926197454792682574890157896904275692543519653692798204386833028914393249681 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G038082P06AtanH6_exact : hsum (-q11EdgeS005G038082P06AtanDown ^ 2) 6 0 = q11EdgeS005G038082P06AtanH6 := by
  have hBridge1 : q11EdgeS005G038082P06AtanDown = N3.frac (40381308341) (549755813888) := by simp only [q11EdgeS005G038082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40381308341 : Int) * (40381308341 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1630650063330916172281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G038082P06AtanDown * q11EdgeS005G038082P06AtanDown) = N3.frac (1630650063330916172281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P06AtanDown ^ 2) = (q11EdgeS005G038082P06AtanDown * q11EdgeS005G038082P06AtanDown) := pow_two q11EdgeS005G038082P06AtanDown
  have hBridge8 : (q11EdgeS005G038082P06AtanDown ^ 2) = N3.frac (1630650063330916172281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082P06AtanDown ^ 2)) = N3.frac (-1630650063330916172281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1630650063330916172281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082P06AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G038082P06AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G038082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G038082P06AtanH5_exact : hsum (-q11EdgeS005G038082P06AtanDown ^ 2) 5 1 = q11EdgeS005G038082P06AtanH5 := by
  have hBridge1 : q11EdgeS005G038082P06AtanDown = N3.frac (40381308341) (549755813888) := by simp only [q11EdgeS005G038082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40381308341 : Int) * (40381308341 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1630650063330916172281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G038082P06AtanDown * q11EdgeS005G038082P06AtanDown) = N3.frac (1630650063330916172281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P06AtanDown ^ 2) = (q11EdgeS005G038082P06AtanDown * q11EdgeS005G038082P06AtanDown) := pow_two q11EdgeS005G038082P06AtanDown
  have hBridge8 : (q11EdgeS005G038082P06AtanDown ^ 2) = N3.frac (1630650063330916172281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082P06AtanDown ^ 2)) = N3.frac (-1630650063330916172281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1630650063330916172281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082P06AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G038082P06AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G038082P06AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G038082P06AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-1630650063330916172281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G038082P06AtanDown ^ 2)) * q11EdgeS005G038082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G038082P06AtanDown ^ 2)) * q11EdgeS005G038082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G038082P06AtanDown ^ 2)) * q11EdgeS005G038082P06AtanH6)) = q11EdgeS005G038082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G038082P06AtanDown ^ 2) 5 0 q11EdgeS005G038082P06AtanH6 q11EdgeS005G038082P06AtanH5 q11EdgeS005G038082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_37182f67ea19908d : q11EdgeS005G038082P06AtanH4 = N3.frac (300897286670022907717405) (((9 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G038082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P06AtanH4_exact : hsum (-q11EdgeS005G038082P06AtanDown ^ 2) 4 2 = q11EdgeS005G038082P06AtanH4 := by
  have hBridge1 : q11EdgeS005G038082P06AtanDown = N3.frac (40381308341) (549755813888) := by simp only [q11EdgeS005G038082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40381308341 : Int) * (40381308341 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1630650063330916172281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G038082P06AtanDown * q11EdgeS005G038082P06AtanDown) = N3.frac (1630650063330916172281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P06AtanDown ^ 2) = (q11EdgeS005G038082P06AtanDown * q11EdgeS005G038082P06AtanDown) := pow_two q11EdgeS005G038082P06AtanDown
  have hBridge8 : (q11EdgeS005G038082P06AtanDown ^ 2) = N3.frac (1630650063330916172281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082P06AtanDown ^ 2)) = N3.frac (-1630650063330916172281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1630650063330916172281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082P06AtanH4 = N3.frac (300897286670022907717405) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_37182f67ea19908d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G038082P06AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G038082P06AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-1630650063330916172281 : Int) * (1 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (-148240914848265106571 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G038082P06AtanDown ^ 2)) * q11EdgeS005G038082P06AtanH5) = N3.frac (-148240914848265106571) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 78 : Nat) : Int) + (-148240914848265106571 : Int) * 9) * (((9 * 2 ^ 78 : Nat) : Int) : Int) = (300897286670022907717405 : Int) * 9 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G038082P06AtanDown ^ 2)) * q11EdgeS005G038082P06AtanH5)) = N3.frac (300897286670022907717405) (((9 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (300897286670022907717405 : Int) * ((9 * 2 ^ 78 : Nat) : Int) = (300897286670022907717405 : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G038082P06AtanDown ^ 2)) * q11EdgeS005G038082P06AtanH5)) = q11EdgeS005G038082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G038082P06AtanDown ^ 2) 4 1 q11EdgeS005G038082P06AtanH5 q11EdgeS005G038082P06AtanH4 q11EdgeS005G038082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a2e3e656f0eddcf1 : q11EdgeS005G038082P06AtanH3 = N3.frac (818660063741680875638324831639484588054366299789) (((63 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G038082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P06AtanH3_exact : hsum (-q11EdgeS005G038082P06AtanDown ^ 2) 3 3 = q11EdgeS005G038082P06AtanH3 := by
  have hBridge1 : q11EdgeS005G038082P06AtanDown = N3.frac (40381308341) (549755813888) := by simp only [q11EdgeS005G038082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40381308341 : Int) * (40381308341 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1630650063330916172281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G038082P06AtanDown * q11EdgeS005G038082P06AtanDown) = N3.frac (1630650063330916172281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P06AtanDown ^ 2) = (q11EdgeS005G038082P06AtanDown * q11EdgeS005G038082P06AtanDown) := pow_two q11EdgeS005G038082P06AtanDown
  have hBridge8 : (q11EdgeS005G038082P06AtanDown ^ 2) = N3.frac (1630650063330916172281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082P06AtanDown ^ 2)) = N3.frac (-1630650063330916172281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1630650063330916172281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082P06AtanH3 = N3.frac (818660063741680875638324831639484588054366299789) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a2e3e656f0eddcf1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G038082P06AtanH4 = N3.frac (300897286670022907717405) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_37182f67ea19908d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-1630650063330916172281 : Int) * (300897286670022907717405 : Int) * (((9 * 2 ^ 156 : Nat) : Int) : Int) = (-490658179564573693035412394774944357442250805 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G038082P06AtanDown ^ 2)) * q11EdgeS005G038082P06AtanH4) = N3.frac (-490658179564573693035412394774944357442250805) (((9 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 156 : Nat) : Int) + (-490658179564573693035412394774944357442250805 : Int) * 7) * (((63 * 2 ^ 156 : Nat) : Int) : Int) = (818660063741680875638324831639484588054366299789 : Int) * 7 * ((9 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G038082P06AtanDown ^ 2)) * q11EdgeS005G038082P06AtanH4)) = N3.frac (818660063741680875638324831639484588054366299789) (((63 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (818660063741680875638324831639484588054366299789 : Int) * ((63 * 2 ^ 156 : Nat) : Int) = (818660063741680875638324831639484588054366299789 : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G038082P06AtanDown ^ 2)) * q11EdgeS005G038082P06AtanH4)) = q11EdgeS005G038082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G038082P06AtanDown ^ 2) 3 2 q11EdgeS005G038082P06AtanH4 q11EdgeS005G038082P06AtanH3 q11EdgeS005G038082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_28d918009fc8fe1e : q11EdgeS005G038082P06AtanH2 = N3.frac (1732565338967287755482167246983557190154522293707944148252144818307679047) (((315 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G038082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P06AtanH2_exact : hsum (-q11EdgeS005G038082P06AtanDown ^ 2) 2 4 = q11EdgeS005G038082P06AtanH2 := by
  have hBridge1 : q11EdgeS005G038082P06AtanDown = N3.frac (40381308341) (549755813888) := by simp only [q11EdgeS005G038082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40381308341 : Int) * (40381308341 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1630650063330916172281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G038082P06AtanDown * q11EdgeS005G038082P06AtanDown) = N3.frac (1630650063330916172281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P06AtanDown ^ 2) = (q11EdgeS005G038082P06AtanDown * q11EdgeS005G038082P06AtanDown) := pow_two q11EdgeS005G038082P06AtanDown
  have hBridge8 : (q11EdgeS005G038082P06AtanDown ^ 2) = N3.frac (1630650063330916172281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082P06AtanDown ^ 2)) = N3.frac (-1630650063330916172281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1630650063330916172281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082P06AtanH2 = N3.frac (1732565338967287755482167246983557190154522293707944148252144818307679047) (((315 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_28d918009fc8fe1e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G038082P06AtanH3 = N3.frac (818660063741680875638324831639484588054366299789) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a2e3e656f0eddcf1
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-1630650063330916172281 : Int) * (818660063741680875638324831639484588054366299789 : Int) * (((63 * 2 ^ 234 : Nat) : Int) : Int) = (-1334948084786863790278246062050644772631433455798652729762257217948709 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G038082P06AtanDown ^ 2)) * q11EdgeS005G038082P06AtanH3) = N3.frac (-1334948084786863790278246062050644772631433455798652729762257217948709) (((63 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((63 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 234 : Nat) : Int) + (-1334948084786863790278246062050644772631433455798652729762257217948709 : Int) * 5) * (((315 * 2 ^ 234 : Nat) : Int) : Int) = (1732565338967287755482167246983557190154522293707944148252144818307679047 : Int) * 5 * ((63 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G038082P06AtanDown ^ 2)) * q11EdgeS005G038082P06AtanH3)) = N3.frac (1732565338967287755482167246983557190154522293707944148252144818307679047) (((315 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (1732565338967287755482167246983557190154522293707944148252144818307679047 : Int) * ((315 * 2 ^ 234 : Nat) : Int) = (1732565338967287755482167246983557190154522293707944148252144818307679047 : Int) * ((315 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G038082P06AtanDown ^ 2)) * q11EdgeS005G038082P06AtanH3)) = q11EdgeS005G038082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G038082P06AtanDown ^ 2) 2 3 q11EdgeS005G038082P06AtanH3 q11EdgeS005G038082P06AtanH2 q11EdgeS005G038082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d5da78021ff0d303 : q11EdgeS005G038082P06AtanH1 = N3.frac (873263224922223817958719208896918646753999885701164708868287529842412436451118655271973237573873) (((315 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G038082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P06AtanH1_exact : hsum (-q11EdgeS005G038082P06AtanDown ^ 2) 1 5 = q11EdgeS005G038082P06AtanH1 := by
  have hBridge1 : q11EdgeS005G038082P06AtanDown = N3.frac (40381308341) (549755813888) := by simp only [q11EdgeS005G038082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40381308341 : Int) * (40381308341 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1630650063330916172281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G038082P06AtanDown * q11EdgeS005G038082P06AtanDown) = N3.frac (1630650063330916172281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P06AtanDown ^ 2) = (q11EdgeS005G038082P06AtanDown * q11EdgeS005G038082P06AtanDown) := pow_two q11EdgeS005G038082P06AtanDown
  have hBridge8 : (q11EdgeS005G038082P06AtanDown ^ 2) = N3.frac (1630650063330916172281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082P06AtanDown ^ 2)) = N3.frac (-1630650063330916172281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1630650063330916172281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082P06AtanH1 = N3.frac (873263224922223817958719208896918646753999885701164708868287529842412436451118655271973237573873) (((315 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d5da78021ff0d303
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G038082P06AtanH2 = N3.frac (1732565338967287755482167246983557190154522293707944148252144818307679047) (((315 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_28d918009fc8fe1e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-1630650063330916172281 : Int) * (1732565338967287755482167246983557190154522293707944148252144818307679047 : Int) * (((315 * 2 ^ 312 : Nat) : Int) : Int) = (-2825207779711958023613912774186712751015641046681153805303754615919872951097195323382305896207 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((315 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G038082P06AtanDown ^ 2)) * q11EdgeS005G038082P06AtanH2) = N3.frac (-2825207779711958023613912774186712751015641046681153805303754615919872951097195323382305896207) (((315 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 312 : Nat) : Int) + (-2825207779711958023613912774186712751015641046681153805303754615919872951097195323382305896207 : Int) * 3) * (((315 * 2 ^ 312 : Nat) : Int) : Int) = (873263224922223817958719208896918646753999885701164708868287529842412436451118655271973237573873 : Int) * 3 * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G038082P06AtanDown ^ 2)) * q11EdgeS005G038082P06AtanH2)) = N3.frac (873263224922223817958719208896918646753999885701164708868287529842412436451118655271973237573873) (((315 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (873263224922223817958719208896918646753999885701164708868287529842412436451118655271973237573873 : Int) * ((315 * 2 ^ 312 : Nat) : Int) = (873263224922223817958719208896918646753999885701164708868287529842412436451118655271973237573873 : Int) * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G038082P06AtanDown ^ 2)) * q11EdgeS005G038082P06AtanH2)) = q11EdgeS005G038082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G038082P06AtanDown ^ 2) 1 4 q11EdgeS005G038082P06AtanH2 q11EdgeS005G038082P06AtanH1 q11EdgeS005G038082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7d2ee43b4304777f : q11EdgeS005G038082P06AtanH0 = N3.frac (792920458186288716556905938139738914651094822274583519786545604381071891249049990111870573911332595999261804184452996247) (((315 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G038082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P06AtanH0_exact : hsum (-q11EdgeS005G038082P06AtanDown ^ 2) 0 6 = q11EdgeS005G038082P06AtanH0 := by
  have hBridge1 : q11EdgeS005G038082P06AtanDown = N3.frac (40381308341) (549755813888) := by simp only [q11EdgeS005G038082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40381308341 : Int) * (40381308341 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1630650063330916172281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G038082P06AtanDown * q11EdgeS005G038082P06AtanDown) = N3.frac (1630650063330916172281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P06AtanDown ^ 2) = (q11EdgeS005G038082P06AtanDown * q11EdgeS005G038082P06AtanDown) := pow_two q11EdgeS005G038082P06AtanDown
  have hBridge8 : (q11EdgeS005G038082P06AtanDown ^ 2) = N3.frac (1630650063330916172281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082P06AtanDown ^ 2)) = N3.frac (-1630650063330916172281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1630650063330916172281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082P06AtanH0 = N3.frac (792920458186288716556905938139738914651094822274583519786545604381071891249049990111870573911332595999261804184452996247) (((315 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7d2ee43b4304777f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G038082P06AtanH1 = N3.frac (873263224922223817958719208896918646753999885701164708868287529842412436451118655271973237573873) (((315 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d5da78021ff0d303
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-1630650063330916172281 : Int) * (873263224922223817958719208896918646753999885701164708868287529842412436451118655271973237573873 : Int) * (((315 * 2 ^ 390 : Nat) : Int) : Int) = (-1423986733023984362639510279156339659312721417999885039291990648521859664333775814241033787147303319399816100132414313 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G038082P06AtanDown ^ 2)) * q11EdgeS005G038082P06AtanH1) = N3.frac (-1423986733023984362639510279156339659312721417999885039291990648521859664333775814241033787147303319399816100132414313) (((315 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 390 : Nat) : Int) + (-1423986733023984362639510279156339659312721417999885039291990648521859664333775814241033787147303319399816100132414313 : Int) * 1) * (((315 * 2 ^ 390 : Nat) : Int) : Int) = (792920458186288716556905938139738914651094822274583519786545604381071891249049990111870573911332595999261804184452996247 : Int) * 1 * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G038082P06AtanDown ^ 2)) * q11EdgeS005G038082P06AtanH1)) = N3.frac (792920458186288716556905938139738914651094822274583519786545604381071891249049990111870573911332595999261804184452996247) (((315 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (792920458186288716556905938139738914651094822274583519786545604381071891249049990111870573911332595999261804184452996247 : Int) * ((315 * 2 ^ 390 : Nat) : Int) = (792920458186288716556905938139738914651094822274583519786545604381071891249049990111870573911332595999261804184452996247 : Int) * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G038082P06AtanDown ^ 2)) * q11EdgeS005G038082P06AtanH1)) = q11EdgeS005G038082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G038082P06AtanDown ^ 2) 0 5 q11EdgeS005G038082P06AtanH1 q11EdgeS005G038082P06AtanH0 q11EdgeS005G038082P06AtanH1_exact hBridge33
theorem q11EdgeS005G038082P06AtanP0_exact : (q11EdgeS005G038082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G038082P06AtanP0 := by
  have hBridge1 : q11EdgeS005G038082P06AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G038082P06AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G038082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_35545de39045e44e : q11EdgeS005G038082P06AtanP1 = N3.frac (1630650063330916172281) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G038082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P06AtanP1_exact : (q11EdgeS005G038082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G038082P06AtanP1 := by
  have hBridge1 : q11EdgeS005G038082P06AtanP1 = N3.frac (1630650063330916172281) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_35545de39045e44e
  have hBridge2 : q11EdgeS005G038082P06AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G038082P06AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082P06AtanDown = N3.frac (40381308341) (549755813888) := by simp only [q11EdgeS005G038082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40381308341 : Int) * (40381308341 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1630650063330916172281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G038082P06AtanDown * q11EdgeS005G038082P06AtanDown) = N3.frac (1630650063330916172281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P06AtanDown ^ 2) = (q11EdgeS005G038082P06AtanDown * q11EdgeS005G038082P06AtanDown) := pow_two q11EdgeS005G038082P06AtanDown
  have hBridge10 : (q11EdgeS005G038082P06AtanDown ^ 2) = N3.frac (1630650063330916172281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1630650063330916172281 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1630650063330916172281 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G038082P06AtanP0 * (q11EdgeS005G038082P06AtanDown ^ 2)) = N3.frac (1630650063330916172281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1630650063330916172281 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1630650063330916172281 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G038082P06AtanP0 * (q11EdgeS005G038082P06AtanDown ^ 2)) = q11EdgeS005G038082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P06AtanDown ^ 2) 0 q11EdgeS005G038082P06AtanP0 q11EdgeS005G038082P06AtanP1 q11EdgeS005G038082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7e0123f1d651ec22 : q11EdgeS005G038082P06AtanP2 = N3.frac (2659019629041120923464968520483108472742961) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G038082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P06AtanP2_exact : (q11EdgeS005G038082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G038082P06AtanP2 := by
  have hBridge1 : q11EdgeS005G038082P06AtanP2 = N3.frac (2659019629041120923464968520483108472742961) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7e0123f1d651ec22
  have hBridge2 : q11EdgeS005G038082P06AtanP1 = N3.frac (1630650063330916172281) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_35545de39045e44e
  have hBridge3 : q11EdgeS005G038082P06AtanDown = N3.frac (40381308341) (549755813888) := by simp only [q11EdgeS005G038082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40381308341 : Int) * (40381308341 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1630650063330916172281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G038082P06AtanDown * q11EdgeS005G038082P06AtanDown) = N3.frac (1630650063330916172281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P06AtanDown ^ 2) = (q11EdgeS005G038082P06AtanDown * q11EdgeS005G038082P06AtanDown) := pow_two q11EdgeS005G038082P06AtanDown
  have hBridge10 : (q11EdgeS005G038082P06AtanDown ^ 2) = N3.frac (1630650063330916172281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1630650063330916172281 : Int) * (1630650063330916172281 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (2659019629041120923464968520483108472742961 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G038082P06AtanP1 * (q11EdgeS005G038082P06AtanDown ^ 2)) = N3.frac (2659019629041120923464968520483108472742961) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2659019629041120923464968520483108472742961 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (2659019629041120923464968520483108472742961 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G038082P06AtanP1 * (q11EdgeS005G038082P06AtanDown ^ 2)) = q11EdgeS005G038082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P06AtanDown ^ 2) 1 q11EdgeS005G038082P06AtanP1 q11EdgeS005G038082P06AtanP2 q11EdgeS005G038082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1f23521e34f8850b : q11EdgeS005G038082P06AtanP3 = N3.frac (4335930526494053061101101378561484959906573138173163474906064041) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G038082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P06AtanP3_exact : (q11EdgeS005G038082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G038082P06AtanP3 := by
  have hBridge1 : q11EdgeS005G038082P06AtanP3 = N3.frac (4335930526494053061101101378561484959906573138173163474906064041) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1f23521e34f8850b
  have hBridge2 : q11EdgeS005G038082P06AtanP2 = N3.frac (2659019629041120923464968520483108472742961) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7e0123f1d651ec22
  have hBridge3 : q11EdgeS005G038082P06AtanDown = N3.frac (40381308341) (549755813888) := by simp only [q11EdgeS005G038082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40381308341 : Int) * (40381308341 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1630650063330916172281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G038082P06AtanDown * q11EdgeS005G038082P06AtanDown) = N3.frac (1630650063330916172281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P06AtanDown ^ 2) = (q11EdgeS005G038082P06AtanDown * q11EdgeS005G038082P06AtanDown) := pow_two q11EdgeS005G038082P06AtanDown
  have hBridge10 : (q11EdgeS005G038082P06AtanDown ^ 2) = N3.frac (1630650063330916172281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2659019629041120923464968520483108472742961 : Int) * (1630650063330916172281 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (4335930526494053061101101378561484959906573138173163474906064041 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G038082P06AtanP2 * (q11EdgeS005G038082P06AtanDown ^ 2)) = N3.frac (4335930526494053061101101378561484959906573138173163474906064041) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4335930526494053061101101378561484959906573138173163474906064041 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (4335930526494053061101101378561484959906573138173163474906064041 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G038082P06AtanP2 * (q11EdgeS005G038082P06AtanDown ^ 2)) = q11EdgeS005G038082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P06AtanDown ^ 2) 2 q11EdgeS005G038082P06AtanP2 q11EdgeS005G038082P06AtanP3 q11EdgeS005G038082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f7bc8abc83479e84 : q11EdgeS005G038082P06AtanP4 = N3.frac (7070385387625980326313606910009959782592104918819810659520909629611476291483175047521) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G038082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P06AtanP4_exact : (q11EdgeS005G038082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G038082P06AtanP4 := by
  have hBridge1 : q11EdgeS005G038082P06AtanP4 = N3.frac (7070385387625980326313606910009959782592104918819810659520909629611476291483175047521) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f7bc8abc83479e84
  have hBridge2 : q11EdgeS005G038082P06AtanP3 = N3.frac (4335930526494053061101101378561484959906573138173163474906064041) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1f23521e34f8850b
  have hBridge3 : q11EdgeS005G038082P06AtanDown = N3.frac (40381308341) (549755813888) := by simp only [q11EdgeS005G038082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40381308341 : Int) * (40381308341 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1630650063330916172281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G038082P06AtanDown * q11EdgeS005G038082P06AtanDown) = N3.frac (1630650063330916172281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P06AtanDown ^ 2) = (q11EdgeS005G038082P06AtanDown * q11EdgeS005G038082P06AtanDown) := pow_two q11EdgeS005G038082P06AtanDown
  have hBridge10 : (q11EdgeS005G038082P06AtanDown ^ 2) = N3.frac (1630650063330916172281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4335930526494053061101101378561484959906573138173163474906064041 : Int) * (1630650063330916172281 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (7070385387625980326313606910009959782592104918819810659520909629611476291483175047521 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G038082P06AtanP3 * (q11EdgeS005G038082P06AtanDown ^ 2)) = N3.frac (7070385387625980326313606910009959782592104918819810659520909629611476291483175047521) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7070385387625980326313606910009959782592104918819810659520909629611476291483175047521 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (7070385387625980326313606910009959782592104918819810659520909629611476291483175047521 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G038082P06AtanP3 * (q11EdgeS005G038082P06AtanDown ^ 2)) = q11EdgeS005G038082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P06AtanDown ^ 2) 3 q11EdgeS005G038082P06AtanP3 q11EdgeS005G038082P06AtanP4 q11EdgeS005G038082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6c649e71a1fa3cf7 : q11EdgeS005G038082P06AtanP5 = N3.frac (11529324380106289108564747536818886391978650104018264433662446820745082044144388942247339970861339597965401) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G038082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P06AtanP5_exact : (q11EdgeS005G038082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G038082P06AtanP5 := by
  have hBridge1 : q11EdgeS005G038082P06AtanP5 = N3.frac (11529324380106289108564747536818886391978650104018264433662446820745082044144388942247339970861339597965401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6c649e71a1fa3cf7
  have hBridge2 : q11EdgeS005G038082P06AtanP4 = N3.frac (7070385387625980326313606910009959782592104918819810659520909629611476291483175047521) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f7bc8abc83479e84
  have hBridge3 : q11EdgeS005G038082P06AtanDown = N3.frac (40381308341) (549755813888) := by simp only [q11EdgeS005G038082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40381308341 : Int) * (40381308341 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1630650063330916172281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G038082P06AtanDown * q11EdgeS005G038082P06AtanDown) = N3.frac (1630650063330916172281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P06AtanDown ^ 2) = (q11EdgeS005G038082P06AtanDown * q11EdgeS005G038082P06AtanDown) := pow_two q11EdgeS005G038082P06AtanDown
  have hBridge10 : (q11EdgeS005G038082P06AtanDown ^ 2) = N3.frac (1630650063330916172281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7070385387625980326313606910009959782592104918819810659520909629611476291483175047521 : Int) * (1630650063330916172281 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (11529324380106289108564747536818886391978650104018264433662446820745082044144388942247339970861339597965401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G038082P06AtanP4 * (q11EdgeS005G038082P06AtanDown ^ 2)) = N3.frac (11529324380106289108564747536818886391978650104018264433662446820745082044144388942247339970861339597965401) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11529324380106289108564747536818886391978650104018264433662446820745082044144388942247339970861339597965401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (11529324380106289108564747536818886391978650104018264433662446820745082044144388942247339970861339597965401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G038082P06AtanP4 * (q11EdgeS005G038082P06AtanDown ^ 2)) = q11EdgeS005G038082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P06AtanDown ^ 2) 4 q11EdgeS005G038082P06AtanP4 q11EdgeS005G038082P06AtanP5 q11EdgeS005G038082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_053cfc1d046e0f66 : q11EdgeS005G038082P06AtanP6 = N3.frac (18800293530582996174428105706234217823207057486754912926197454792682574890157896904275692543519653692798204386833028914393249681) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G038082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P06AtanP6_exact : (q11EdgeS005G038082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G038082P06AtanP6 := by
  have hBridge1 : q11EdgeS005G038082P06AtanP6 = N3.frac (18800293530582996174428105706234217823207057486754912926197454792682574890157896904275692543519653692798204386833028914393249681) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_053cfc1d046e0f66
  have hBridge2 : q11EdgeS005G038082P06AtanP5 = N3.frac (11529324380106289108564747536818886391978650104018264433662446820745082044144388942247339970861339597965401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6c649e71a1fa3cf7
  have hBridge3 : q11EdgeS005G038082P06AtanDown = N3.frac (40381308341) (549755813888) := by simp only [q11EdgeS005G038082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40381308341 : Int) * (40381308341 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1630650063330916172281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G038082P06AtanDown * q11EdgeS005G038082P06AtanDown) = N3.frac (1630650063330916172281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P06AtanDown ^ 2) = (q11EdgeS005G038082P06AtanDown * q11EdgeS005G038082P06AtanDown) := pow_two q11EdgeS005G038082P06AtanDown
  have hBridge10 : (q11EdgeS005G038082P06AtanDown ^ 2) = N3.frac (1630650063330916172281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11529324380106289108564747536818886391978650104018264433662446820745082044144388942247339970861339597965401 : Int) * (1630650063330916172281 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (18800293530582996174428105706234217823207057486754912926197454792682574890157896904275692543519653692798204386833028914393249681 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G038082P06AtanP5 * (q11EdgeS005G038082P06AtanDown ^ 2)) = N3.frac (18800293530582996174428105706234217823207057486754912926197454792682574890157896904275692543519653692798204386833028914393249681) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18800293530582996174428105706234217823207057486754912926197454792682574890157896904275692543519653692798204386833028914393249681 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (18800293530582996174428105706234217823207057486754912926197454792682574890157896904275692543519653692798204386833028914393249681 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G038082P06AtanP5 * (q11EdgeS005G038082P06AtanDown ^ 2)) = q11EdgeS005G038082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P06AtanDown ^ 2) 5 q11EdgeS005G038082P06AtanP5 q11EdgeS005G038082P06AtanP6 q11EdgeS005G038082P06AtanP5_exact hBridge19
def q11EdgeS005G038082P06AtanSeries : QI := ⟨((125803586707042384783384720521673752990744164073161190768974321088368849896422794978027623585419139622460328604713552545005925808445515897511359170720688729 : Rat) / (4095 * 2 ^ 507)), ((125803586708603356269405107803292786340756349030789189484053826407664532227481071444097341691160740448982656817090417616362635795141420770216012050613278119 : Rat) / (4095 * 2 ^ 507))⟩
def q11EdgeS005G038082P06AtanShifted : QI := ⟨((125803586707042384783384720521673752990744164073161190768974321088368849896422794978027623585419139622460328604713552545005925808445515897511359170720688729 : Rat) / (4095 * 2 ^ 507)), ((125803586708603356269405107803292786340756349030789189484053826407664532227481071444097341691160740448982656817090417616362635795141420770216012050613278119 : Rat) / (4095 * 2 ^ 507))⟩
def q11EdgeS005G038082P06AtanPositive : QI := ⟨((49006233143606704627647302207654587789225758921006263229667957111110063211014706576007400607114423691080504525426097119184154860829269155413396480865272295162306173943861 : Rat) / (78105926513671875 * 2 ^ 507)), ((49006233143636477796108134601048929104742092548994578250671849643335964748553923313441331300919335722253455317173087221693038409727153797190542047154183081373590113402827 : Rat) / (78105926513671875 * 2 ^ 507))⟩
def q11EdgeS005G038082P06AtanValue : QI := ⟨((-1646490989127 : Rat) / 1099511627776), ((-1646490989125 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_3e156a35b1974841 : q11EdgeS005G038082P06AtanSeries.lo = N3.frac (125803586707042384783384720521673752990744164073161190768974321088368849896422794978027623585419139622460328604713552545005925808445515897511359170720688729) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G038082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6ff895560c4855ae : q11EdgeS005G038082P06AtanSeries.hi = N3.frac (125803586708603356269405107803292786340756349030789189484053826407664532227481071444097341691160740448982656817090417616362635795141420770216012050613278119) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G038082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P06AtanSeries_exact : atser q11EdgeS005G038082P06AtanRatio = q11EdgeS005G038082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G038082P06AtanRatio q11EdgeS005G038082P06AtanDown q11EdgeS005G038082P06AtanUp q11EdgeS005G038082P06AtanH0 q11EdgeS005G038082P06AtanP6 q11EdgeS005G038082P06AtanSeries
    q11EdgeS005G038082P06AtanDown_exact q11EdgeS005G038082P06AtanUp_exact q11EdgeS005G038082P06AtanH0_exact q11EdgeS005G038082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082P06AtanDown = N3.frac (40381308341) (549755813888) := by simp only [q11EdgeS005G038082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G038082P06AtanUp = N3.frac (80762616683) (1099511627776) := by simp only [q11EdgeS005G038082P06AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G038082P06AtanH0 = N3.frac (792920458186288716556905938139738914651094822274583519786545604381071891249049990111870573911332595999261804184452996247) (((315 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7d2ee43b4304777f
  have hBridge7 : q11EdgeS005G038082P06AtanP6 = N3.frac (18800293530582996174428105706234217823207057486754912926197454792682574890157896904275692543519653692798204386833028914393249681) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_053cfc1d046e0f66
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 549755813888 ≤ (40381308341 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G038082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (40381308341 : Int) * (792920458186288716556905938139738914651094822274583519786545604381071891249049990111870573911332595999261804184452996247 : Int) * (((315 * 2 ^ 429 : Nat) : Int) : Int) = (32019165511907522281733570560954669057762542451498552079857572553770264504615907274030446729398151953250173923156360479871422796227 : Int) * 549755813888 * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G038082P06AtanDown * q11EdgeS005G038082P06AtanH0) = N3.frac (32019165511907522281733570560954669057762542451498552079857572553770264504615907274030446729398151953250173923156360479871422796227) (((315 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (40381308341 : Int) * (18800293530582996174428105706234217823207057486754912926197454792682574890157896904275692543519653692798204386833028914393249681 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (759180449959779482011204755859985515883882013859962662369385998632723287177290241067646101871181697162423582435843381075082308297460889221 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G038082P06AtanDown * q11EdgeS005G038082P06AtanP6) = N3.frac (759180449959779482011204755859985515883882013859962662369385998632723287177290241067646101871181697162423582435843381075082308297460889221) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (759180449959779482011204755859985515883882013859962662369385998632723287177290241067646101871181697162423582435843381075082308297460889221 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (759180449959779482011204755859985515883882013859962662369385998632723287177290241067646101871181697162423582435843381075082308297460889221 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G038082P06AtanDown * q11EdgeS005G038082P06AtanP6) / (13 : Rat)) = N3.frac (759180449959779482011204755859985515883882013859962662369385998632723287177290241067646101871181697162423582435843381075082308297460889221) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : ((32019165511907522281733570560954669057762542451498552079857572553770264504615907274030446729398151953250173923156360479871422796227 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (759180449959779482011204755859985515883882013859962662369385998632723287177290241067646101871181697162423582435843381075082308297460889221 : Int) * ((315 * 2 ^ 429 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (125803586707042384783384720521673752990744164073161190768974321088368849896422794978027623585419139622460328604713552545005925808445515897511359170720688729 : Int) * ((315 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G038082P06AtanDown * q11EdgeS005G038082P06AtanH0) - ((q11EdgeS005G038082P06AtanDown * q11EdgeS005G038082P06AtanP6) / (13 : Rat))) = N3.frac (125803586707042384783384720521673752990744164073161190768974321088368849896422794978027623585419139622460328604713552545005925808445515897511359170720688729) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt37 : ((32019165511907522281733570560954669057762542451498552079857572553770264504615907274030446729398151953250173923156360479871422796227 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (759180449959779482011204755859985515883882013859962662369385998632723287177290241067646101871181697162423582435843381075082308297460889221 : Int) * ((315 * 2 ^ 429 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (125803586707042863067068195182747420049740355864036197614643052864846142609601933593698545278271012239504507449182764871862860389775593199365586571080897959 : Int) * ((315 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G038082P06AtanDown * q11EdgeS005G038082P06AtanH0) + ((q11EdgeS005G038082P06AtanDown * q11EdgeS005G038082P06AtanP6) / (13 : Rat))) = N3.frac (125803586707042863067068195182747420049740355864036197614643052864846142609601933593698545278271012239504507449182764871862860389775593199365586571080897959) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((80762616683 : Int) * 549755813888 - (40381308341 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge43 : (q11EdgeS005G038082P06AtanUp - q11EdgeS005G038082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt47 : ((125803586707042863067068195182747420049740355864036197614643052864846142609601933593698545278271012239504507449182764871862860389775593199365586571080897959 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 507 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (125803586708603356269405107803292786340756349030789189484053826407664532227481071444097341691160740448982656817090417616362635795141420770216012050613278119 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G038082P06AtanDown * q11EdgeS005G038082P06AtanH0) + ((q11EdgeS005G038082P06AtanDown * q11EdgeS005G038082P06AtanP6) / (13 : Rat))) + (q11EdgeS005G038082P06AtanUp - q11EdgeS005G038082P06AtanDown)) = N3.frac (125803586708603356269405107803292786340756349030789189484053826407664532227481071444097341691160740448982656817090417616362635795141420770216012050613278119) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G038082P06AtanSeries.lo = N3.frac (125803586707042384783384720521673752990744164073161190768974321088368849896422794978027623585419139622460328604713552545005925808445515897511359170720688729) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3e156a35b1974841
  have hBridge52 : q11EdgeS005G038082P06AtanSeries.hi = N3.frac (125803586708603356269405107803292786340756349030789189484053826407664532227481071444097341691160740448982656817090417616362635795141420770216012050613278119) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6ff895560c4855ae
  have hInt53 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt54 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (125803586707042384783384720521673752990744164073161190768974321088368849896422794978027623585419139622460328604713552545005925808445515897511359170720688729 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (125803586707042384783384720521673752990744164073161190768974321088368849896422794978027623585419139622460328604713552545005925808445515897511359170720688729 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G038082P06AtanDown * q11EdgeS005G038082P06AtanH0) - ((q11EdgeS005G038082P06AtanDown * q11EdgeS005G038082P06AtanP6) / (13 : Rat))) = q11EdgeS005G038082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt58 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (125803586708603356269405107803292786340756349030789189484053826407664532227481071444097341691160740448982656817090417616362635795141420770216012050613278119 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (125803586708603356269405107803292786340756349030789189484053826407664532227481071444097341691160740448982656817090417616362635795141420770216012050613278119 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G038082P06AtanDown * q11EdgeS005G038082P06AtanH0) + ((q11EdgeS005G038082P06AtanDown * q11EdgeS005G038082P06AtanP6) / (13 : Rat))) + (q11EdgeS005G038082P06AtanUp - q11EdgeS005G038082P06AtanDown)) = q11EdgeS005G038082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e10589457b382ae4 : q11EdgeS005G038082P06AtanShifted.lo = N3.frac (125803586707042384783384720521673752990744164073161190768974321088368849896422794978027623585419139622460328604713552545005925808445515897511359170720688729) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G038082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0795d254b7bfd692 : q11EdgeS005G038082P06AtanShifted.hi = N3.frac (125803586708603356269405107803292786340756349030789189484053826407664532227481071444097341691160740448982656817090417616362635795141420770216012050613278119) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G038082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P06AtanShifted_exact : atanS q11EdgeS005G038082P06AtanReduced = q11EdgeS005G038082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G038082P06AtanReduced q11EdgeS005G038082P06AtanRatio q11EdgeS005G038082P06AtanIndex q11EdgeS005G038082P06AtanSeries q11EdgeS005G038082P06AtanShifted
    q11EdgeS005G038082P06AtanIndex_exact q11EdgeS005G038082P06AtanRatio_exact q11EdgeS005G038082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082P06AtanSeries.lo = N3.frac (125803586707042384783384720521673752990744164073161190768974321088368849896422794978027623585419139622460328604713552545005925808445515897511359170720688729) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3e156a35b1974841
  have hBridge5 : q11EdgeS005G038082P06AtanSeries.hi = N3.frac (125803586708603356269405107803292786340756349030789189484053826407664532227481071444097341691160740448982656817090417616362635795141420770216012050613278119) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6ff895560c4855ae
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt8 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt9 : ((0 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) + (125803586707042384783384720521673752990744164073161190768974321088368849896422794978027623585419139622460328604713552545005925808445515897511359170720688729 : Int) * 1) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (125803586707042384783384720521673752990744164073161190768974321088368849896422794978027623585419139622460328604713552545005925808445515897511359170720688729 : Int) * 1 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS005G038082P06AtanSeries.lo) = N3.frac (125803586707042384783384720521673752990744164073161190768974321088368849896422794978027623585419139622460328604713552545005925808445515897511359170720688729) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt13 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt14 : ((0 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) + (125803586708603356269405107803292786340756349030789189484053826407664532227481071444097341691160740448982656817090417616362635795141420770216012050613278119 : Int) * 1) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (125803586708603356269405107803292786340756349030789189484053826407664532227481071444097341691160740448982656817090417616362635795141420770216012050613278119 : Int) * 1 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS005G038082P06AtanSeries.hi) = N3.frac (125803586708603356269405107803292786340756349030789189484053826407664532227481071444097341691160740448982656817090417616362635795141420770216012050613278119) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS005G038082P06AtanShifted.lo = N3.frac (125803586707042384783384720521673752990744164073161190768974321088368849896422794978027623585419139622460328604713552545005925808445515897511359170720688729) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e10589457b382ae4
  have hBridge17 : q11EdgeS005G038082P06AtanShifted.hi = N3.frac (125803586708603356269405107803292786340756349030789189484053826407664532227481071444097341691160740448982656817090417616362635795141420770216012050613278119) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0795d254b7bfd692
  have hInt18 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt19 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt20 : (125803586707042384783384720521673752990744164073161190768974321088368849896422794978027623585419139622460328604713552545005925808445515897511359170720688729 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (125803586707042384783384720521673752990744164073161190768974321088368849896422794978027623585419139622460328604713552545005925808445515897511359170720688729 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS005G038082P06AtanSeries.lo) = q11EdgeS005G038082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt23 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt24 : (125803586708603356269405107803292786340756349030789189484053826407664532227481071444097341691160740448982656817090417616362635795141420770216012050613278119 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (125803586708603356269405107803292786340756349030789189484053826407664532227481071444097341691160740448982656817090417616362635795141420770216012050613278119 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS005G038082P06AtanSeries.hi) = q11EdgeS005G038082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS005G038082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_9b2ddecc37acdeac : q11EdgeS005G038082P06AtanPositive.lo = N3.frac (49006233143606704627647302207654587789225758921006263229667957111110063211014706576007400607114423691080504525426097119184154860829269155413396480865272295162306173943861) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G038082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f28e6a18dfbe67e0 : q11EdgeS005G038082P06AtanPositive.hi = N3.frac (49006233143636477796108134601048929104742092548994578250671849643335964748553923313441331300919335722253455317173087221693038409727153797190542047154183081373590113402827) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G038082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P06AtanPositive_exact : atanP q11EdgeS005G038082P06AtanMagnitude = q11EdgeS005G038082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G038082P06AtanMagnitude q11EdgeS005G038082P06AtanReduced q11EdgeS005G038082P06AtanShifted q11EdgeS005G038082P06AtanPositive
    q11EdgeS005G038082P06AtanReduced_exact q11EdgeS005G038082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082P06AtanMagnitude = N3.frac (1058053198281630626832639) (77717363531425000000000) := by simp only [q11EdgeS005G038082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (77717363531425000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 77717363531425000000000 < (1058053198281630626832639 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G038082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G038082P06AtanShifted.lo = N3.frac (125803586707042384783384720521673752990744164073161190768974321088368849896422794978027623585419139622460328604713552545005925808445515897511359170720688729) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e10589457b382ae4
  have hBridge24 : q11EdgeS005G038082P06AtanShifted.hi = N3.frac (125803586708603356269405107803292786340756349030789189484053826407664532227481071444097341691160740448982656817090417616362635795141420770216012050613278119) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0795d254b7bfd692
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) - (125803586708603356269405107803292786340756349030789189484053826407664532227481071444097341691160740448982656817090417616362635795141420770216012050613278119 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) = (49006233143606704627647302207654587789225758921006263229667957111110063211014706576007400607114423691080504525426097119184154860829269155413396480865272295162306173943861 : Int) * 100000000000000000000 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G038082P06AtanShifted.hi) = N3.frac (49006233143606704627647302207654587789225758921006263229667957111110063211014706576007400607114423691080504525426097119184154860829269155413396480865272295162306173943861) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt42 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt43 : ((314159265358979323847 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) - (125803586707042384783384720521673752990744164073161190768974321088368849896422794978027623585419139622460328604713552545005925808445515897511359170720688729 : Int) * 200000000000000000000) * (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) = (49006233143636477796108134601048929104742092548994578250671849643335964748553923313441331300919335722253455317173087221693038409727153797190542047154183081373590113402827 : Int) * 200000000000000000000 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G038082P06AtanShifted.lo) = N3.frac (49006233143636477796108134601048929104742092548994578250671849643335964748553923313441331300919335722253455317173087221693038409727153797190542047154183081373590113402827) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G038082P06AtanPositive.lo = N3.frac (49006233143606704627647302207654587789225758921006263229667957111110063211014706576007400607114423691080504525426097119184154860829269155413396480865272295162306173943861) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9b2ddecc37acdeac
  have hBridge46 : q11EdgeS005G038082P06AtanPositive.hi = N3.frac (49006233143636477796108134601048929104742092548994578250671849643335964748553923313441331300919335722253455317173087221693038409727153797190542047154183081373590113402827) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f28e6a18dfbe67e0
  have hInt47 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (49006233143606704627647302207654587789225758921006263229667957111110063211014706576007400607114423691080504525426097119184154860829269155413396480865272295162306173943861 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) = (49006233143606704627647302207654587789225758921006263229667957111110063211014706576007400607114423691080504525426097119184154860829269155413396480865272295162306173943861 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G038082P06AtanShifted.hi) = q11EdgeS005G038082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt52 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt53 : (49006233143636477796108134601048929104742092548994578250671849643335964748553923313441331300919335722253455317173087221693038409727153797190542047154183081373590113402827 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) = (49006233143636477796108134601048929104742092548994578250671849643335964748553923313441331300919335722253455317173087221693038409727153797190542047154183081373590113402827 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G038082P06AtanShifted.lo) = q11EdgeS005G038082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G038082P06AtanValue_exact : atanI q11EdgeS005G038082P06AtanArgument = q11EdgeS005G038082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G038082P06AtanArgument q11EdgeS005G038082P06AtanMagnitude q11EdgeS005G038082P06AtanPositive q11EdgeS005G038082P06AtanValue
    q11EdgeS005G038082P06AtanMagnitude_exact q11EdgeS005G038082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082P06AtanArgument = N3.frac (-1058053198281630626832639) (77717363531425000000000) := by simp only [q11EdgeS005G038082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (77717363531425000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-1058053198281630626832639 : Int) * 1 < (0 : Int) * 77717363531425000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G038082P06AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G038082P06AtanPositive.lo = N3.frac (49006233143606704627647302207654587789225758921006263229667957111110063211014706576007400607114423691080504525426097119184154860829269155413396480865272295162306173943861) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9b2ddecc37acdeac
  have hBridge10 : q11EdgeS005G038082P06AtanPositive.hi = N3.frac (49006233143636477796108134601048929104742092548994578250671849643335964748553923313441331300919335722253455317173087221693038409727153797190542047154183081373590113402827) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f28e6a18dfbe67e0
  have hBridge11 : (-q11EdgeS005G038082P06AtanPositive.hi) = N3.frac (-49006233143636477796108134601048929104742092548994578250671849643335964748553923313441331300919335722253455317173087221693038409727153797190542047154183081373590113402827) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (49006233143636477796108134601048929104742092548994578250671849643335964748553923313441331300919335722253455317173087221693038409727153797190542047154183081373590113402827) (((78105926513671875 * 2 ^ 507 : Nat) : Int)))
  have hInt12 : 0 < ((78105926513671875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt13 : (-1646490989127 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) ≤ (-49006233143636477796108134601048929104742092548994578250671849643335964748553923313441331300919335722253455317173087221693038409727153797190542047154183081373590113402827 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12055298514943461031345204110649712862956638624612639027895774889690742723292094628797151598902814730188188421798719411542438433068934625299768452690868435437250829877248 rfl
  have hInt14 : (-49006233143636477796108134601048929104742092548994578250671849643335964748553923313441331300919335722253455317173087221693038409727153797190542047154183081373590113402827 : Int) * 1099511627776 < ((-1646490989127 : Int)+1) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 20670615887729148728674355968718008153467065424572786540790939349453954289103272320048041340732384301874509262533210497595121785572180327223132720352331564562749170122751 rfl
  have hBridge15 : (rdn (-q11EdgeS005G038082P06AtanPositive.hi)) = N3.frac (-1646490989127) 1099511627776 := root129_rdn_cert (-1646490989127 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G038082P06AtanPositive.lo) = N3.frac (-49006233143606704627647302207654587789225758921006263229667957111110063211014706576007400607114423691080504525426097119184154860829269155413396480865272295162306173943861) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (49006233143606704627647302207654587789225758921006263229667957111110063211014706576007400607114423691080504525426097119184154860829269155413396480865272295162306173943861) (((78105926513671875 * 2 ^ 507 : Nat) : Int)))
  have hInt17 : 0 < ((78105926513671875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt18 : ((-1646490989125 : Int)-1) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) < (-49006233143606704627647302207654587789225758921006263229667957111110063211014706576007400607114423691080504525426097119184154860829269155413396480865272295162306173943861 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12065329030689740632247853721975185071452815626888721199080596739391410122941858079359825038725195313006565095570441851545711497887794697998477324860408568890794247716863 rfl
  have hInt19 : (-49006233143606704627647302207654587789225758921006263229667957111110063211014706576007400607114423691080504525426097119184154860829269155413396480865272295162306173943861 : Int) * 1099511627776 ≤ (-1646490989125 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 20660585371982869127771706357392535944970888422296704369606117499753286889453508869485367900910003719056132588761488057591848720753320254524423848182791431109205752283136 rfl
  have hBridge20 : (rup (-q11EdgeS005G038082P06AtanPositive.lo)) = N3.frac (-1646490989125) 1099511627776 := root129_rup_cert (-1646490989125 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G038082P06AtanValue.lo = N3.frac (-1646490989127) (1099511627776) := by simp only [q11EdgeS005G038082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G038082P06AtanValue.hi = N3.frac (-1646490989125) (1099511627776) := by simp only [q11EdgeS005G038082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1646490989127 : Int) * 1099511627776 = (-1646490989127 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G038082P06AtanPositive.hi)) = q11EdgeS005G038082P06AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1646490989125 : Int) * 1099511627776 = (-1646490989125 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G038082P06AtanPositive.lo)) = q11EdgeS005G038082P06AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G038082P06 : EV := ⟨⟨((236533978981 : Rat) / 274877906944), ((118266989493 : Rat) / 137438953472)⟩, ⟨((307006559361 : Rat) / 2199023255552), ((153503279697 : Rat) / 1099511627776)⟩, ⟨((-1646490989127 : Rat) / 1099511627776), ((-1646490989125 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G038082P06AtU_exact : edge q11EdgeS005G038082P06U q11EdgeS005G038082Y = q11EdgeS005G038082P06 := by
  refine q11Edge082_exact q11EdgeS005G038082P06U q11EdgeS005G038082Y q11EdgeS005G038082P06LogArgument q11EdgeS005G038082P06AtanArgument q11EdgeS005G038082P06LogValue q11EdgeS005G038082P06AtanValue q11EdgeS005G038082P06
    q11EdgeS005G038082P06LogArgument_exact q11EdgeS005G038082P06AtanArgument_exact q11EdgeS005G038082P06LogValue_exact q11EdgeS005G038082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082P06U = N3.frac (-1058053198281630626832639) (922664708991158604445000) := by simp only [q11EdgeS005G038082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-1058053198281630626832639 : Int) * 1 < (0 : Int) * 922664708991158604445000 := by decide +kernel
  have hBridge19 : q11EdgeS005G038082P06U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (184532941798231720889 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 184532941798231720889 ≤ (15543472706285000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G038082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G038082P06LogValue.lo = N3.frac (307006559361) (1099511627776) := by simp only [q11EdgeS005G038082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G038082P06LogValue.hi = N3.frac (153503279697) (549755813888) := by simp only [q11EdgeS005G038082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (307006559361 : Int) * (2199023255552 : Int) = (307006559361 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P06LogValue.lo) = N3.frac (307006559361) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (153503279697 : Int) * (1099511627776 : Int) = (153503279697 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P06LogValue.hi) = N3.frac (153503279697) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G038082P06AtanValue.lo = N3.frac (-1646490989127) (1099511627776) := by simp only [q11EdgeS005G038082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G038082P06AtanValue.hi = N3.frac (-1646490989125) (1099511627776) := by simp only [q11EdgeS005G038082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((153503279697 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-946008348079 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P06LogValue.hi) - (1 : Rat)) = N3.frac (-946008348079) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1014480576074338139965510459064320000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-1058053198281630626832639 : Int) * (-946008348079 : Int) * (1014480576074338139965510459064320000 : Int) = (1000927158286108030700398112390150481 : Int) * 922664708991158604445000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G038082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P06LogValue.hi) - (1 : Rat))) = N3.frac (1000927158286108030700398112390150481) (1014480576074338139965510459064320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (3170251800232306687392220184576 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (15543472706285000000 : Int) * (-1646490989127 : Int) * (3170251800232306687392220184576 : Int) = (-399877933603745581243174921875 : Int) * 184532941798231720889 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G038082Y * q11EdgeS005G038082P06AtanValue.lo) = N3.frac (-399877933603745581243174921875) (3170251800232306687392220184576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1014480576074338139965510459064320000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (3170251800232306687392220184576 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (1014480576074338139965510459064320000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((1000927158286108030700398112390150481 : Int) * 3170251800232306687392220184576 + (-399877933603745581243174921875 : Int) * 1014480576074338139965510459064320000) * (1014480576074338139965510459064320000 : Int) = (872966219532909444702582137390150481 : Int) * 1014480576074338139965510459064320000 * 3170251800232306687392220184576 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G038082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G038082Y * q11EdgeS005G038082P06AtanValue.lo)) = N3.frac (872966219532909444702582137390150481) (1014480576074338139965510459064320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((307006559361 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1892016696191 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1892016696191) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (2028961152148676279931020918128640000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-1058053198281630626832639 : Int) * (-1892016696191 : Int) * (2028961152148676279931020918128640000 : Int) = (2001854316607131816944090035465778049 : Int) * 922664708991158604445000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G038082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P06LogValue.lo) - (1 : Rat))) = N3.frac (2001854316607131816944090035465778049) (2028961152148676279931020918128640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (3170251800232306687392220184576 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (15543472706285000000 : Int) * (-1646490989125 : Int) * (3170251800232306687392220184576 : Int) = (-399877933603259847721103515625 : Int) * 184532941798231720889 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G038082Y * q11EdgeS005G038082P06AtanValue.hi) = N3.frac (-399877933603259847721103515625) (3170251800232306687392220184576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2028961152148676279931020918128640000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (3170251800232306687392220184576 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (2028961152148676279931020918128640000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((2001854316607131816944090035465778049 : Int) * 3170251800232306687392220184576 + (-399877933603259847721103515625 : Int) * 2028961152148676279931020918128640000) * (2028961152148676279931020918128640000 : Int) = (1745932439101045514402583785465778049 : Int) * 2028961152148676279931020918128640000 * 3170251800232306687392220184576 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G038082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G038082Y * q11EdgeS005G038082P06AtanValue.hi)) = N3.frac (1745932439101045514402583785465778049) (2028961152148676279931020918128640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1014480576074338139965510459064320000 : Nat) := by decide +kernel
  have hInt79 : (946135915924 : Int) * 1014480576074338139965510459064320000 ≤ (872966219532909444702582137390150481 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (872966219532909444702582137390150481 : Int) * 1099511627776 < ((946135915924 : Int)+1) * 1014480576074338139965510459064320000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G038082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G038082Y * q11EdgeS005G038082P06AtanValue.lo))) = N3.frac (946135915924) 1099511627776 := root129_rdn_cert (946135915924 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2028961152148676279931020918128640000 : Nat) := by decide +kernel
  have hInt83 : ((946135915944 : Int)-1) * 2028961152148676279931020918128640000 < (1745932439101045514402583785465778049 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (1745932439101045514402583785465778049 : Int) * 1099511627776 ≤ (946135915944 : Int) * 2028961152148676279931020918128640000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G038082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G038082Y * q11EdgeS005G038082P06AtanValue.hi))) = N3.frac (946135915944) 1099511627776 := root129_rup_cert (946135915944 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G038082P06.g.lo = N3.frac (236533978981) (274877906944) := by simp only [q11EdgeS005G038082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (946135915924 : Int) * 274877906944 = (236533978981 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G038082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G038082Y * q11EdgeS005G038082P06AtanValue.lo))) = q11EdgeS005G038082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G038082P06.g.hi = N3.frac (118266989493) (137438953472) := by simp only [q11EdgeS005G038082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (946135915944 : Int) * 137438953472 = (118266989493 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G038082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G038082Y * q11EdgeS005G038082P06AtanValue.hi))) = q11EdgeS005G038082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G038082P06.l.lo = N3.frac (307006559361) (2199023255552) := by simp only [q11EdgeS005G038082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (307006559361 : Int) * 2199023255552 = (307006559361 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P06LogValue.lo) = q11EdgeS005G038082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G038082P06.l.hi = N3.frac (153503279697) (1099511627776) := by simp only [q11EdgeS005G038082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (153503279697 : Int) * 1099511627776 = (153503279697 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P06LogValue.hi) = q11EdgeS005G038082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G038082P06.a.lo = N3.frac (-1646490989127) (1099511627776) := by simp only [q11EdgeS005G038082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-1646490989127 : Int) * 1099511627776 = (-1646490989127 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G038082P06AtanValue.lo = q11EdgeS005G038082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G038082P06.a.hi = N3.frac (-1646490989125) (1099511627776) := by simp only [q11EdgeS005G038082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-1646490989125 : Int) * 1099511627776 = (-1646490989125 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G038082P06AtanValue.hi = q11EdgeS005G038082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G038082P06_exact : edge (q11EdgeS005G038082X - pinnedEdge 6) q11EdgeS005G038082Y = q11EdgeS005G038082P06 := by
  rw [q11EdgeS005G038082P06U_exact]
  exact q11EdgeS005G038082P06AtU_exact

end Li2Lean.P0.Q11Data
end
