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

def q11EdgeS005G038082P07U : Rat := ((-146673285863190681548533 : Rat) / 115333088623894825555625)
def q11EdgeS005G038082P07LogArgument : Rat := ((21607427607690808754368886335046533942834452089 : Rat) / 13301721331527178026347847395083749589969140625)
def q11EdgeS005G038082P07AtanArgument : Rat := ((-146673285863190681548533 : Rat) / 9714670441428125000000)
theorem q11EdgeS005G038082P07U_exact : q11EdgeS005G038082X - pinnedEdge 7 = q11EdgeS005G038082P07U := by
  have hBridge1 : q11EdgeS005G038082X = N3.frac (-135388489290472022387639) (922664708991158604445000) := by simp only [q11EdgeS005G038082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (115333088623894825555625 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-135388489290472022387639 : Int) * 32 - (36 : Int) * 922664708991158604445000) * (115333088623894825555625 : Int) = (-146673285863190681548533 : Int) * 922664708991158604445000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G038082X - pinnedEdge 7) = N3.frac (-146673285863190681548533) (115333088623894825555625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G038082P07U = N3.frac (-146673285863190681548533) (115333088623894825555625) := by simp only [q11EdgeS005G038082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (115333088623894825555625 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (115333088623894825555625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-146673285863190681548533 : Int) * 115333088623894825555625 = (-146673285863190681548533 : Int) * 115333088623894825555625 := by decide +kernel
  have hBridge12 : (q11EdgeS005G038082X - pinnedEdge 7) = q11EdgeS005G038082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G038082P07LogArgument_exact : q11EdgeS005G038082P07U ^ 2 + q11EdgeS005G038082Y ^ 2 = q11EdgeS005G038082P07LogArgument := by
  have hBridge1 : q11EdgeS005G038082P07U = N3.frac (-146673285863190681548533) (115333088623894825555625) := by simp only [q11EdgeS005G038082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (115333088623894825555625 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (115333088623894825555625 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (13301721331527178026347847395083749589969140625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-146673285863190681548533 : Int) * (-146673285863190681548533 : Int) * (13301721331527178026347847395083749589969140625 : Int) = (21513052785905251433322596794030908942834452089 : Int) * 115333088623894825555625 * 115333088623894825555625 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082P07U * q11EdgeS005G038082P07U) = N3.frac (21513052785905251433322596794030908942834452089) (13301721331527178026347847395083749589969140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P07U ^ 2) = (q11EdgeS005G038082P07U * q11EdgeS005G038082P07U) := pow_two q11EdgeS005G038082P07U
  have hBridge8 : (q11EdgeS005G038082P07U ^ 2) = N3.frac (21513052785905251433322596794030908942834452089) (13301721331527178026347847395083749589969140625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082Y = N3.frac (15543472706285000000) (184532941798231720889) := by simp only [q11EdgeS005G038082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (34052406608709575747450489331414398950321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (15543472706285000000 : Int) * (15543472706285000000 : Int) * (34052406608709575747450489331414398950321 : Int) = (241599543771026741878501225000000000000 : Int) * 184532941798231720889 * 184532941798231720889 := by decide +kernel
  have hBridge14 : (q11EdgeS005G038082Y * q11EdgeS005G038082Y) = N3.frac (241599543771026741878501225000000000000) (34052406608709575747450489331414398950321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G038082Y ^ 2) = (q11EdgeS005G038082Y * q11EdgeS005G038082Y) := pow_two q11EdgeS005G038082Y
  have hBridge16 : (q11EdgeS005G038082Y ^ 2) = N3.frac (241599543771026741878501225000000000000) (34052406608709575747450489331414398950321) := hBridge15.trans hBridge14
  have hInt17 : (13301721331527178026347847395083749589969140625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (34052406608709575747450489331414398950321 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (13301721331527178026347847395083749589969140625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((21513052785905251433322596794030908942834452089 : Int) * 34052406608709575747450489331414398950321 + (241599543771026741878501225000000000000 : Int) * 13301721331527178026347847395083749589969140625) * (13301721331527178026347847395083749589969140625 : Int) = (21607427607690808754368886335046533942834452089 : Int) * 13301721331527178026347847395083749589969140625 * 34052406608709575747450489331414398950321 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G038082P07U ^ 2) + (q11EdgeS005G038082Y ^ 2)) = N3.frac (21607427607690808754368886335046533942834452089) (13301721331527178026347847395083749589969140625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G038082P07LogArgument = N3.frac (21607427607690808754368886335046533942834452089) (13301721331527178026347847395083749589969140625) := by simp only [q11EdgeS005G038082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (13301721331527178026347847395083749589969140625 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (13301721331527178026347847395083749589969140625 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (21607427607690808754368886335046533942834452089 : Int) * 13301721331527178026347847395083749589969140625 = (21607427607690808754368886335046533942834452089 : Int) * 13301721331527178026347847395083749589969140625 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G038082P07U ^ 2) + (q11EdgeS005G038082Y ^ 2)) = q11EdgeS005G038082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G038082P07AtanArgument_exact : q11EdgeS005G038082P07U / q11EdgeS005G038082Y = q11EdgeS005G038082P07AtanArgument := by
  have hBridge1 : q11EdgeS005G038082P07U = N3.frac (-146673285863190681548533) (115333088623894825555625) := by simp only [q11EdgeS005G038082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082Y = N3.frac (15543472706285000000) (184532941798231720889) := by simp only [q11EdgeS005G038082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (115333088623894825555625 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (9714670441428125000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (15543472706285000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-146673285863190681548533 : Int) * 184532941798231720889 * (9714670441428125000000 : Int) = (-146673285863190681548533 : Int) * 115333088623894825555625 * (15543472706285000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082P07U / q11EdgeS005G038082Y) = N3.frac (-146673285863190681548533) (9714670441428125000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G038082P07AtanArgument = N3.frac (-146673285863190681548533) (9714670441428125000000) := by simp only [q11EdgeS005G038082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (9714670441428125000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (9714670441428125000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-146673285863190681548533 : Int) * 9714670441428125000000 = (-146673285863190681548533 : Int) * 9714670441428125000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G038082P07U / q11EdgeS005G038082Y) = q11EdgeS005G038082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G038082P07LogK : Int := 1
def q11EdgeS005G038082P07LogDown : Rat := ((893027951377 : Rat) / 1099511627776)
def q11EdgeS005G038082P07LogUp : Rat := ((446513975689 : Rat) / 549755813888)
def q11EdgeS005G038082P07LogY : Rat := ((-206483676399 : Rat) / 1992539579153)
theorem q11EdgeS005G038082P07LogK_exact : logRed q11EdgeS005G038082P07LogArgument = q11EdgeS005G038082P07LogK := by
  have hBridge1 : q11EdgeS005G038082P07LogArgument = N3.frac (21607427607690808754368886335046533942834452089) (13301721331527178026347847395083749589969140625) := by simp only [q11EdgeS005G038082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (13301721331527178026347847395083749589969140625 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (1691134707614922236169233431329981649613512684 : Int) * 21607427607690808754368886335046533942834452089 + (-2747093391817996674832527227567684377935745627 : Int) * 13301721331527178026347847395083749589969140625 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G038082P07LogArgument.num = (21607427607690808754368886335046533942834452089 : Int) ∧ q11EdgeS005G038082P07LogArgument.den = (13301721331527178026347847395083749589969140625 : Nat) := N3.canonical hInt2 (1691134707614922236169233431329981649613512684) (-2747093391817996674832527227567684377935745627) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 153 ≤ 21607427607690808754368886335046533942834452089 := by decide +kernel
  have hInt6 : (21607427607690808754368886335046533942834452089 : Nat) < 2 ^ (153 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 21607427607690808754368886335046533942834452089 = 153 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 153 ≤ 13301721331527178026347847395083749589969140625 := by decide +kernel
  have hInt9 : (13301721331527178026347847395083749589969140625 : Nat) < 2 ^ (153 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 13301721331527178026347847395083749589969140625 = 153 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (13301721331527178026347847395083749589969140625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (13301721331527178026347847395083749589969140625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (21607427607690808754368886335046533942834452089 : Int) * 1 * (13301721331527178026347847395083749589969140625 : Int) = (21607427607690808754368886335046533942834452089 : Int) * 13301721331527178026347847395083749589969140625 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G038082P07LogArgument / pow2z (0 : Int)) = N3.frac (21607427607690808754368886335046533942834452089) (13301721331527178026347847395083749589969140625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3 : Int) := by decide +kernel
  have hInt40 : 0 < (13301721331527178026347847395083749589969140625 : Int) := by decide +kernel
  have hInt41 : (4 : Int) * 13301721331527178026347847395083749589969140625 < (21607427607690808754368886335046533942834452089 : Int) * 3 := by decide +kernel
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS005G038082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (153 : Int) - 153 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G038082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G038082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 21607427607690808754368886335046533942834452089 : Int) - (Nat.log2 13301721331527178026347847395083749589969140625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS005G038082P07LogArgument (0) he hBridge42
theorem q11EdgeS005G038082P07LogDown_exact : rdn (q11EdgeS005G038082P07LogArgument / pow2z q11EdgeS005G038082P07LogK) = q11EdgeS005G038082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G038082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G038082P07LogK]
  have hBridge8 : pow2z q11EdgeS005G038082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082P07LogArgument = N3.frac (21607427607690808754368886335046533942834452089) (13301721331527178026347847395083749589969140625) := by simp only [q11EdgeS005G038082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (13301721331527178026347847395083749589969140625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (26603442663054356052695694790167499179938281250 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (21607427607690808754368886335046533942834452089 : Int) * 1 * (26603442663054356052695694790167499179938281250 : Int) = (21607427607690808754368886335046533942834452089 : Int) * 13301721331527178026347847395083749589969140625 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082P07LogArgument / pow2z q11EdgeS005G038082P07LogK) = N3.frac (21607427607690808754368886335046533942834452089) (26603442663054356052695694790167499179938281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (26603442663054356052695694790167499179938281250 : Nat) := by decide +kernel
  have hInt17 : (893027951377 : Int) * 26603442663054356052695694790167499179938281250 ≤ (21607427607690808754368886335046533942834452089 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (21607427607690808754368886335046533942834452089 : Int) * 1099511627776 < ((893027951377 : Int)+1) * 26603442663054356052695694790167499179938281250 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G038082P07LogArgument / pow2z q11EdgeS005G038082P07LogK)) = N3.frac (893027951377) 1099511627776 := root129_rdn_cert (893027951377 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G038082P07LogDown = N3.frac (893027951377) (1099511627776) := by simp only [q11EdgeS005G038082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (893027951377 : Int) * 1099511627776 = (893027951377 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G038082P07LogArgument / pow2z q11EdgeS005G038082P07LogK)) = q11EdgeS005G038082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G038082P07LogUp_exact : rup (q11EdgeS005G038082P07LogArgument / pow2z q11EdgeS005G038082P07LogK) = q11EdgeS005G038082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G038082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G038082P07LogK]
  have hBridge8 : pow2z q11EdgeS005G038082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082P07LogArgument = N3.frac (21607427607690808754368886335046533942834452089) (13301721331527178026347847395083749589969140625) := by simp only [q11EdgeS005G038082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (13301721331527178026347847395083749589969140625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (26603442663054356052695694790167499179938281250 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (21607427607690808754368886335046533942834452089 : Int) * 1 * (26603442663054356052695694790167499179938281250 : Int) = (21607427607690808754368886335046533942834452089 : Int) * 13301721331527178026347847395083749589969140625 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082P07LogArgument / pow2z q11EdgeS005G038082P07LogK) = N3.frac (21607427607690808754368886335046533942834452089) (26603442663054356052695694790167499179938281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (26603442663054356052695694790167499179938281250 : Nat) := by decide +kernel
  have hInt17 : ((893027951378 : Int)-1) * 26603442663054356052695694790167499179938281250 < (21607427607690808754368886335046533942834452089 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (21607427607690808754368886335046533942834452089 : Int) * 1099511627776 ≤ (893027951378 : Int) * 26603442663054356052695694790167499179938281250 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G038082P07LogArgument / pow2z q11EdgeS005G038082P07LogK)) = N3.frac (893027951378) 1099511627776 := root129_rup_cert (893027951378 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G038082P07LogUp = N3.frac (446513975689) (549755813888) := by simp only [q11EdgeS005G038082P07LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (893027951378 : Int) * 549755813888 = (446513975689 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G038082P07LogArgument / pow2z q11EdgeS005G038082P07LogK)) = q11EdgeS005G038082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G038082P07LogY_exact : logCoordinate q11EdgeS005G038082P07LogDown = q11EdgeS005G038082P07LogY := by
  have hBridge1 : q11EdgeS005G038082P07LogDown = N3.frac (893027951377) (1099511627776) := by simp only [q11EdgeS005G038082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((893027951377 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-206483676399 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G038082P07LogDown - (1 : Rat)) = N3.frac (-206483676399) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((893027951377 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1992539579153 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G038082P07LogDown + (1 : Rat)) = N3.frac (1992539579153) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1992539579153 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1992539579153 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-206483676399 : Int) * 1099511627776 * (1992539579153 : Int) = (-206483676399 : Int) * 1099511627776 * (1992539579153 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G038082P07LogDown - (1 : Rat)) / (q11EdgeS005G038082P07LogDown + (1 : Rat))) = N3.frac (-206483676399) (1992539579153) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G038082P07LogDown = ((q11EdgeS005G038082P07LogDown - (1 : Rat)) / (q11EdgeS005G038082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G038082P07LogDown = N3.frac (-206483676399) (1992539579153) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G038082P07LogY = N3.frac (-206483676399) (1992539579153) := by simp only [q11EdgeS005G038082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1992539579153 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1992539579153 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-206483676399 : Int) * 1992539579153 = (-206483676399 : Int) * 1992539579153 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G038082P07LogDown = q11EdgeS005G038082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G038082P07LogH0 : Rat := ((4949957406833262346934800465425884913874384496014764780854280748168843016127157766660852954629451534466160872558454634321084 : Rat) / 4932187437646390174663136499587606423022846699083495802454405861039355220879502532565219615990212410817353199193154780830245)
def q11EdgeS005G038082P07LogH1 : Rat := ((1250364057731700726215202033156046444797559330505381566232579552609033789208000091336519483360430117 : Rat) / 3726892910056657625745088352098277222921568625856975213923225468418772803003063943711312829754774415)
def q11EdgeS005G038082P07LogH2 : Rat := ((63064968671885852114592359138208381216441379640817441566757353124980046304 : Rat) / 312904454184929374578060342196585557043022453356278139279262956586552444645)
def q11EdgeS005G038082P07LogH3 : Rat := ((15895411848189607095354220747372045877413427040325 : Rat) / 110338193022717273928218192236140165204468344192967)
def q11EdgeS005G038082P07LogH4 : Rat := ((4005097572452416401876028 : Rat) / 35731925770420929169776681)
def q11EdgeS005G038082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G038082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G038082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G038082P07LogP1 : Rat := ((42635508619246949607201 : Rat) / 3970213974491214352197409)
def q11EdgeS005G038082P07LogP2 : Rat := ((1817786595221880931373614784039334728191054401 : Rat) / 15762599003245324846888313176591452172066906313281)
def q11EdgeS005G038082P07LogP3 : Rat := ((77502256048534070352636787313537985647109722347793521204608972341601 : Rat) / 62580890836985874915612068439317111408604490671255627855852591317310488929)
def q11EdgeS005G038082P07LogP4 : Rat := ((3304348105768358390523374929948267996622945645183194110686200884365592897829577640141468801 : Rat) / 248459527337110508383005890139885148194771241723798347594881697894584853533537596247420855316984961)
def q11EdgeS005G038082P07LogP5 : Rat := ((140882562144479175243415184253612241393899037621392903961693121113055152167423205857579762968027764069478146436001 : Rat) / 986437487529278034932627299917521284604569339816699160490881172207871044175900506513043923198042482163470639838630956166049)
def q11EdgeS005G038082P07LogP6 : Rat := ((6006599692612535892739689115777443623146679575900290975702661210036502646666301314102247714978186241229015169462884696928043005035243201 : Rat) / 3916367897950742639840711083599363181964002151104872669304596235176537013865565650580576953439648025502554580005056883980196269408876462361031567041)
theorem q11EdgeS005G038082P07LogH6_exact : hsum (q11EdgeS005G038082P07LogY ^ 2) 6 0 = q11EdgeS005G038082P07LogH6 := by
  have hBridge1 : q11EdgeS005G038082P07LogY = N3.frac (-206483676399) (1992539579153) := by simp only [q11EdgeS005G038082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1992539579153 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1992539579153 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3970213974491214352197409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-206483676399 : Int) * (-206483676399 : Int) * (3970213974491214352197409 : Int) = (42635508619246949607201 : Int) * 1992539579153 * 1992539579153 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082P07LogY * q11EdgeS005G038082P07LogY) = N3.frac (42635508619246949607201) (3970213974491214352197409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P07LogY ^ 2) = (q11EdgeS005G038082P07LogY * q11EdgeS005G038082P07LogY) := pow_two q11EdgeS005G038082P07LogY
  have hBridge8 : (q11EdgeS005G038082P07LogY ^ 2) = N3.frac (42635508619246949607201) (3970213974491214352197409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082P07LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G038082P07LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G038082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G038082P07LogH5_exact : hsum (q11EdgeS005G038082P07LogY ^ 2) 5 1 = q11EdgeS005G038082P07LogH5 := by
  have hBridge1 : q11EdgeS005G038082P07LogY = N3.frac (-206483676399) (1992539579153) := by simp only [q11EdgeS005G038082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1992539579153 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1992539579153 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3970213974491214352197409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-206483676399 : Int) * (-206483676399 : Int) * (3970213974491214352197409 : Int) = (42635508619246949607201 : Int) * 1992539579153 * 1992539579153 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082P07LogY * q11EdgeS005G038082P07LogY) = N3.frac (42635508619246949607201) (3970213974491214352197409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P07LogY ^ 2) = (q11EdgeS005G038082P07LogY * q11EdgeS005G038082P07LogY) := pow_two q11EdgeS005G038082P07LogY
  have hBridge8 : (q11EdgeS005G038082P07LogY ^ 2) = N3.frac (42635508619246949607201) (3970213974491214352197409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082P07LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G038082P07LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G038082P07LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G038082P07LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3970213974491214352197409 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (42635508619246949607201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3970213974491214352197409 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G038082P07LogY ^ 2) * q11EdgeS005G038082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G038082P07LogY ^ 2) * q11EdgeS005G038082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G038082P07LogY ^ 2) * q11EdgeS005G038082P07LogH6)) = q11EdgeS005G038082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G038082P07LogY ^ 2) 5 0 q11EdgeS005G038082P07LogH6 q11EdgeS005G038082P07LogH5 q11EdgeS005G038082P07LogH6_exact hBridge32
theorem q11EdgeS005G038082P07LogH4_exact : hsum (q11EdgeS005G038082P07LogY ^ 2) 4 2 = q11EdgeS005G038082P07LogH4 := by
  have hBridge1 : q11EdgeS005G038082P07LogY = N3.frac (-206483676399) (1992539579153) := by simp only [q11EdgeS005G038082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1992539579153 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1992539579153 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3970213974491214352197409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-206483676399 : Int) * (-206483676399 : Int) * (3970213974491214352197409 : Int) = (42635508619246949607201 : Int) * 1992539579153 * 1992539579153 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082P07LogY * q11EdgeS005G038082P07LogY) = N3.frac (42635508619246949607201) (3970213974491214352197409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P07LogY ^ 2) = (q11EdgeS005G038082P07LogY * q11EdgeS005G038082P07LogY) := pow_two q11EdgeS005G038082P07LogY
  have hBridge8 : (q11EdgeS005G038082P07LogY ^ 2) = N3.frac (42635508619246949607201) (3970213974491214352197409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082P07LogH4 = N3.frac (4005097572452416401876028) (35731925770420929169776681) := by simp only [q11EdgeS005G038082P07LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G038082P07LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G038082P07LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3970213974491214352197409 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3970213974491214352197409 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (42635508619246949607201 : Int) * (1 : Int) * (3970213974491214352197409 : Int) = (3875955329022449964291 : Int) * 3970213974491214352197409 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G038082P07LogY ^ 2) * q11EdgeS005G038082P07LogH5) = N3.frac (3875955329022449964291) (3970213974491214352197409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3970213974491214352197409 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (35731925770420929169776681 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3970213974491214352197409 + (3875955329022449964291 : Int) * 9) * (35731925770420929169776681 : Int) = (4005097572452416401876028 : Int) * 9 * 3970213974491214352197409 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G038082P07LogY ^ 2) * q11EdgeS005G038082P07LogH5)) = N3.frac (4005097572452416401876028) (35731925770420929169776681) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (35731925770420929169776681 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (35731925770420929169776681 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4005097572452416401876028 : Int) * 35731925770420929169776681 = (4005097572452416401876028 : Int) * 35731925770420929169776681 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G038082P07LogY ^ 2) * q11EdgeS005G038082P07LogH5)) = q11EdgeS005G038082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G038082P07LogY ^ 2) 4 1 q11EdgeS005G038082P07LogH5 q11EdgeS005G038082P07LogH4 q11EdgeS005G038082P07LogH5_exact hBridge32
theorem q11EdgeS005G038082P07LogH3_exact : hsum (q11EdgeS005G038082P07LogY ^ 2) 3 3 = q11EdgeS005G038082P07LogH3 := by
  have hBridge1 : q11EdgeS005G038082P07LogY = N3.frac (-206483676399) (1992539579153) := by simp only [q11EdgeS005G038082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1992539579153 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1992539579153 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3970213974491214352197409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-206483676399 : Int) * (-206483676399 : Int) * (3970213974491214352197409 : Int) = (42635508619246949607201 : Int) * 1992539579153 * 1992539579153 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082P07LogY * q11EdgeS005G038082P07LogY) = N3.frac (42635508619246949607201) (3970213974491214352197409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P07LogY ^ 2) = (q11EdgeS005G038082P07LogY * q11EdgeS005G038082P07LogY) := pow_two q11EdgeS005G038082P07LogY
  have hBridge8 : (q11EdgeS005G038082P07LogY ^ 2) = N3.frac (42635508619246949607201) (3970213974491214352197409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082P07LogH3 = N3.frac (15895411848189607095354220747372045877413427040325) (110338193022717273928218192236140165204468344192967) := by simp only [q11EdgeS005G038082P07LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G038082P07LogH4 = N3.frac (4005097572452416401876028) (35731925770420929169776681) := by simp only [q11EdgeS005G038082P07LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3970213974491214352197409 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (35731925770420929169776681 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (15762599003245324846888313176591452172066906313281 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (42635508619246949607201 : Int) * (4005097572452416401876028 : Int) * (15762599003245324846888313176591452172066906313281 : Int) = (18973263563468892637986795825799100763788675292 : Int) * 3970213974491214352197409 * 35731925770420929169776681 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G038082P07LogY ^ 2) * q11EdgeS005G038082P07LogH4) = N3.frac (18973263563468892637986795825799100763788675292) (15762599003245324846888313176591452172066906313281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (15762599003245324846888313176591452172066906313281 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (110338193022717273928218192236140165204468344192967 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 15762599003245324846888313176591452172066906313281 + (18973263563468892637986795825799100763788675292 : Int) * 7) * (110338193022717273928218192236140165204468344192967 : Int) = (15895411848189607095354220747372045877413427040325 : Int) * 7 * 15762599003245324846888313176591452172066906313281 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G038082P07LogY ^ 2) * q11EdgeS005G038082P07LogH4)) = N3.frac (15895411848189607095354220747372045877413427040325) (110338193022717273928218192236140165204468344192967) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (110338193022717273928218192236140165204468344192967 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (110338193022717273928218192236140165204468344192967 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (15895411848189607095354220747372045877413427040325 : Int) * 110338193022717273928218192236140165204468344192967 = (15895411848189607095354220747372045877413427040325 : Int) * 110338193022717273928218192236140165204468344192967 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G038082P07LogY ^ 2) * q11EdgeS005G038082P07LogH4)) = q11EdgeS005G038082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G038082P07LogY ^ 2) 3 2 q11EdgeS005G038082P07LogH4 q11EdgeS005G038082P07LogH3 q11EdgeS005G038082P07LogH4_exact hBridge32
theorem q11EdgeS005G038082P07LogH2_exact : hsum (q11EdgeS005G038082P07LogY ^ 2) 2 4 = q11EdgeS005G038082P07LogH2 := by
  have hBridge1 : q11EdgeS005G038082P07LogY = N3.frac (-206483676399) (1992539579153) := by simp only [q11EdgeS005G038082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1992539579153 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1992539579153 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3970213974491214352197409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-206483676399 : Int) * (-206483676399 : Int) * (3970213974491214352197409 : Int) = (42635508619246949607201 : Int) * 1992539579153 * 1992539579153 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082P07LogY * q11EdgeS005G038082P07LogY) = N3.frac (42635508619246949607201) (3970213974491214352197409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P07LogY ^ 2) = (q11EdgeS005G038082P07LogY * q11EdgeS005G038082P07LogY) := pow_two q11EdgeS005G038082P07LogY
  have hBridge8 : (q11EdgeS005G038082P07LogY ^ 2) = N3.frac (42635508619246949607201) (3970213974491214352197409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082P07LogH2 = N3.frac (63064968671885852114592359138208381216441379640817441566757353124980046304) (312904454184929374578060342196585557043022453356278139279262956586552444645) := by simp only [q11EdgeS005G038082P07LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G038082P07LogH3 = N3.frac (15895411848189607095354220747372045877413427040325) (110338193022717273928218192236140165204468344192967) := by simp only [q11EdgeS005G038082P07LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3970213974491214352197409 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (110338193022717273928218192236140165204468344192967 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (62580890836985874915612068439317111408604490671255627855852591317310488929 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (42635508619246949607201 : Int) * (15895411848189607095354220747372045877413427040325 : Int) * (62580890836985874915612068439317111408604490671255627855852591317310488929 : Int) = (96815566979995439796058139778253961567377793912362742180952361533911475 : Int) * 3970213974491214352197409 * 110338193022717273928218192236140165204468344192967 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G038082P07LogY ^ 2) * q11EdgeS005G038082P07LogH3) = N3.frac (96815566979995439796058139778253961567377793912362742180952361533911475) (62580890836985874915612068439317111408604490671255627855852591317310488929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (62580890836985874915612068439317111408604490671255627855852591317310488929 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (312904454184929374578060342196585557043022453356278139279262956586552444645 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 62580890836985874915612068439317111408604490671255627855852591317310488929 + (96815566979995439796058139778253961567377793912362742180952361533911475 : Int) * 5) * (312904454184929374578060342196585557043022453356278139279262956586552444645 : Int) = (63064968671885852114592359138208381216441379640817441566757353124980046304 : Int) * 5 * 62580890836985874915612068439317111408604490671255627855852591317310488929 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G038082P07LogY ^ 2) * q11EdgeS005G038082P07LogH3)) = N3.frac (63064968671885852114592359138208381216441379640817441566757353124980046304) (312904454184929374578060342196585557043022453356278139279262956586552444645) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (312904454184929374578060342196585557043022453356278139279262956586552444645 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (312904454184929374578060342196585557043022453356278139279262956586552444645 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (63064968671885852114592359138208381216441379640817441566757353124980046304 : Int) * 312904454184929374578060342196585557043022453356278139279262956586552444645 = (63064968671885852114592359138208381216441379640817441566757353124980046304 : Int) * 312904454184929374578060342196585557043022453356278139279262956586552444645 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G038082P07LogY ^ 2) * q11EdgeS005G038082P07LogH3)) = q11EdgeS005G038082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G038082P07LogY ^ 2) 2 3 q11EdgeS005G038082P07LogH3 q11EdgeS005G038082P07LogH2 q11EdgeS005G038082P07LogH3_exact hBridge32
theorem q11EdgeS005G038082P07LogH1_exact : hsum (q11EdgeS005G038082P07LogY ^ 2) 1 5 = q11EdgeS005G038082P07LogH1 := by
  have hBridge1 : q11EdgeS005G038082P07LogY = N3.frac (-206483676399) (1992539579153) := by simp only [q11EdgeS005G038082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1992539579153 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1992539579153 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3970213974491214352197409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-206483676399 : Int) * (-206483676399 : Int) * (3970213974491214352197409 : Int) = (42635508619246949607201 : Int) * 1992539579153 * 1992539579153 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082P07LogY * q11EdgeS005G038082P07LogY) = N3.frac (42635508619246949607201) (3970213974491214352197409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P07LogY ^ 2) = (q11EdgeS005G038082P07LogY * q11EdgeS005G038082P07LogY) := pow_two q11EdgeS005G038082P07LogY
  have hBridge8 : (q11EdgeS005G038082P07LogY ^ 2) = N3.frac (42635508619246949607201) (3970213974491214352197409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082P07LogH1 = N3.frac (1250364057731700726215202033156046444797559330505381566232579552609033789208000091336519483360430117) (3726892910056657625745088352098277222921568625856975213923225468418772803003063943711312829754774415) := by simp only [q11EdgeS005G038082P07LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G038082P07LogH2 = N3.frac (63064968671885852114592359138208381216441379640817441566757353124980046304) (312904454184929374578060342196585557043022453356278139279262956586552444645) := by simp only [q11EdgeS005G038082P07LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3970213974491214352197409 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (312904454184929374578060342196585557043022453356278139279262956586552444645 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1242297636685552541915029450699425740973856208618991737974408489472924267667687981237104276584924805 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (42635508619246949607201 : Int) * (63064968671885852114592359138208381216441379640817441566757353124980046304 : Int) * (1242297636685552541915029450699425740973856208618991737974408489472924267667687981237104276584924805 : Int) = (2688807015382728100057527485540234607901040628796609419390354378703173846770703366471735591835104 : Int) * 3970213974491214352197409 * 312904454184929374578060342196585557043022453356278139279262956586552444645 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G038082P07LogY ^ 2) * q11EdgeS005G038082P07LogH2) = N3.frac (2688807015382728100057527485540234607901040628796609419390354378703173846770703366471735591835104) (1242297636685552541915029450699425740973856208618991737974408489472924267667687981237104276584924805) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1242297636685552541915029450699425740973856208618991737974408489472924267667687981237104276584924805 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3726892910056657625745088352098277222921568625856975213923225468418772803003063943711312829754774415 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1242297636685552541915029450699425740973856208618991737974408489472924267667687981237104276584924805 + (2688807015382728100057527485540234607901040628796609419390354378703173846770703366471735591835104 : Int) * 3) * (3726892910056657625745088352098277222921568625856975213923225468418772803003063943711312829754774415 : Int) = (1250364057731700726215202033156046444797559330505381566232579552609033789208000091336519483360430117 : Int) * 3 * 1242297636685552541915029450699425740973856208618991737974408489472924267667687981237104276584924805 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G038082P07LogY ^ 2) * q11EdgeS005G038082P07LogH2)) = N3.frac (1250364057731700726215202033156046444797559330505381566232579552609033789208000091336519483360430117) (3726892910056657625745088352098277222921568625856975213923225468418772803003063943711312829754774415) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3726892910056657625745088352098277222921568625856975213923225468418772803003063943711312829754774415 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3726892910056657625745088352098277222921568625856975213923225468418772803003063943711312829754774415 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1250364057731700726215202033156046444797559330505381566232579552609033789208000091336519483360430117 : Int) * 3726892910056657625745088352098277222921568625856975213923225468418772803003063943711312829754774415 = (1250364057731700726215202033156046444797559330505381566232579552609033789208000091336519483360430117 : Int) * 3726892910056657625745088352098277222921568625856975213923225468418772803003063943711312829754774415 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G038082P07LogY ^ 2) * q11EdgeS005G038082P07LogH2)) = q11EdgeS005G038082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G038082P07LogY ^ 2) 1 4 q11EdgeS005G038082P07LogH2 q11EdgeS005G038082P07LogH1 q11EdgeS005G038082P07LogH2_exact hBridge32
theorem q11EdgeS005G038082P07LogH0_exact : hsum (q11EdgeS005G038082P07LogY ^ 2) 0 6 = q11EdgeS005G038082P07LogH0 := by
  have hBridge1 : q11EdgeS005G038082P07LogY = N3.frac (-206483676399) (1992539579153) := by simp only [q11EdgeS005G038082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1992539579153 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1992539579153 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3970213974491214352197409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-206483676399 : Int) * (-206483676399 : Int) * (3970213974491214352197409 : Int) = (42635508619246949607201 : Int) * 1992539579153 * 1992539579153 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082P07LogY * q11EdgeS005G038082P07LogY) = N3.frac (42635508619246949607201) (3970213974491214352197409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P07LogY ^ 2) = (q11EdgeS005G038082P07LogY * q11EdgeS005G038082P07LogY) := pow_two q11EdgeS005G038082P07LogY
  have hBridge8 : (q11EdgeS005G038082P07LogY ^ 2) = N3.frac (42635508619246949607201) (3970213974491214352197409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082P07LogH0 = N3.frac (4949957406833262346934800465425884913874384496014764780854280748168843016127157766660852954629451534466160872558454634321084) (4932187437646390174663136499587606423022846699083495802454405861039355220879502532565219615990212410817353199193154780830245) := by simp only [q11EdgeS005G038082P07LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G038082P07LogH1 = N3.frac (1250364057731700726215202033156046444797559330505381566232579552609033789208000091336519483360430117) (3726892910056657625745088352098277222921568625856975213923225468418772803003063943711312829754774415) := by simp only [q11EdgeS005G038082P07LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3970213974491214352197409 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3726892910056657625745088352098277222921568625856975213923225468418772803003063943711312829754774415 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4932187437646390174663136499587606423022846699083495802454405861039355220879502532565219615990212410817353199193154780830245 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (42635508619246949607201 : Int) * (1250364057731700726215202033156046444797559330505381566232579552609033789208000091336519483360430117 : Int) * (4932187437646390174663136499587606423022846699083495802454405861039355220879502532565219615990212410817353199193154780830245 : Int) = (17769969186872172271663965838278490851537796931268978399874887129487795247655234095633338639239123648807673365299853490839 : Int) * 3970213974491214352197409 * 3726892910056657625745088352098277222921568625856975213923225468418772803003063943711312829754774415 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G038082P07LogY ^ 2) * q11EdgeS005G038082P07LogH1) = N3.frac (17769969186872172271663965838278490851537796931268978399874887129487795247655234095633338639239123648807673365299853490839) (4932187437646390174663136499587606423022846699083495802454405861039355220879502532565219615990212410817353199193154780830245) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4932187437646390174663136499587606423022846699083495802454405861039355220879502532565219615990212410817353199193154780830245 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (4932187437646390174663136499587606423022846699083495802454405861039355220879502532565219615990212410817353199193154780830245 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4932187437646390174663136499587606423022846699083495802454405861039355220879502532565219615990212410817353199193154780830245 + (17769969186872172271663965838278490851537796931268978399874887129487795247655234095633338639239123648807673365299853490839 : Int) * 1) * (4932187437646390174663136499587606423022846699083495802454405861039355220879502532565219615990212410817353199193154780830245 : Int) = (4949957406833262346934800465425884913874384496014764780854280748168843016127157766660852954629451534466160872558454634321084 : Int) * 1 * 4932187437646390174663136499587606423022846699083495802454405861039355220879502532565219615990212410817353199193154780830245 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G038082P07LogY ^ 2) * q11EdgeS005G038082P07LogH1)) = N3.frac (4949957406833262346934800465425884913874384496014764780854280748168843016127157766660852954629451534466160872558454634321084) (4932187437646390174663136499587606423022846699083495802454405861039355220879502532565219615990212410817353199193154780830245) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4932187437646390174663136499587606423022846699083495802454405861039355220879502532565219615990212410817353199193154780830245 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4932187437646390174663136499587606423022846699083495802454405861039355220879502532565219615990212410817353199193154780830245 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4949957406833262346934800465425884913874384496014764780854280748168843016127157766660852954629451534466160872558454634321084 : Int) * 4932187437646390174663136499587606423022846699083495802454405861039355220879502532565219615990212410817353199193154780830245 = (4949957406833262346934800465425884913874384496014764780854280748168843016127157766660852954629451534466160872558454634321084 : Int) * 4932187437646390174663136499587606423022846699083495802454405861039355220879502532565219615990212410817353199193154780830245 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G038082P07LogY ^ 2) * q11EdgeS005G038082P07LogH1)) = q11EdgeS005G038082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G038082P07LogY ^ 2) 0 5 q11EdgeS005G038082P07LogH1 q11EdgeS005G038082P07LogH0 q11EdgeS005G038082P07LogH1_exact hBridge32
theorem q11EdgeS005G038082P07LogP0_exact : (q11EdgeS005G038082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G038082P07LogP0 := by
  have hBridge1 : q11EdgeS005G038082P07LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G038082P07LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G038082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G038082P07LogP1_exact : (q11EdgeS005G038082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G038082P07LogP1 := by
  have hBridge1 : q11EdgeS005G038082P07LogP1 = N3.frac (42635508619246949607201) (3970213974491214352197409) := by simp only [q11EdgeS005G038082P07LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082P07LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G038082P07LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082P07LogY = N3.frac (-206483676399) (1992539579153) := by simp only [q11EdgeS005G038082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1992539579153 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1992539579153 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3970213974491214352197409 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-206483676399 : Int) * (-206483676399 : Int) * (3970213974491214352197409 : Int) = (42635508619246949607201 : Int) * 1992539579153 * 1992539579153 := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082P07LogY * q11EdgeS005G038082P07LogY) = N3.frac (42635508619246949607201) (3970213974491214352197409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P07LogY ^ 2) = (q11EdgeS005G038082P07LogY * q11EdgeS005G038082P07LogY) := pow_two q11EdgeS005G038082P07LogY
  have hBridge10 : (q11EdgeS005G038082P07LogY ^ 2) = N3.frac (42635508619246949607201) (3970213974491214352197409) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3970213974491214352197409 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3970213974491214352197409 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (42635508619246949607201 : Int) * (3970213974491214352197409 : Int) = (42635508619246949607201 : Int) * 1 * 3970213974491214352197409 := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082P07LogP0 * (q11EdgeS005G038082P07LogY ^ 2)) = N3.frac (42635508619246949607201) (3970213974491214352197409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3970213974491214352197409 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3970213974491214352197409 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (42635508619246949607201 : Int) * 3970213974491214352197409 = (42635508619246949607201 : Int) * 3970213974491214352197409 := by decide +kernel
  have hBridge19 : (q11EdgeS005G038082P07LogP0 * (q11EdgeS005G038082P07LogY ^ 2)) = q11EdgeS005G038082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P07LogY ^ 2) 0 q11EdgeS005G038082P07LogP0 q11EdgeS005G038082P07LogP1 q11EdgeS005G038082P07LogP0_exact hBridge19
theorem q11EdgeS005G038082P07LogP2_exact : (q11EdgeS005G038082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G038082P07LogP2 := by
  have hBridge1 : q11EdgeS005G038082P07LogP2 = N3.frac (1817786595221880931373614784039334728191054401) (15762599003245324846888313176591452172066906313281) := by simp only [q11EdgeS005G038082P07LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082P07LogP1 = N3.frac (42635508619246949607201) (3970213974491214352197409) := by simp only [q11EdgeS005G038082P07LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082P07LogY = N3.frac (-206483676399) (1992539579153) := by simp only [q11EdgeS005G038082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1992539579153 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1992539579153 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3970213974491214352197409 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-206483676399 : Int) * (-206483676399 : Int) * (3970213974491214352197409 : Int) = (42635508619246949607201 : Int) * 1992539579153 * 1992539579153 := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082P07LogY * q11EdgeS005G038082P07LogY) = N3.frac (42635508619246949607201) (3970213974491214352197409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P07LogY ^ 2) = (q11EdgeS005G038082P07LogY * q11EdgeS005G038082P07LogY) := pow_two q11EdgeS005G038082P07LogY
  have hBridge10 : (q11EdgeS005G038082P07LogY ^ 2) = N3.frac (42635508619246949607201) (3970213974491214352197409) := hBridge9.trans hBridge8
  have hInt11 : (3970213974491214352197409 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3970213974491214352197409 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (15762599003245324846888313176591452172066906313281 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (42635508619246949607201 : Int) * (42635508619246949607201 : Int) * (15762599003245324846888313176591452172066906313281 : Int) = (1817786595221880931373614784039334728191054401 : Int) * 3970213974491214352197409 * 3970213974491214352197409 := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082P07LogP1 * (q11EdgeS005G038082P07LogY ^ 2)) = N3.frac (1817786595221880931373614784039334728191054401) (15762599003245324846888313176591452172066906313281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15762599003245324846888313176591452172066906313281 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (15762599003245324846888313176591452172066906313281 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1817786595221880931373614784039334728191054401 : Int) * 15762599003245324846888313176591452172066906313281 = (1817786595221880931373614784039334728191054401 : Int) * 15762599003245324846888313176591452172066906313281 := by decide +kernel
  have hBridge19 : (q11EdgeS005G038082P07LogP1 * (q11EdgeS005G038082P07LogY ^ 2)) = q11EdgeS005G038082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P07LogY ^ 2) 1 q11EdgeS005G038082P07LogP1 q11EdgeS005G038082P07LogP2 q11EdgeS005G038082P07LogP1_exact hBridge19
theorem q11EdgeS005G038082P07LogP3_exact : (q11EdgeS005G038082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G038082P07LogP3 := by
  have hBridge1 : q11EdgeS005G038082P07LogP3 = N3.frac (77502256048534070352636787313537985647109722347793521204608972341601) (62580890836985874915612068439317111408604490671255627855852591317310488929) := by simp only [q11EdgeS005G038082P07LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082P07LogP2 = N3.frac (1817786595221880931373614784039334728191054401) (15762599003245324846888313176591452172066906313281) := by simp only [q11EdgeS005G038082P07LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082P07LogY = N3.frac (-206483676399) (1992539579153) := by simp only [q11EdgeS005G038082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1992539579153 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1992539579153 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3970213974491214352197409 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-206483676399 : Int) * (-206483676399 : Int) * (3970213974491214352197409 : Int) = (42635508619246949607201 : Int) * 1992539579153 * 1992539579153 := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082P07LogY * q11EdgeS005G038082P07LogY) = N3.frac (42635508619246949607201) (3970213974491214352197409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P07LogY ^ 2) = (q11EdgeS005G038082P07LogY * q11EdgeS005G038082P07LogY) := pow_two q11EdgeS005G038082P07LogY
  have hBridge10 : (q11EdgeS005G038082P07LogY ^ 2) = N3.frac (42635508619246949607201) (3970213974491214352197409) := hBridge9.trans hBridge8
  have hInt11 : (15762599003245324846888313176591452172066906313281 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3970213974491214352197409 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (62580890836985874915612068439317111408604490671255627855852591317310488929 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1817786595221880931373614784039334728191054401 : Int) * (42635508619246949607201 : Int) * (62580890836985874915612068439317111408604490671255627855852591317310488929 : Int) = (77502256048534070352636787313537985647109722347793521204608972341601 : Int) * 15762599003245324846888313176591452172066906313281 * 3970213974491214352197409 := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082P07LogP2 * (q11EdgeS005G038082P07LogY ^ 2)) = N3.frac (77502256048534070352636787313537985647109722347793521204608972341601) (62580890836985874915612068439317111408604490671255627855852591317310488929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (62580890836985874915612068439317111408604490671255627855852591317310488929 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (62580890836985874915612068439317111408604490671255627855852591317310488929 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (77502256048534070352636787313537985647109722347793521204608972341601 : Int) * 62580890836985874915612068439317111408604490671255627855852591317310488929 = (77502256048534070352636787313537985647109722347793521204608972341601 : Int) * 62580890836985874915612068439317111408604490671255627855852591317310488929 := by decide +kernel
  have hBridge19 : (q11EdgeS005G038082P07LogP2 * (q11EdgeS005G038082P07LogY ^ 2)) = q11EdgeS005G038082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P07LogY ^ 2) 2 q11EdgeS005G038082P07LogP2 q11EdgeS005G038082P07LogP3 q11EdgeS005G038082P07LogP2_exact hBridge19
theorem q11EdgeS005G038082P07LogP4_exact : (q11EdgeS005G038082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G038082P07LogP4 := by
  have hBridge1 : q11EdgeS005G038082P07LogP4 = N3.frac (3304348105768358390523374929948267996622945645183194110686200884365592897829577640141468801) (248459527337110508383005890139885148194771241723798347594881697894584853533537596247420855316984961) := by simp only [q11EdgeS005G038082P07LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082P07LogP3 = N3.frac (77502256048534070352636787313537985647109722347793521204608972341601) (62580890836985874915612068439317111408604490671255627855852591317310488929) := by simp only [q11EdgeS005G038082P07LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082P07LogY = N3.frac (-206483676399) (1992539579153) := by simp only [q11EdgeS005G038082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1992539579153 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1992539579153 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3970213974491214352197409 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-206483676399 : Int) * (-206483676399 : Int) * (3970213974491214352197409 : Int) = (42635508619246949607201 : Int) * 1992539579153 * 1992539579153 := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082P07LogY * q11EdgeS005G038082P07LogY) = N3.frac (42635508619246949607201) (3970213974491214352197409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P07LogY ^ 2) = (q11EdgeS005G038082P07LogY * q11EdgeS005G038082P07LogY) := pow_two q11EdgeS005G038082P07LogY
  have hBridge10 : (q11EdgeS005G038082P07LogY ^ 2) = N3.frac (42635508619246949607201) (3970213974491214352197409) := hBridge9.trans hBridge8
  have hInt11 : (62580890836985874915612068439317111408604490671255627855852591317310488929 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3970213974491214352197409 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (248459527337110508383005890139885148194771241723798347594881697894584853533537596247420855316984961 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (77502256048534070352636787313537985647109722347793521204608972341601 : Int) * (42635508619246949607201 : Int) * (248459527337110508383005890139885148194771241723798347594881697894584853533537596247420855316984961 : Int) = (3304348105768358390523374929948267996622945645183194110686200884365592897829577640141468801 : Int) * 62580890836985874915612068439317111408604490671255627855852591317310488929 * 3970213974491214352197409 := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082P07LogP3 * (q11EdgeS005G038082P07LogY ^ 2)) = N3.frac (3304348105768358390523374929948267996622945645183194110686200884365592897829577640141468801) (248459527337110508383005890139885148194771241723798347594881697894584853533537596247420855316984961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (248459527337110508383005890139885148194771241723798347594881697894584853533537596247420855316984961 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (248459527337110508383005890139885148194771241723798347594881697894584853533537596247420855316984961 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3304348105768358390523374929948267996622945645183194110686200884365592897829577640141468801 : Int) * 248459527337110508383005890139885148194771241723798347594881697894584853533537596247420855316984961 = (3304348105768358390523374929948267996622945645183194110686200884365592897829577640141468801 : Int) * 248459527337110508383005890139885148194771241723798347594881697894584853533537596247420855316984961 := by decide +kernel
  have hBridge19 : (q11EdgeS005G038082P07LogP3 * (q11EdgeS005G038082P07LogY ^ 2)) = q11EdgeS005G038082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P07LogY ^ 2) 3 q11EdgeS005G038082P07LogP3 q11EdgeS005G038082P07LogP4 q11EdgeS005G038082P07LogP3_exact hBridge19
theorem q11EdgeS005G038082P07LogP5_exact : (q11EdgeS005G038082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G038082P07LogP5 := by
  have hBridge1 : q11EdgeS005G038082P07LogP5 = N3.frac (140882562144479175243415184253612241393899037621392903961693121113055152167423205857579762968027764069478146436001) (986437487529278034932627299917521284604569339816699160490881172207871044175900506513043923198042482163470639838630956166049) := by simp only [q11EdgeS005G038082P07LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082P07LogP4 = N3.frac (3304348105768358390523374929948267996622945645183194110686200884365592897829577640141468801) (248459527337110508383005890139885148194771241723798347594881697894584853533537596247420855316984961) := by simp only [q11EdgeS005G038082P07LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082P07LogY = N3.frac (-206483676399) (1992539579153) := by simp only [q11EdgeS005G038082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1992539579153 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1992539579153 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3970213974491214352197409 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-206483676399 : Int) * (-206483676399 : Int) * (3970213974491214352197409 : Int) = (42635508619246949607201 : Int) * 1992539579153 * 1992539579153 := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082P07LogY * q11EdgeS005G038082P07LogY) = N3.frac (42635508619246949607201) (3970213974491214352197409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P07LogY ^ 2) = (q11EdgeS005G038082P07LogY * q11EdgeS005G038082P07LogY) := pow_two q11EdgeS005G038082P07LogY
  have hBridge10 : (q11EdgeS005G038082P07LogY ^ 2) = N3.frac (42635508619246949607201) (3970213974491214352197409) := hBridge9.trans hBridge8
  have hInt11 : (248459527337110508383005890139885148194771241723798347594881697894584853533537596247420855316984961 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3970213974491214352197409 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (986437487529278034932627299917521284604569339816699160490881172207871044175900506513043923198042482163470639838630956166049 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3304348105768358390523374929948267996622945645183194110686200884365592897829577640141468801 : Int) * (42635508619246949607201 : Int) * (986437487529278034932627299917521284604569339816699160490881172207871044175900506513043923198042482163470639838630956166049 : Int) = (140882562144479175243415184253612241393899037621392903961693121113055152167423205857579762968027764069478146436001 : Int) * 248459527337110508383005890139885148194771241723798347594881697894584853533537596247420855316984961 * 3970213974491214352197409 := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082P07LogP4 * (q11EdgeS005G038082P07LogY ^ 2)) = N3.frac (140882562144479175243415184253612241393899037621392903961693121113055152167423205857579762968027764069478146436001) (986437487529278034932627299917521284604569339816699160490881172207871044175900506513043923198042482163470639838630956166049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (986437487529278034932627299917521284604569339816699160490881172207871044175900506513043923198042482163470639838630956166049 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (986437487529278034932627299917521284604569339816699160490881172207871044175900506513043923198042482163470639838630956166049 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (140882562144479175243415184253612241393899037621392903961693121113055152167423205857579762968027764069478146436001 : Int) * 986437487529278034932627299917521284604569339816699160490881172207871044175900506513043923198042482163470639838630956166049 = (140882562144479175243415184253612241393899037621392903961693121113055152167423205857579762968027764069478146436001 : Int) * 986437487529278034932627299917521284604569339816699160490881172207871044175900506513043923198042482163470639838630956166049 := by decide +kernel
  have hBridge19 : (q11EdgeS005G038082P07LogP4 * (q11EdgeS005G038082P07LogY ^ 2)) = q11EdgeS005G038082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P07LogY ^ 2) 4 q11EdgeS005G038082P07LogP4 q11EdgeS005G038082P07LogP5 q11EdgeS005G038082P07LogP4_exact hBridge19
theorem q11EdgeS005G038082P07LogP6_exact : (q11EdgeS005G038082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G038082P07LogP6 := by
  have hBridge1 : q11EdgeS005G038082P07LogP6 = N3.frac (6006599692612535892739689115777443623146679575900290975702661210036502646666301314102247714978186241229015169462884696928043005035243201) (3916367897950742639840711083599363181964002151104872669304596235176537013865565650580576953439648025502554580005056883980196269408876462361031567041) := by simp only [q11EdgeS005G038082P07LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082P07LogP5 = N3.frac (140882562144479175243415184253612241393899037621392903961693121113055152167423205857579762968027764069478146436001) (986437487529278034932627299917521284604569339816699160490881172207871044175900506513043923198042482163470639838630956166049) := by simp only [q11EdgeS005G038082P07LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082P07LogY = N3.frac (-206483676399) (1992539579153) := by simp only [q11EdgeS005G038082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1992539579153 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1992539579153 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3970213974491214352197409 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-206483676399 : Int) * (-206483676399 : Int) * (3970213974491214352197409 : Int) = (42635508619246949607201 : Int) * 1992539579153 * 1992539579153 := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082P07LogY * q11EdgeS005G038082P07LogY) = N3.frac (42635508619246949607201) (3970213974491214352197409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P07LogY ^ 2) = (q11EdgeS005G038082P07LogY * q11EdgeS005G038082P07LogY) := pow_two q11EdgeS005G038082P07LogY
  have hBridge10 : (q11EdgeS005G038082P07LogY ^ 2) = N3.frac (42635508619246949607201) (3970213974491214352197409) := hBridge9.trans hBridge8
  have hInt11 : (986437487529278034932627299917521284604569339816699160490881172207871044175900506513043923198042482163470639838630956166049 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3970213974491214352197409 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3916367897950742639840711083599363181964002151104872669304596235176537013865565650580576953439648025502554580005056883980196269408876462361031567041 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (140882562144479175243415184253612241393899037621392903961693121113055152167423205857579762968027764069478146436001 : Int) * (42635508619246949607201 : Int) * (3916367897950742639840711083599363181964002151104872669304596235176537013865565650580576953439648025502554580005056883980196269408876462361031567041 : Int) = (6006599692612535892739689115777443623146679575900290975702661210036502646666301314102247714978186241229015169462884696928043005035243201 : Int) * 986437487529278034932627299917521284604569339816699160490881172207871044175900506513043923198042482163470639838630956166049 * 3970213974491214352197409 := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082P07LogP5 * (q11EdgeS005G038082P07LogY ^ 2)) = N3.frac (6006599692612535892739689115777443623146679575900290975702661210036502646666301314102247714978186241229015169462884696928043005035243201) (3916367897950742639840711083599363181964002151104872669304596235176537013865565650580576953439648025502554580005056883980196269408876462361031567041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3916367897950742639840711083599363181964002151104872669304596235176537013865565650580576953439648025502554580005056883980196269408876462361031567041 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3916367897950742639840711083599363181964002151104872669304596235176537013865565650580576953439648025502554580005056883980196269408876462361031567041 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6006599692612535892739689115777443623146679575900290975702661210036502646666301314102247714978186241229015169462884696928043005035243201 : Int) * 3916367897950742639840711083599363181964002151104872669304596235176537013865565650580576953439648025502554580005056883980196269408876462361031567041 = (6006599692612535892739689115777443623146679575900290975702661210036502646666301314102247714978186241229015169462884696928043005035243201 : Int) * 3916367897950742639840711083599363181964002151104872669304596235176537013865565650580576953439648025502554580005056883980196269408876462361031567041 := by decide +kernel
  have hBridge19 : (q11EdgeS005G038082P07LogP5 * (q11EdgeS005G038082P07LogY ^ 2)) = q11EdgeS005G038082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P07LogY ^ 2) 5 q11EdgeS005G038082P07LogP5 q11EdgeS005G038082P07LogP6 q11EdgeS005G038082P07LogP5_exact hBridge19
def q11EdgeS005G038082P07LogPositive : QI := ⟨((533421112935 : Rat) / 1099511627776), ((266710556469 : Rat) / 549755813888)⟩
theorem q11EdgeS005G038082P07LogPositive_exact : logPos q11EdgeS005G038082P07LogArgument q11EdgeS005G038082P07LogK = q11EdgeS005G038082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G038082P07LogArgument q11EdgeS005G038082P07LogK q11EdgeS005G038082P07LogDown q11EdgeS005G038082P07LogUp q11EdgeS005G038082P07LogY q11EdgeS005G038082P07LogH0 q11EdgeS005G038082P07LogP6 q11EdgeS005G038082P07LogPositive
    q11EdgeS005G038082P07LogDown_exact q11EdgeS005G038082P07LogUp_exact q11EdgeS005G038082P07LogY_exact q11EdgeS005G038082P07LogH0_exact q11EdgeS005G038082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082P07LogDown = N3.frac (893027951377) (1099511627776) := by simp only [q11EdgeS005G038082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G038082P07LogUp = N3.frac (446513975689) (549755813888) := by simp only [q11EdgeS005G038082P07LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G038082P07LogY = N3.frac (-206483676399) (1992539579153) := by simp only [q11EdgeS005G038082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G038082P07LogH0 = N3.frac (4949957406833262346934800465425884913874384496014764780854280748168843016127157766660852954629451534466160872558454634321084) (4932187437646390174663136499587606423022846699083495802454405861039355220879502532565219615990212410817353199193154780830245) := by simp only [q11EdgeS005G038082P07LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G038082P07LogP6 = N3.frac (6006599692612535892739689115777443623146679575900290975702661210036502646666301314102247714978186241229015169462884696928043005035243201) (3916367897950742639840711083599363181964002151104872669304596235176537013865565650580576953439648025502554580005056883980196269408876462361031567041) := by simp only [q11EdgeS005G038082P07LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (893027951377 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G038082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1992539579153 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-206483676399 : Int) * 1 < (0 : Int) * 1992539579153 := by decide +kernel
  have hBridge16 : q11EdgeS005G038082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G038082P07LogY) = N3.frac (206483676399) (1992539579153) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-206483676399) (1992539579153))
  have hInt18 : (1992539579153 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4932187437646390174663136499587606423022846699083495802454405861039355220879502532565219615990212410817353199193154780830245 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (9827578681311651707452920164431282860184542651895863957030543878826013450981717334761500371170158106417086488269686806153886324233882485 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-206483676399 : Int) * (4949957406833262346934800465425884913874384496014764780854280748168843016127157766660852954629451534466160872558454634321084 : Int) * (9827578681311651707452920164431282860184542651895863957030543878826013450981717334761500371170158106417086488269686806153886324233882485 : Int) = (-1022085403381392533793956608854633008274654393610415396136017456778790993156231182526819112265030699597564756825235425924676587718896516 : Int) * 1992539579153 * 4932187437646390174663136499587606423022846699083495802454405861039355220879502532565219615990212410817353199193154780830245 := by decide +kernel
  have hBridge22 : (q11EdgeS005G038082P07LogY * q11EdgeS005G038082P07LogH0) = N3.frac (-1022085403381392533793956608854633008274654393610415396136017456778790993156231182526819112265030699597564756825235425924676587718896516) (9827578681311651707452920164431282860184542651895863957030543878826013450981717334761500371170158106417086488269686806153886324233882485) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (9827578681311651707452920164431282860184542651895863957030543878826013450981717334761500371170158106417086488269686806153886324233882485 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (9827578681311651707452920164431282860184542651895863957030543878826013450981717334761500371170158106417086488269686806153886324233882485 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-1022085403381392533793956608854633008274654393610415396136017456778790993156231182526819112265030699597564756825235425924676587718896516 : Int) * (9827578681311651707452920164431282860184542651895863957030543878826013450981717334761500371170158106417086488269686806153886324233882485 : Int) = (-2044170806762785067587913217709266016549308787220830792272034913557581986312462365053638224530061399195129513650470851849353175437793032 : Int) * 1 * 9827578681311651707452920164431282860184542651895863957030543878826013450981717334761500371170158106417086488269686806153886324233882485 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G038082P07LogY * q11EdgeS005G038082P07LogH0)) = N3.frac (-2044170806762785067587913217709266016549308787220830792272034913557581986312462365053638224530061399195129513650470851849353175437793032) (9827578681311651707452920164431282860184542651895863957030543878826013450981717334761500371170158106417086488269686806153886324233882485) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1992539579153 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (3916367897950742639840711083599363181964002151104872669304596235176537013865565650580576953439648025502554580005056883980196269408876462361031567041 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (7803518043191091990712022713471337715049355806158089702463831923607245276267621507126115452922567152519307514169688712217725822234303314395417283338822245496273 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (206483676399 : Int) * (6006599692612535892739689115777443623146679575900290975702661210036502646666301314102247714978186241229015169462884696928043005035243201 : Int) * (7803518043191091990712022713471337715049355806158089702463831923607245276267621507126115452922567152519307514169688712217725822234303314395417283338822245496273 : Int) = (1240264787187739732167234540926052114385285091661538240916928268936306983471951596679316972378092993177886120300836430401539221240052684705548913199 : Int) * 1992539579153 * 3916367897950742639840711083599363181964002151104872669304596235176537013865565650580576953439648025502554580005056883980196269408876462361031567041 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G038082P07LogY) * q11EdgeS005G038082P07LogP6) = N3.frac (1240264787187739732167234540926052114385285091661538240916928268936306983471951596679316972378092993177886120300836430401539221240052684705548913199) (7803518043191091990712022713471337715049355806158089702463831923607245276267621507126115452922567152519307514169688712217725822234303314395417283338822245496273) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1992539579153 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1992539579153 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3970213974491214352197409 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-206483676399 : Int) * (-206483676399 : Int) * (3970213974491214352197409 : Int) = (42635508619246949607201 : Int) * 1992539579153 * 1992539579153 := by decide +kernel
  have hBridge37 : (q11EdgeS005G038082P07LogY * q11EdgeS005G038082P07LogY) = N3.frac (42635508619246949607201) (3970213974491214352197409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G038082P07LogY ^ 2) = (q11EdgeS005G038082P07LogY * q11EdgeS005G038082P07LogY) := pow_two q11EdgeS005G038082P07LogY
  have hBridge39 : (q11EdgeS005G038082P07LogY ^ 2) = N3.frac (42635508619246949607201) (3970213974491214352197409) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (3970213974491214352197409 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (3970213974491214352197409 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 3970213974491214352197409 - (42635508619246949607201 : Int) * 1) * (3970213974491214352197409 : Int) = (3927578465871967402590208 : Int) * 1 * 3970213974491214352197409 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G038082P07LogY ^ 2)) = N3.frac (3927578465871967402590208) (3970213974491214352197409) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (7803518043191091990712022713471337715049355806158089702463831923607245276267621507126115452922567152519307514169688712217725822234303314395417283338822245496273 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3970213974491214352197409 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (7719717280076413891253358337840147939605869454598218038255694980872427393378826222646038185932957404479024254883968024280534292980672330451741323094437056741376 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3927578465871967402590208 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1240264787187739732167234540926052114385285091661538240916928268936306983471951596679316972378092993177886120300836430401539221240052684705548913199 : Int) * 3970213974491214352197409 * (7719717280076413891253358337840147939605869454598218038255694980872427393378826222646038185932957404479024254883968024280534292980672330451741323094437056741376 : Int) = (1240264787187739732167234540926052114385285091661538240916928268936306983471951596679316972378092993177886120300836430401539221240052684705548913199 : Int) * 7803518043191091990712022713471337715049355806158089702463831923607245276267621507126115452922567152519307514169688712217725822234303314395417283338822245496273 * (3927578465871967402590208 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G038082P07LogY) * q11EdgeS005G038082P07LogP6) / ((1 : Rat) - (q11EdgeS005G038082P07LogY ^ 2))) = N3.frac (1240264787187739732167234540926052114385285091661538240916928268936306983471951596679316972378092993177886120300836430401539221240052684705548913199) (7719717280076413891253358337840147939605869454598218038255694980872427393378826222646038185932957404479024254883968024280534292980672330451741323094437056741376) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (7719717280076413891253358337840147939605869454598218038255694980872427393378826222646038185932957404479024254883968024280534292980672330451741323094437056741376 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (3859858640038206945626679168920073969802934727299109019127847490436213696689413111323019092966478702239512127441984012140267146490336165225870661547218528370688 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (1240264787187739732167234540926052114385285091661538240916928268936306983471951596679316972378092993177886120300836430401539221240052684705548913199 : Int) * (3859858640038206945626679168920073969802934727299109019127847490436213696689413111323019092966478702239512127441984012140267146490336165225870661547218528370688 : Int) = (1240264787187739732167234540926052114385285091661538240916928268936306983471951596679316972378092993177886120300836430401539221240052684705548913199 : Int) * 1 * 7719717280076413891253358337840147939605869454598218038255694980872427393378826222646038185932957404479024254883968024280534292980672330451741323094437056741376 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G038082P07LogY) * q11EdgeS005G038082P07LogP6) / ((1 : Rat) - (q11EdgeS005G038082P07LogY ^ 2)))) = N3.frac (1240264787187739732167234540926052114385285091661538240916928268936306983471951596679316972378092993177886120300836430401539221240052684705548913199) (3859858640038206945626679168920073969802934727299109019127847490436213696689413111323019092966478702239512127441984012140267146490336165225870661547218528370688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G038082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G038082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G038082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G038082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((446513975689 : Int) * 1099511627776 - (893027951377 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G038082P07LogUp - q11EdgeS005G038082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (893027951377 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (893027951377 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (893027951377 : Int) = (1 : Int) * 1099511627776 * (893027951377 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G038082P07LogUp - q11EdgeS005G038082P07LogDown) / q11EdgeS005G038082P07LogDown) = N3.frac (1) (893027951377) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (9827578681311651707452920164431282860184542651895863957030543878826013450981717334761500371170158106417086488269686806153886324233882485 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (3859858640038206945626679168920073969802934727299109019127847490436213696689413111323019092966478702239512127441984012140267146490336165225870661547218528370688 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (19299293200191034728133395844600369849014673636495545095639237452181068483447065556615095464832393511197560637209920060701335732451680826129353307736092641853440 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-2044170806762785067587913217709266016549308787220830792272034913557581986312462365053638224530061399195129513650470851849353175437793032 : Int) * 3859858640038206945626679168920073969802934727299109019127847490436213696689413111323019092966478702239512127441984012140267146490336165225870661547218528370688 - (1240264787187739732167234540926052114385285091661538240916928268936306983471951596679316972378092993177886120300836430401539221240052684705548913199 : Int) * 9827578681311651707452920164431282860184542651895863957030543878826013450981717334761500371170158106417086488269686806153886324233882485) * (19299293200191034728133395844600369849014673636495545095639237452181068483447065556615095464832393511197560637209920060701335732451680826129353307736092641853440 : Int) = (-4014320620609021975788705267336159563591497744321397667618700598766572445337753770105114147093999683587643979505696083702108462544641368058951024271293651481323 : Int) * 9827578681311651707452920164431282860184542651895863957030543878826013450981717334761500371170158106417086488269686806153886324233882485 * 3859858640038206945626679168920073969802934727299109019127847490436213696689413111323019092966478702239512127441984012140267146490336165225870661547218528370688 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G038082P07LogY * q11EdgeS005G038082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G038082P07LogY) * q11EdgeS005G038082P07LogP6) / ((1 : Rat) - (q11EdgeS005G038082P07LogY ^ 2))))) = N3.frac (-4014320620609021975788705267336159563591497744321397667618700598766572445337753770105114147093999683587643979505696083702108462544641368058951024271293651481323) (19299293200191034728133395844600369849014673636495545095639237452181068483447065556615095464832393511197560637209920060701335732451680826129353307736092641853440) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G038082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (19299293200191034728133395844600369849014673636495545095639237452181068483447065556615095464832393511197560637209920060701335732451680826129353307736092641853440 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (1840524024981597397626247009716069207097499240541033277095721955507380340904909663831243082507361746902233184548370367117055485959213335621772127889260544000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-4014320620609021975788705267336159563591497744321397667618700598766572445337753770105114147093999683587643979505696083702108462544641368058951024271293651481323 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 19299293200191034728133395844600369849014673636495545095639237452181068483447065556615095464832393511197560637209920060701335732451680826129353307736092641853440) * (1840524024981597397626247009716069207097499240541033277095721955507380340904909663831243082507361746902233184548370367117055485959213335621772127889260544000000000000000000000 : Int) = (892918591299354353886546877911219771887373467374324178690646907871523828117172196694488876879204369790822184155233785592706641636726431042245415153348738079503795949974195973 : Int) * 19299293200191034728133395844600369849014673636495545095639237452181068483447065556615095464832393511197560637209920060701335732451680826129353307736092641853440 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G038082P07LogY * q11EdgeS005G038082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G038082P07LogY) * q11EdgeS005G038082P07LogP6) / ((1 : Rat) - (q11EdgeS005G038082P07LogY ^ 2))))) + ((q11EdgeS005G038082P07LogK : Rat) * L2.lo)) = N3.frac (892918591299354353886546877911219771887373467374324178690646907871523828117172196694488876879204369790822184155233785592706641636726431042245415153348738079503795949974195973) (1840524024981597397626247009716069207097499240541033277095721955507380340904909663831243082507361746902233184548370367117055485959213335621772127889260544000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (9827578681311651707452920164431282860184542651895863957030543878826013450981717334761500371170158106417086488269686806153886324233882485 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (3859858640038206945626679168920073969802934727299109019127847490436213696689413111323019092966478702239512127441984012140267146490336165225870661547218528370688 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (19299293200191034728133395844600369849014673636495545095639237452181068483447065556615095464832393511197560637209920060701335732451680826129353307736092641853440 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-2044170806762785067587913217709266016549308787220830792272034913557581986312462365053638224530061399195129513650470851849353175437793032 : Int) * 3859858640038206945626679168920073969802934727299109019127847490436213696689413111323019092966478702239512127441984012140267146490336165225870661547218528370688 + (1240264787187739732167234540926052114385285091661538240916928268936306983471951596679316972378092993177886120300836430401539221240052684705548913199 : Int) * 9827578681311651707452920164431282860184542651895863957030543878826013450981717334761500371170158106417086488269686806153886324233882485) * (19299293200191034728133395844600369849014673636495545095639237452181068483447065556615095464832393511197560637209920060701335732451680826129353307736092641853440 : Int) = (-4014320620596619327916827870014487218182237223177544816702085216357403162648390700270394631127206513863863049573917222499100098240625975846550497424238162349333 : Int) * 9827578681311651707452920164431282860184542651895863957030543878826013450981717334761500371170158106417086488269686806153886324233882485 * 3859858640038206945626679168920073969802934727299109019127847490436213696689413111323019092966478702239512127441984012140267146490336165225870661547218528370688 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G038082P07LogY * q11EdgeS005G038082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G038082P07LogY) * q11EdgeS005G038082P07LogP6) / ((1 : Rat) - (q11EdgeS005G038082P07LogY ^ 2))))) = N3.frac (-4014320620596619327916827870014487218182237223177544816702085216357403162648390700270394631127206513863863049573917222499100098240625975846550497424238162349333) (19299293200191034728133395844600369849014673636495545095639237452181068483447065556615095464832393511197560637209920060701335732451680826129353307736092641853440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (19299293200191034728133395844600369849014673636495545095639237452181068483447065556615095464832393511197560637209920060701335732451680826129353307736092641853440 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (893027951377 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (19299293200191034728133395844600369849014673636495545095639237452181068483447065556615095464832393511197560637209920060701335732451680826129353307736092641853440 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-4014320620596619327916827870014487218182237223177544816702085216357403162648390700270394631127206513863863049573917222499100098240625975846550497424238162349333 : Int) * 893027951377 + (1 : Int) * 19299293200191034728133395844600369849014673636495545095639237452181068483447065556615095464832393511197560637209920060701335732451680826129353307736092641853440) * (19299293200191034728133395844600369849014673636495545095639237452181068483447065556615095464832393511197560637209920060701335732451680826129353307736092641853440 : Int) = (-4014320620575008253850856490575253758180480396387750025680204974133730159009273534371631072703287446700180392130993357307306540500802035593936774529808870542613 : Int) * 19299293200191034728133395844600369849014673636495545095639237452181068483447065556615095464832393511197560637209920060701335732451680826129353307736092641853440 * 893027951377 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G038082P07LogY * q11EdgeS005G038082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G038082P07LogY) * q11EdgeS005G038082P07LogP6) / ((1 : Rat) - (q11EdgeS005G038082P07LogY ^ 2))))) + ((q11EdgeS005G038082P07LogUp - q11EdgeS005G038082P07LogDown) / q11EdgeS005G038082P07LogDown)) = N3.frac (-4014320620575008253850856490575253758180480396387750025680204974133730159009273534371631072703287446700180392130993357307306540500802035593936774529808870542613) (19299293200191034728133395844600369849014673636495545095639237452181068483447065556615095464832393511197560637209920060701335732451680826129353307736092641853440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G038082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (19299293200191034728133395844600369849014673636495545095639237452181068483447065556615095464832393511197560637209920060701335732451680826129353307736092641853440 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (1840524024981597397626247009716069207097499240541033277095721955507380340904909663831243082507361746902233184548370367117055485959213335621772127889260544000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-4014320620575008253850856490575253758180480396387750025680204974133730159009273534371631072703287446700180392130993357307306540500802035593936774529808870542613 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 19299293200191034728133395844600369849014673636495545095639237452181068483447065556615095464832393511197560637209920060701335732451680826129353307736092641853440) * (1840524024981597397626247009716069207097499240541033277095721955507380340904909663831243082507361746902233184548370367117055485959213335621772127889260544000000000000000000000 : Int) = (892918591302598155190138422058815829792489619544338370488619615454888107999996090545355589723495990278424292427741941406495959977128009232640349375945522839486797020734550267 : Int) * 19299293200191034728133395844600369849014673636495545095639237452181068483447065556615095464832393511197560637209920060701335732451680826129353307736092641853440 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G038082P07LogY * q11EdgeS005G038082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G038082P07LogY) * q11EdgeS005G038082P07LogP6) / ((1 : Rat) - (q11EdgeS005G038082P07LogY ^ 2))))) + ((q11EdgeS005G038082P07LogUp - q11EdgeS005G038082P07LogDown) / q11EdgeS005G038082P07LogDown)) + ((q11EdgeS005G038082P07LogK : Rat) * L2.hi)) = N3.frac (892918591302598155190138422058815829792489619544338370488619615454888107999996090545355589723495990278424292427741941406495959977128009232640349375945522839486797020734550267) (1840524024981597397626247009716069207097499240541033277095721955507380340904909663831243082507361746902233184548370367117055485959213335621772127889260544000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1840524024981597397626247009716069207097499240541033277095721955507380340904909663831243082507361746902233184548370367117055485959213335621772127889260544000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (533421112935 : Int) * 1840524024981597397626247009716069207097499240541033277095721955507380340904909663831243082507361746902233184548370367117055485959213335621772127889260544000000000000000000000 ≤ (892918591299354353886546877911219771887373467374324178690646907871523828117172196694488876879204369790822184155233785592706641636726431042245415153348738079503795949974195973 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (892918591299354353886546877911219771887373467374324178690646907871523828117172196694488876879204369790822184155233785592706641636726431042245415153348738079503795949974195973 : Int) * 1099511627776 < ((533421112935 : Int)+1) * 1840524024981597397626247009716069207097499240541033277095721955507380340904909663831243082507361746902233184548370367117055485959213335621772127889260544000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G038082P07LogY * q11EdgeS005G038082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G038082P07LogY) * q11EdgeS005G038082P07LogP6) / ((1 : Rat) - (q11EdgeS005G038082P07LogY ^ 2))))) + ((q11EdgeS005G038082P07LogK : Rat) * L2.lo))) = N3.frac (533421112935) 1099511627776 := root129_rdn_cert (533421112935 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1840524024981597397626247009716069207097499240541033277095721955507380340904909663831243082507361746902233184548370367117055485959213335621772127889260544000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((533421112938 : Int)-1) * 1840524024981597397626247009716069207097499240541033277095721955507380340904909663831243082507361746902233184548370367117055485959213335621772127889260544000000000000000000000 < (892918591302598155190138422058815829792489619544338370488619615454888107999996090545355589723495990278424292427741941406495959977128009232640349375945522839486797020734550267 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (892918591302598155190138422058815829792489619544338370488619615454888107999996090545355589723495990278424292427741941406495959977128009232640349375945522839486797020734550267 : Int) * 1099511627776 ≤ (533421112938 : Int) * 1840524024981597397626247009716069207097499240541033277095721955507380340904909663831243082507361746902233184548370367117055485959213335621772127889260544000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G038082P07LogY * q11EdgeS005G038082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G038082P07LogY) * q11EdgeS005G038082P07LogP6) / ((1 : Rat) - (q11EdgeS005G038082P07LogY ^ 2))))) + ((q11EdgeS005G038082P07LogUp - q11EdgeS005G038082P07LogDown) / q11EdgeS005G038082P07LogDown)) + ((q11EdgeS005G038082P07LogK : Rat) * L2.hi))) = N3.frac (533421112938) 1099511627776 := root129_rup_cert (533421112938 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G038082P07LogPositive.lo = N3.frac (533421112935) (1099511627776) := by simp only [q11EdgeS005G038082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G038082P07LogPositive.hi = N3.frac (266710556469) (549755813888) := by simp only [q11EdgeS005G038082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (533421112935 : Int) * 1099511627776 = (533421112935 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G038082P07LogY * q11EdgeS005G038082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G038082P07LogY) * q11EdgeS005G038082P07LogP6) / ((1 : Rat) - (q11EdgeS005G038082P07LogY ^ 2))))) + ((q11EdgeS005G038082P07LogK : Rat) * L2.lo))) = q11EdgeS005G038082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (533421112938 : Int) * 549755813888 = (266710556469 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G038082P07LogY * q11EdgeS005G038082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G038082P07LogY) * q11EdgeS005G038082P07LogP6) / ((1 : Rat) - (q11EdgeS005G038082P07LogY ^ 2))))) + ((q11EdgeS005G038082P07LogUp - q11EdgeS005G038082P07LogDown) / q11EdgeS005G038082P07LogDown)) + ((q11EdgeS005G038082P07LogK : Rat) * L2.hi))) = q11EdgeS005G038082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G038082P07LogValue : QI := ⟨((533421112935 : Rat) / 1099511627776), ((266710556469 : Rat) / 549755813888)⟩
theorem q11EdgeS005G038082P07LogValue_exact : logI q11EdgeS005G038082P07LogArgument = q11EdgeS005G038082P07LogValue := by
  refine q11LogI082_exact q11EdgeS005G038082P07LogArgument q11EdgeS005G038082P07LogK q11EdgeS005G038082P07LogPositive q11EdgeS005G038082P07LogValue q11EdgeS005G038082P07LogK_exact q11EdgeS005G038082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082P07LogArgument = N3.frac (21607427607690808754368886335046533942834452089) (13301721331527178026347847395083749589969140625) := by simp only [q11EdgeS005G038082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (13301721331527178026347847395083749589969140625 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 13301721331527178026347847395083749589969140625 < (21607427607690808754368886335046533942834452089 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G038082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G038082P07LogPositive.lo = N3.frac (533421112935) (1099511627776) := by simp only [q11EdgeS005G038082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G038082P07LogPositive.hi = N3.frac (266710556469) (549755813888) := by simp only [q11EdgeS005G038082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G038082P07LogValue.lo = N3.frac (533421112935) (1099511627776) := by simp only [q11EdgeS005G038082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G038082P07LogValue.hi = N3.frac (266710556469) (549755813888) := by simp only [q11EdgeS005G038082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (533421112935 : Int) * 1099511627776 = (533421112935 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G038082P07LogPositive.lo = q11EdgeS005G038082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (266710556469 : Int) * 549755813888 = (266710556469 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G038082P07LogPositive.hi = q11EdgeS005G038082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G038082P07AtanMagnitude : Rat := ((146673285863190681548533 : Rat) / 9714670441428125000000)
def q11EdgeS005G038082P07AtanReduced : Rat := ((9714670441428125000000 : Rat) / 146673285863190681548533)
def q11EdgeS005G038082P07AtanRatio : Rat := ((9714670441428125000000 : Rat) / 146673285863190681548533)
def q11EdgeS005G038082P07AtanDown : Rat := ((18206098417 : Rat) / 274877906944)
def q11EdgeS005G038082P07AtanUp : Rat := ((72824393669 : Rat) / 1099511627776)
def q11EdgeS005G038082P07AtanIndex : Nat := 0
theorem q11EdgeS005G038082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G038082P07AtanArgument = q11EdgeS005G038082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS005G038082P07AtanArgument = N3.frac (-146673285863190681548533) (9714670441428125000000) := by simp only [q11EdgeS005G038082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (9714670441428125000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-146673285863190681548533 : Int) * 1 < (0 : Int) * 9714670441428125000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G038082P07AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G038082P07AtanArgument) = N3.frac (146673285863190681548533) (9714670441428125000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-146673285863190681548533) (9714670441428125000000))
  have hBridge8 : q11EdgeS005G038082P07AtanMagnitude = N3.frac (146673285863190681548533) (9714670441428125000000) := by simp only [q11EdgeS005G038082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (9714670441428125000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (9714670441428125000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (146673285863190681548533 : Int) * 9714670441428125000000 = (146673285863190681548533 : Int) * 9714670441428125000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G038082P07AtanArgument) = q11EdgeS005G038082P07AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G038082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS005G038082P07AtanMagnitude = q11EdgeS005G038082P07AtanReduced := by
  have hBridge1 : q11EdgeS005G038082P07AtanMagnitude = N3.frac (146673285863190681548533) (9714670441428125000000) := by simp only [q11EdgeS005G038082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (9714670441428125000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 9714670441428125000000 < (146673285863190681548533 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G038082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (9714670441428125000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (146673285863190681548533 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (146673285863190681548533 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 9714670441428125000000 * (146673285863190681548533 : Int) = (9714670441428125000000 : Int) * 1 * (146673285863190681548533 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G038082P07AtanMagnitude) = N3.frac (9714670441428125000000) (146673285863190681548533) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G038082P07AtanReduced = N3.frac (9714670441428125000000) (146673285863190681548533) := by simp only [q11EdgeS005G038082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (146673285863190681548533 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (146673285863190681548533 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9714670441428125000000 : Int) * 146673285863190681548533 = (9714670441428125000000 : Int) * 146673285863190681548533 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G038082P07AtanMagnitude) = q11EdgeS005G038082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G038082P07AtanIndex_exact : atIdx q11EdgeS005G038082P07AtanReduced = q11EdgeS005G038082P07AtanIndex := by
  have hBridge1 : q11EdgeS005G038082P07AtanReduced = N3.frac (9714670441428125000000) (146673285863190681548533) := by simp only [q11EdgeS005G038082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (146673285863190681548533 : Int) := by decide +kernel
  have hInt11 : 0 < (8 : Int) := by decide +kernel
  have hInt12 : (9714670441428125000000 : Int) * 8 < (1 : Int) * 146673285863190681548533 := by decide +kernel
  have hBridge13 : q11EdgeS005G038082P07AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS005G038082P07AtanIndex]
theorem q11EdgeS005G038082P07AtanRatio_exact : (q11EdgeS005G038082P07AtanReduced - (q11EdgeS005G038082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS005G038082P07AtanReduced * ((q11EdgeS005G038082P07AtanIndex : Rat) / 4)) = q11EdgeS005G038082P07AtanRatio := by
  have hBridge1 : q11EdgeS005G038082P07AtanReduced = N3.frac (9714670441428125000000) (146673285863190681548533) := by simp only [q11EdgeS005G038082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS005G038082P07AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS005G038082P07AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS005G038082P07AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G038082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (146673285863190681548533 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (146673285863190681548533 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((9714670441428125000000 : Int) * 1 - (0 : Int) * 146673285863190681548533) * (146673285863190681548533 : Int) = (9714670441428125000000 : Int) * 146673285863190681548533 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeS005G038082P07AtanReduced - ((q11EdgeS005G038082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (9714670441428125000000) (146673285863190681548533) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (146673285863190681548533 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9714670441428125000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 146673285863190681548533 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeS005G038082P07AtanReduced * ((q11EdgeS005G038082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G038082P07AtanReduced * ((q11EdgeS005G038082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (146673285863190681548533 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (146673285863190681548533 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (9714670441428125000000 : Int) * 1 * (146673285863190681548533 : Int) = (9714670441428125000000 : Int) * 146673285863190681548533 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G038082P07AtanReduced - ((q11EdgeS005G038082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G038082P07AtanReduced * ((q11EdgeS005G038082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (9714670441428125000000) (146673285863190681548533) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G038082P07AtanRatio = N3.frac (9714670441428125000000) (146673285863190681548533) := by simp only [q11EdgeS005G038082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (146673285863190681548533 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (146673285863190681548533 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (9714670441428125000000 : Int) * 146673285863190681548533 = (9714670441428125000000 : Int) * 146673285863190681548533 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G038082P07AtanReduced - ((q11EdgeS005G038082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G038082P07AtanReduced * ((q11EdgeS005G038082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G038082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G038082P07AtanDown_exact : rdn q11EdgeS005G038082P07AtanRatio = q11EdgeS005G038082P07AtanDown := by
  have hBridge1 : q11EdgeS005G038082P07AtanRatio = N3.frac (9714670441428125000000) (146673285863190681548533) := by simp only [q11EdgeS005G038082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (146673285863190681548533 : Nat) := by decide +kernel
  have hInt3 : (72824393668 : Int) * 146673285863190681548533 ≤ (9714670441428125000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (9714670441428125000000 : Int) * 1099511627776 < ((72824393668 : Int)+1) * 146673285863190681548533 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G038082P07AtanRatio) = N3.frac (72824393668) 1099511627776 := root129_rdn_cert (72824393668 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G038082P07AtanDown = N3.frac (18206098417) (274877906944) := by simp only [q11EdgeS005G038082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (72824393668 : Int) * 274877906944 = (18206098417 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G038082P07AtanRatio) = q11EdgeS005G038082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G038082P07AtanUp_exact : rup q11EdgeS005G038082P07AtanRatio = q11EdgeS005G038082P07AtanUp := by
  have hBridge1 : q11EdgeS005G038082P07AtanRatio = N3.frac (9714670441428125000000) (146673285863190681548533) := by simp only [q11EdgeS005G038082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (146673285863190681548533 : Nat) := by decide +kernel
  have hInt3 : ((72824393669 : Int)-1) * 146673285863190681548533 < (9714670441428125000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (9714670441428125000000 : Int) * 1099511627776 ≤ (72824393669 : Int) * 146673285863190681548533 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G038082P07AtanRatio) = N3.frac (72824393669) 1099511627776 := root129_rup_cert (72824393669 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G038082P07AtanUp = N3.frac (72824393669) (1099511627776) := by simp only [q11EdgeS005G038082P07AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (72824393669 : Int) * 1099511627776 = (72824393669 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G038082P07AtanRatio) = q11EdgeS005G038082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G038082P07AtanH0 : Rat := ((8520552010031572924352433971758144300669610925952246319397697342943718718024869077742979745792049621171784675866324133 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS005G038082P07AtanH1 : Rat := ((37545649698479063278189489808405637014092582787394095646080471706185952579137068183958971922363 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS005G038082P07AtanH2 : Rat := ((297998377945475942569886915738098287784492921556069304775613612821166053 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS005G038082P07AtanH3 : Rat := ((563268576654915403646143704034387721179100846719 : Rat) / (693 * 2 ^ 152))
def q11EdgeS005G038082P07AtanH4 : Rat := ((828153342808932148457495 : Rat) / (99 * 2 ^ 76))
def q11EdgeS005G038082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G038082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G038082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G038082P07AtanP1 : Rat := ((331462019569489905889 : Rat) / (1 * 2 ^ 76))
def q11EdgeS005G038082P07AtanP2 : Rat := ((109867070417084909336494612691462076880321 : Rat) / (1 * 2 ^ 152))
def q11EdgeS005G038082P07AtanP3 : Rat := ((36416761044630323735232275701097458479500663184485489006110369 : Rat) / (1 * 2 ^ 228))
def q11EdgeS005G038082P07AtanP4 : Rat := ((12070773162032694033992435930623435745957253054476447374813374424550949187757063041 : Rat) / (1 * 2 ^ 304))
def q11EdgeS005G038082P07AtanP5 : Rat := ((4001002850052554380569853317652072046140364741193714789013640640614150496116405781101530601214130148449 : Rat) / (1 * 2 ^ 380))
def q11EdgeS005G038082P07AtanP6 : Rat := ((1326180484981704667629027924097584596007359386514805156223162821992105422973213756422199965337165627172963825908218609316161 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS005G038082P07AtanH6_exact : hsum (-q11EdgeS005G038082P07AtanDown ^ 2) 6 0 = q11EdgeS005G038082P07AtanH6 := by
  have hBridge1 : q11EdgeS005G038082P07AtanDown = N3.frac (18206098417) (274877906944) := by simp only [q11EdgeS005G038082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18206098417 : Int) * (18206098417 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (331462019569489905889 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G038082P07AtanDown * q11EdgeS005G038082P07AtanDown) = N3.frac (331462019569489905889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P07AtanDown ^ 2) = (q11EdgeS005G038082P07AtanDown * q11EdgeS005G038082P07AtanDown) := pow_two q11EdgeS005G038082P07AtanDown
  have hBridge8 : (q11EdgeS005G038082P07AtanDown ^ 2) = N3.frac (331462019569489905889) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082P07AtanDown ^ 2)) = N3.frac (-331462019569489905889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (331462019569489905889) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082P07AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G038082P07AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G038082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G038082P07AtanH5_exact : hsum (-q11EdgeS005G038082P07AtanDown ^ 2) 5 1 = q11EdgeS005G038082P07AtanH5 := by
  have hBridge1 : q11EdgeS005G038082P07AtanDown = N3.frac (18206098417) (274877906944) := by simp only [q11EdgeS005G038082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18206098417 : Int) * (18206098417 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (331462019569489905889 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G038082P07AtanDown * q11EdgeS005G038082P07AtanDown) = N3.frac (331462019569489905889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P07AtanDown ^ 2) = (q11EdgeS005G038082P07AtanDown * q11EdgeS005G038082P07AtanDown) := pow_two q11EdgeS005G038082P07AtanDown
  have hBridge8 : (q11EdgeS005G038082P07AtanDown ^ 2) = N3.frac (331462019569489905889) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082P07AtanDown ^ 2)) = N3.frac (-331462019569489905889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (331462019569489905889) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082P07AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G038082P07AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G038082P07AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G038082P07AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-331462019569489905889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G038082P07AtanDown ^ 2)) * q11EdgeS005G038082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G038082P07AtanDown ^ 2)) * q11EdgeS005G038082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G038082P07AtanDown ^ 2)) * q11EdgeS005G038082P07AtanH6)) = q11EdgeS005G038082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G038082P07AtanDown ^ 2) 5 0 q11EdgeS005G038082P07AtanH6 q11EdgeS005G038082P07AtanH5 q11EdgeS005G038082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_29b9886c0b13809f : q11EdgeS005G038082P07AtanH4 = N3.frac (828153342808932148457495) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G038082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P07AtanH4_exact : hsum (-q11EdgeS005G038082P07AtanDown ^ 2) 4 2 = q11EdgeS005G038082P07AtanH4 := by
  have hBridge1 : q11EdgeS005G038082P07AtanDown = N3.frac (18206098417) (274877906944) := by simp only [q11EdgeS005G038082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18206098417 : Int) * (18206098417 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (331462019569489905889 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G038082P07AtanDown * q11EdgeS005G038082P07AtanDown) = N3.frac (331462019569489905889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P07AtanDown ^ 2) = (q11EdgeS005G038082P07AtanDown * q11EdgeS005G038082P07AtanDown) := pow_two q11EdgeS005G038082P07AtanDown
  have hBridge8 : (q11EdgeS005G038082P07AtanDown ^ 2) = N3.frac (331462019569489905889) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082P07AtanDown ^ 2)) = N3.frac (-331462019569489905889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (331462019569489905889) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082P07AtanH4 = N3.frac (828153342808932148457495) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_29b9886c0b13809f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G038082P07AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G038082P07AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-331462019569489905889 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-331462019569489905889 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G038082P07AtanDown ^ 2)) * q11EdgeS005G038082P07AtanH5) = N3.frac (-331462019569489905889) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-331462019569489905889 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (828153342808932148457495 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G038082P07AtanDown ^ 2)) * q11EdgeS005G038082P07AtanH5)) = N3.frac (828153342808932148457495) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (828153342808932148457495 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (828153342808932148457495 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G038082P07AtanDown ^ 2)) * q11EdgeS005G038082P07AtanH5)) = q11EdgeS005G038082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G038082P07AtanDown ^ 2) 4 1 q11EdgeS005G038082P07AtanH5 q11EdgeS005G038082P07AtanH4 q11EdgeS005G038082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b53f2716de6eb830 : q11EdgeS005G038082P07AtanH3 = N3.frac (563268576654915403646143704034387721179100846719) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G038082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P07AtanH3_exact : hsum (-q11EdgeS005G038082P07AtanDown ^ 2) 3 3 = q11EdgeS005G038082P07AtanH3 := by
  have hBridge1 : q11EdgeS005G038082P07AtanDown = N3.frac (18206098417) (274877906944) := by simp only [q11EdgeS005G038082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18206098417 : Int) * (18206098417 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (331462019569489905889 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G038082P07AtanDown * q11EdgeS005G038082P07AtanDown) = N3.frac (331462019569489905889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P07AtanDown ^ 2) = (q11EdgeS005G038082P07AtanDown * q11EdgeS005G038082P07AtanDown) := pow_two q11EdgeS005G038082P07AtanDown
  have hBridge8 : (q11EdgeS005G038082P07AtanDown ^ 2) = N3.frac (331462019569489905889) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082P07AtanDown ^ 2)) = N3.frac (-331462019569489905889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (331462019569489905889) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082P07AtanH3 = N3.frac (563268576654915403646143704034387721179100846719) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_b53f2716de6eb830
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G038082P07AtanH4 = N3.frac (828153342808932148457495) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_29b9886c0b13809f
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-331462019569489905889 : Int) * (828153342808932148457495 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-274501379520672750419648552516050404066688055 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G038082P07AtanDown ^ 2)) * q11EdgeS005G038082P07AtanH4) = N3.frac (-274501379520672750419648552516050404066688055) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-274501379520672750419648552516050404066688055 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (563268576654915403646143704034387721179100846719 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G038082P07AtanDown ^ 2)) * q11EdgeS005G038082P07AtanH4)) = N3.frac (563268576654915403646143704034387721179100846719) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (563268576654915403646143704034387721179100846719 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (563268576654915403646143704034387721179100846719 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G038082P07AtanDown ^ 2)) * q11EdgeS005G038082P07AtanH4)) = q11EdgeS005G038082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G038082P07AtanDown ^ 2) 3 2 q11EdgeS005G038082P07AtanH4 q11EdgeS005G038082P07AtanH3 q11EdgeS005G038082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d160202ea14e8752 : q11EdgeS005G038082P07AtanH2 = N3.frac (297998377945475942569886915738098287784492921556069304775613612821166053) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G038082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P07AtanH2_exact : hsum (-q11EdgeS005G038082P07AtanDown ^ 2) 2 4 = q11EdgeS005G038082P07AtanH2 := by
  have hBridge1 : q11EdgeS005G038082P07AtanDown = N3.frac (18206098417) (274877906944) := by simp only [q11EdgeS005G038082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18206098417 : Int) * (18206098417 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (331462019569489905889 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G038082P07AtanDown * q11EdgeS005G038082P07AtanDown) = N3.frac (331462019569489905889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P07AtanDown ^ 2) = (q11EdgeS005G038082P07AtanDown * q11EdgeS005G038082P07AtanDown) := pow_two q11EdgeS005G038082P07AtanDown
  have hBridge8 : (q11EdgeS005G038082P07AtanDown ^ 2) = N3.frac (331462019569489905889) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082P07AtanDown ^ 2)) = N3.frac (-331462019569489905889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (331462019569489905889) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082P07AtanH2 = N3.frac (297998377945475942569886915738098287784492921556069304775613612821166053) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_d160202ea14e8752
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G038082P07AtanH3 = N3.frac (563268576654915403646143704034387721179100846719) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_b53f2716de6eb830
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-331462019569489905889 : Int) * (563268576654915403646143704034387721179100846719 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-186702139978070294676189509355075424959147160212112578972643524428191 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G038082P07AtanDown ^ 2)) * q11EdgeS005G038082P07AtanH3) = N3.frac (-186702139978070294676189509355075424959147160212112578972643524428191) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-186702139978070294676189509355075424959147160212112578972643524428191 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (297998377945475942569886915738098287784492921556069304775613612821166053 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G038082P07AtanDown ^ 2)) * q11EdgeS005G038082P07AtanH3)) = N3.frac (297998377945475942569886915738098287784492921556069304775613612821166053) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (297998377945475942569886915738098287784492921556069304775613612821166053 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (297998377945475942569886915738098287784492921556069304775613612821166053 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G038082P07AtanDown ^ 2)) * q11EdgeS005G038082P07AtanH3)) = q11EdgeS005G038082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G038082P07AtanDown ^ 2) 2 3 q11EdgeS005G038082P07AtanH3 q11EdgeS005G038082P07AtanH2 q11EdgeS005G038082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8ed7a530701d9453 : q11EdgeS005G038082P07AtanH1 = N3.frac (37545649698479063278189489808405637014092582787394095646080471706185952579137068183958971922363) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G038082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P07AtanH1_exact : hsum (-q11EdgeS005G038082P07AtanDown ^ 2) 1 5 = q11EdgeS005G038082P07AtanH1 := by
  have hBridge1 : q11EdgeS005G038082P07AtanDown = N3.frac (18206098417) (274877906944) := by simp only [q11EdgeS005G038082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18206098417 : Int) * (18206098417 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (331462019569489905889 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G038082P07AtanDown * q11EdgeS005G038082P07AtanDown) = N3.frac (331462019569489905889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P07AtanDown ^ 2) = (q11EdgeS005G038082P07AtanDown * q11EdgeS005G038082P07AtanDown) := pow_two q11EdgeS005G038082P07AtanDown
  have hBridge8 : (q11EdgeS005G038082P07AtanDown ^ 2) = N3.frac (331462019569489905889) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082P07AtanDown ^ 2)) = N3.frac (-331462019569489905889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (331462019569489905889) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082P07AtanH1 = N3.frac (37545649698479063278189489808405637014092582787394095646080471706185952579137068183958971922363) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_8ed7a530701d9453
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G038082P07AtanH2 = N3.frac (297998377945475942569886915738098287784492921556069304775613612821166053) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_d160202ea14e8752
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-331462019569489905889 : Int) * (297998377945475942569886915738098287784492921556069304775613612821166053 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-98775144182239596051386513399671402138553127552406265675403797883013840489394146310211586117 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G038082P07AtanDown ^ 2)) * q11EdgeS005G038082P07AtanH2) = N3.frac (-98775144182239596051386513399671402138553127552406265675403797883013840489394146310211586117) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-98775144182239596051386513399671402138553127552406265675403797883013840489394146310211586117 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37545649698479063278189489808405637014092582787394095646080471706185952579137068183958971922363 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G038082P07AtanDown ^ 2)) * q11EdgeS005G038082P07AtanH2)) = N3.frac (37545649698479063278189489808405637014092582787394095646080471706185952579137068183958971922363) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37545649698479063278189489808405637014092582787394095646080471706185952579137068183958971922363 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37545649698479063278189489808405637014092582787394095646080471706185952579137068183958971922363 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G038082P07AtanDown ^ 2)) * q11EdgeS005G038082P07AtanH2)) = q11EdgeS005G038082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G038082P07AtanDown ^ 2) 1 4 q11EdgeS005G038082P07AtanH2 q11EdgeS005G038082P07AtanH1 q11EdgeS005G038082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6fa699f0dc25b20f : q11EdgeS005G038082P07AtanH0 = N3.frac (8520552010031572924352433971758144300669610925952246319397697342943718718024869077742979745792049621171784675866324133) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G038082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P07AtanH0_exact : hsum (-q11EdgeS005G038082P07AtanDown ^ 2) 0 6 = q11EdgeS005G038082P07AtanH0 := by
  have hBridge1 : q11EdgeS005G038082P07AtanDown = N3.frac (18206098417) (274877906944) := by simp only [q11EdgeS005G038082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18206098417 : Int) * (18206098417 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (331462019569489905889 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G038082P07AtanDown * q11EdgeS005G038082P07AtanDown) = N3.frac (331462019569489905889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P07AtanDown ^ 2) = (q11EdgeS005G038082P07AtanDown * q11EdgeS005G038082P07AtanDown) := pow_two q11EdgeS005G038082P07AtanDown
  have hBridge8 : (q11EdgeS005G038082P07AtanDown ^ 2) = N3.frac (331462019569489905889) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082P07AtanDown ^ 2)) = N3.frac (-331462019569489905889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (331462019569489905889) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082P07AtanH0 = N3.frac (8520552010031572924352433971758144300669610925952246319397697342943718718024869077742979745792049621171784675866324133) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_6fa699f0dc25b20f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G038082P07AtanH1 = N3.frac (37545649698479063278189489808405637014092582787394095646080471706185952579137068183958971922363) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_8ed7a530701d9453
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-331462019569489905889 : Int) * (37545649698479063278189489808405637014092582787394095646080471706185952579137068183958971922363 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-12444956875106480056745649929207063992970109807926974629854947413245403114995595291422290031464922290400698284495707 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G038082P07AtanDown ^ 2)) * q11EdgeS005G038082P07AtanH1) = N3.frac (-12444956875106480056745649929207063992970109807926974629854947413245403114995595291422290031464922290400698284495707) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-12444956875106480056745649929207063992970109807926974629854947413245403114995595291422290031464922290400698284495707 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8520552010031572924352433971758144300669610925952246319397697342943718718024869077742979745792049621171784675866324133 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G038082P07AtanDown ^ 2)) * q11EdgeS005G038082P07AtanH1)) = N3.frac (8520552010031572924352433971758144300669610925952246319397697342943718718024869077742979745792049621171784675866324133) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8520552010031572924352433971758144300669610925952246319397697342943718718024869077742979745792049621171784675866324133 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8520552010031572924352433971758144300669610925952246319397697342943718718024869077742979745792049621171784675866324133 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G038082P07AtanDown ^ 2)) * q11EdgeS005G038082P07AtanH1)) = q11EdgeS005G038082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G038082P07AtanDown ^ 2) 0 5 q11EdgeS005G038082P07AtanH1 q11EdgeS005G038082P07AtanH0 q11EdgeS005G038082P07AtanH1_exact hBridge33
theorem q11EdgeS005G038082P07AtanP0_exact : (q11EdgeS005G038082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G038082P07AtanP0 := by
  have hBridge1 : q11EdgeS005G038082P07AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G038082P07AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G038082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6d706e83cb74a740 : q11EdgeS005G038082P07AtanP1 = N3.frac (331462019569489905889) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G038082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P07AtanP1_exact : (q11EdgeS005G038082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G038082P07AtanP1 := by
  have hBridge1 : q11EdgeS005G038082P07AtanP1 = N3.frac (331462019569489905889) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_6d706e83cb74a740
  have hBridge2 : q11EdgeS005G038082P07AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G038082P07AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082P07AtanDown = N3.frac (18206098417) (274877906944) := by simp only [q11EdgeS005G038082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18206098417 : Int) * (18206098417 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (331462019569489905889 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G038082P07AtanDown * q11EdgeS005G038082P07AtanDown) = N3.frac (331462019569489905889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P07AtanDown ^ 2) = (q11EdgeS005G038082P07AtanDown * q11EdgeS005G038082P07AtanDown) := pow_two q11EdgeS005G038082P07AtanDown
  have hBridge10 : (q11EdgeS005G038082P07AtanDown ^ 2) = N3.frac (331462019569489905889) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (331462019569489905889 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (331462019569489905889 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G038082P07AtanP0 * (q11EdgeS005G038082P07AtanDown ^ 2)) = N3.frac (331462019569489905889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (331462019569489905889 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (331462019569489905889 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G038082P07AtanP0 * (q11EdgeS005G038082P07AtanDown ^ 2)) = q11EdgeS005G038082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P07AtanDown ^ 2) 0 q11EdgeS005G038082P07AtanP0 q11EdgeS005G038082P07AtanP1 q11EdgeS005G038082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5a626f51dc975615 : q11EdgeS005G038082P07AtanP2 = N3.frac (109867070417084909336494612691462076880321) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G038082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P07AtanP2_exact : (q11EdgeS005G038082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G038082P07AtanP2 := by
  have hBridge1 : q11EdgeS005G038082P07AtanP2 = N3.frac (109867070417084909336494612691462076880321) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_5a626f51dc975615
  have hBridge2 : q11EdgeS005G038082P07AtanP1 = N3.frac (331462019569489905889) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_6d706e83cb74a740
  have hBridge3 : q11EdgeS005G038082P07AtanDown = N3.frac (18206098417) (274877906944) := by simp only [q11EdgeS005G038082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18206098417 : Int) * (18206098417 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (331462019569489905889 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G038082P07AtanDown * q11EdgeS005G038082P07AtanDown) = N3.frac (331462019569489905889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P07AtanDown ^ 2) = (q11EdgeS005G038082P07AtanDown * q11EdgeS005G038082P07AtanDown) := pow_two q11EdgeS005G038082P07AtanDown
  have hBridge10 : (q11EdgeS005G038082P07AtanDown ^ 2) = N3.frac (331462019569489905889) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (331462019569489905889 : Int) * (331462019569489905889 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (109867070417084909336494612691462076880321 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G038082P07AtanP1 * (q11EdgeS005G038082P07AtanDown ^ 2)) = N3.frac (109867070417084909336494612691462076880321) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (109867070417084909336494612691462076880321 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (109867070417084909336494612691462076880321 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G038082P07AtanP1 * (q11EdgeS005G038082P07AtanDown ^ 2)) = q11EdgeS005G038082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P07AtanDown ^ 2) 1 q11EdgeS005G038082P07AtanP1 q11EdgeS005G038082P07AtanP2 q11EdgeS005G038082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4db278607ce2f033 : q11EdgeS005G038082P07AtanP3 = N3.frac (36416761044630323735232275701097458479500663184485489006110369) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G038082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P07AtanP3_exact : (q11EdgeS005G038082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G038082P07AtanP3 := by
  have hBridge1 : q11EdgeS005G038082P07AtanP3 = N3.frac (36416761044630323735232275701097458479500663184485489006110369) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_4db278607ce2f033
  have hBridge2 : q11EdgeS005G038082P07AtanP2 = N3.frac (109867070417084909336494612691462076880321) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_5a626f51dc975615
  have hBridge3 : q11EdgeS005G038082P07AtanDown = N3.frac (18206098417) (274877906944) := by simp only [q11EdgeS005G038082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18206098417 : Int) * (18206098417 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (331462019569489905889 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G038082P07AtanDown * q11EdgeS005G038082P07AtanDown) = N3.frac (331462019569489905889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P07AtanDown ^ 2) = (q11EdgeS005G038082P07AtanDown * q11EdgeS005G038082P07AtanDown) := pow_two q11EdgeS005G038082P07AtanDown
  have hBridge10 : (q11EdgeS005G038082P07AtanDown ^ 2) = N3.frac (331462019569489905889) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (109867070417084909336494612691462076880321 : Int) * (331462019569489905889 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (36416761044630323735232275701097458479500663184485489006110369 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G038082P07AtanP2 * (q11EdgeS005G038082P07AtanDown ^ 2)) = N3.frac (36416761044630323735232275701097458479500663184485489006110369) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (36416761044630323735232275701097458479500663184485489006110369 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (36416761044630323735232275701097458479500663184485489006110369 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G038082P07AtanP2 * (q11EdgeS005G038082P07AtanDown ^ 2)) = q11EdgeS005G038082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P07AtanDown ^ 2) 2 q11EdgeS005G038082P07AtanP2 q11EdgeS005G038082P07AtanP3 q11EdgeS005G038082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b11f9edf7f7f4689 : q11EdgeS005G038082P07AtanP4 = N3.frac (12070773162032694033992435930623435745957253054476447374813374424550949187757063041) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G038082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P07AtanP4_exact : (q11EdgeS005G038082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G038082P07AtanP4 := by
  have hBridge1 : q11EdgeS005G038082P07AtanP4 = N3.frac (12070773162032694033992435930623435745957253054476447374813374424550949187757063041) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_b11f9edf7f7f4689
  have hBridge2 : q11EdgeS005G038082P07AtanP3 = N3.frac (36416761044630323735232275701097458479500663184485489006110369) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_4db278607ce2f033
  have hBridge3 : q11EdgeS005G038082P07AtanDown = N3.frac (18206098417) (274877906944) := by simp only [q11EdgeS005G038082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18206098417 : Int) * (18206098417 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (331462019569489905889 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G038082P07AtanDown * q11EdgeS005G038082P07AtanDown) = N3.frac (331462019569489905889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P07AtanDown ^ 2) = (q11EdgeS005G038082P07AtanDown * q11EdgeS005G038082P07AtanDown) := pow_two q11EdgeS005G038082P07AtanDown
  have hBridge10 : (q11EdgeS005G038082P07AtanDown ^ 2) = N3.frac (331462019569489905889) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (36416761044630323735232275701097458479500663184485489006110369 : Int) * (331462019569489905889 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (12070773162032694033992435930623435745957253054476447374813374424550949187757063041 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G038082P07AtanP3 * (q11EdgeS005G038082P07AtanDown ^ 2)) = N3.frac (12070773162032694033992435930623435745957253054476447374813374424550949187757063041) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12070773162032694033992435930623435745957253054476447374813374424550949187757063041 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (12070773162032694033992435930623435745957253054476447374813374424550949187757063041 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G038082P07AtanP3 * (q11EdgeS005G038082P07AtanDown ^ 2)) = q11EdgeS005G038082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P07AtanDown ^ 2) 3 q11EdgeS005G038082P07AtanP3 q11EdgeS005G038082P07AtanP4 q11EdgeS005G038082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_49d0330753ecab66 : q11EdgeS005G038082P07AtanP5 = N3.frac (4001002850052554380569853317652072046140364741193714789013640640614150496116405781101530601214130148449) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G038082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P07AtanP5_exact : (q11EdgeS005G038082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G038082P07AtanP5 := by
  have hBridge1 : q11EdgeS005G038082P07AtanP5 = N3.frac (4001002850052554380569853317652072046140364741193714789013640640614150496116405781101530601214130148449) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_49d0330753ecab66
  have hBridge2 : q11EdgeS005G038082P07AtanP4 = N3.frac (12070773162032694033992435930623435745957253054476447374813374424550949187757063041) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_b11f9edf7f7f4689
  have hBridge3 : q11EdgeS005G038082P07AtanDown = N3.frac (18206098417) (274877906944) := by simp only [q11EdgeS005G038082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18206098417 : Int) * (18206098417 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (331462019569489905889 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G038082P07AtanDown * q11EdgeS005G038082P07AtanDown) = N3.frac (331462019569489905889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P07AtanDown ^ 2) = (q11EdgeS005G038082P07AtanDown * q11EdgeS005G038082P07AtanDown) := pow_two q11EdgeS005G038082P07AtanDown
  have hBridge10 : (q11EdgeS005G038082P07AtanDown ^ 2) = N3.frac (331462019569489905889) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12070773162032694033992435930623435745957253054476447374813374424550949187757063041 : Int) * (331462019569489905889 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (4001002850052554380569853317652072046140364741193714789013640640614150496116405781101530601214130148449 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G038082P07AtanP4 * (q11EdgeS005G038082P07AtanDown ^ 2)) = N3.frac (4001002850052554380569853317652072046140364741193714789013640640614150496116405781101530601214130148449) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4001002850052554380569853317652072046140364741193714789013640640614150496116405781101530601214130148449 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (4001002850052554380569853317652072046140364741193714789013640640614150496116405781101530601214130148449 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G038082P07AtanP4 * (q11EdgeS005G038082P07AtanDown ^ 2)) = q11EdgeS005G038082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P07AtanDown ^ 2) 4 q11EdgeS005G038082P07AtanP4 q11EdgeS005G038082P07AtanP5 q11EdgeS005G038082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8dd4681f9b96cc8b : q11EdgeS005G038082P07AtanP6 = N3.frac (1326180484981704667629027924097584596007359386514805156223162821992105422973213756422199965337165627172963825908218609316161) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS005G038082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P07AtanP6_exact : (q11EdgeS005G038082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G038082P07AtanP6 := by
  have hBridge1 : q11EdgeS005G038082P07AtanP6 = N3.frac (1326180484981704667629027924097584596007359386514805156223162821992105422973213756422199965337165627172963825908218609316161) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_8dd4681f9b96cc8b
  have hBridge2 : q11EdgeS005G038082P07AtanP5 = N3.frac (4001002850052554380569853317652072046140364741193714789013640640614150496116405781101530601214130148449) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_49d0330753ecab66
  have hBridge3 : q11EdgeS005G038082P07AtanDown = N3.frac (18206098417) (274877906944) := by simp only [q11EdgeS005G038082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18206098417 : Int) * (18206098417 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (331462019569489905889 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G038082P07AtanDown * q11EdgeS005G038082P07AtanDown) = N3.frac (331462019569489905889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P07AtanDown ^ 2) = (q11EdgeS005G038082P07AtanDown * q11EdgeS005G038082P07AtanDown) := pow_two q11EdgeS005G038082P07AtanDown
  have hBridge10 : (q11EdgeS005G038082P07AtanDown ^ 2) = N3.frac (331462019569489905889) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4001002850052554380569853317652072046140364741193714789013640640614150496116405781101530601214130148449 : Int) * (331462019569489905889 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (1326180484981704667629027924097584596007359386514805156223162821992105422973213756422199965337165627172963825908218609316161 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G038082P07AtanP5 * (q11EdgeS005G038082P07AtanDown ^ 2)) = N3.frac (1326180484981704667629027924097584596007359386514805156223162821992105422973213756422199965337165627172963825908218609316161) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1326180484981704667629027924097584596007359386514805156223162821992105422973213756422199965337165627172963825908218609316161 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (1326180484981704667629027924097584596007359386514805156223162821992105422973213756422199965337165627172963825908218609316161 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G038082P07AtanP5 * (q11EdgeS005G038082P07AtanDown ^ 2)) = q11EdgeS005G038082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P07AtanDown ^ 2) 5 q11EdgeS005G038082P07AtanP5 q11EdgeS005G038082P07AtanP6 q11EdgeS005G038082P07AtanP5_exact hBridge19
def q11EdgeS005G038082P07AtanSeries : QI := ⟨((11720989807701860379555531912021493308254816329014616190343786857745024683631055576791909579981601137626164101262712932458067158179318946058765713061411 : Rat) / (3465 * 2 ^ 494)), ((11720989807863057005969704772394324382563604436205902280772099813761289590299746512385679848836483504402442309270094802613061187072098333241975445080541 : Rat) / (3465 * 2 ^ 494))⟩
def q11EdgeS005G038082P07AtanShifted : QI := ⟨((11720989807701860379555531912021493308254816329014616190343786857745024683631055576791909579981601137626164101262712932458067158179318946058765713061411 : Rat) / (3465 * 2 ^ 494)), ((11720989807863057005969704772394324382563604436205902280772099813761289590299746512385679848836483504402442309270094802613061187072098333241975445080541 : Rat) / (3465 * 2 ^ 494))⟩
def q11EdgeS005G038082P07AtanPositive : QI := ⟨((5086152972268666346961784635782744029003872533220418482589617055692965677213614432348223233286392671310074885502820108219482010303858040406468147256721426189744683351 : Rat) / (66089630126953125 * 2 ^ 494)), ((5086152972271740928628736576839490823780115787869396139281753984916722780747536342523983864618022262935119964394937468219066783382909969823708800240768894027867801257 : Rat) / (66089630126953125 * 2 ^ 494))⟩
def q11EdgeS005G038082P07AtanValue : QI := ⟨((-103399415207 : Rat) / 68719476736), ((-827195321655 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_8d052f04a7749413 : q11EdgeS005G038082P07AtanSeries.lo = N3.frac (11720989807701860379555531912021493308254816329014616190343786857745024683631055576791909579981601137626164101262712932458067158179318946058765713061411) (((3465 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G038082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_57d65dadb79079d2 : q11EdgeS005G038082P07AtanSeries.hi = N3.frac (11720989807863057005969704772394324382563604436205902280772099813761289590299746512385679848836483504402442309270094802613061187072098333241975445080541) (((3465 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G038082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P07AtanSeries_exact : atser q11EdgeS005G038082P07AtanRatio = q11EdgeS005G038082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G038082P07AtanRatio q11EdgeS005G038082P07AtanDown q11EdgeS005G038082P07AtanUp q11EdgeS005G038082P07AtanH0 q11EdgeS005G038082P07AtanP6 q11EdgeS005G038082P07AtanSeries
    q11EdgeS005G038082P07AtanDown_exact q11EdgeS005G038082P07AtanUp_exact q11EdgeS005G038082P07AtanH0_exact q11EdgeS005G038082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082P07AtanDown = N3.frac (18206098417) (274877906944) := by simp only [q11EdgeS005G038082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G038082P07AtanUp = N3.frac (72824393669) (1099511627776) := by simp only [q11EdgeS005G038082P07AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G038082P07AtanH0 = N3.frac (8520552010031572924352433971758144300669610925952246319397697342943718718024869077742979745792049621171784675866324133) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_6fa699f0dc25b20f
  have hBridge7 : q11EdgeS005G038082P07AtanP6 = N3.frac (1326180484981704667629027924097584596007359386514805156223162821992105422973213756422199965337165627172963825908218609316161) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_8dd4681f9b96cc8b
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 274877906944 ≤ (18206098417 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G038082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (18206098417 : Int) * (8520552010031572924352433971758144300669610925952246319397697342943718718024869077742979745792049621171784675866324133 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (155126008461801987938072908883322973659278575518985095933180493988812743472325838282928713482727697019201078672354741901420197461 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G038082P07AtanDown * q11EdgeS005G038082P07AtanH0) = N3.frac (155126008461801987938072908883322973659278575518985095933180493988812743472325838282928713482727697019201078672354741901420197461) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (18206098417 : Int) * (1326180484981704667629027924097584596007359386514805156223162821992105422973213756422199965337165627172963825908218609316161 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (24144572428281705623282356432161831066893170247177285301777962352203723327689742404200838372582425996140508896065882410360900234617137 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G038082P07AtanDown * q11EdgeS005G038082P07AtanP6) = N3.frac (24144572428281705623282356432161831066893170247177285301777962352203723327689742404200838372582425996140508896065882410360900234617137) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (24144572428281705623282356432161831066893170247177285301777962352203723327689742404200838372582425996140508896065882410360900234617137 : Int) * 1 * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (1857274802175515817175565879397063928222551557475175792444458642477209486745364800323141413275571230472346838158914031566223094970549 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G038082P07AtanDown * q11EdgeS005G038082P07AtanP6) / (13 : Rat)) = N3.frac (1857274802175515817175565879397063928222551557475175792444458642477209486745364800323141413275571230472346838158914031566223094970549) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : ((155126008461801987938072908883322973659278575518985095933180493988812743472325838282928713482727697019201078672354741901420197461 : Int) * ((1 * 2 ^ 494 : Nat) : Int) - (1857274802175515817175565879397063928222551557475175792444458642477209486745364800323141413275571230472346838158914031566223094970549 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((3465 * 2 ^ 494 : Nat) : Int) : Int) = (11720989807701860379555531912021493308254816329014616190343786857745024683631055576791909579981601137626164101262712932458067158179318946058765713061411 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((1 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G038082P07AtanDown * q11EdgeS005G038082P07AtanH0) - ((q11EdgeS005G038082P07AtanDown * q11EdgeS005G038082P07AtanP6) / (13 : Rat))) = N3.frac (11720989807701860379555531912021493308254816329014616190343786857745024683631055576791909579981601137626164101262712932458067158179318946058765713061411) (((3465 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt37 : ((155126008461801987938072908883322973659278575518985095933180493988812743472325838282928713482727697019201078672354741901420197461 : Int) * ((1 * 2 ^ 494 : Nat) : Int) + (1857274802175515817175565879397063928222551557475175792444458642477209486745364800323141413275571230472346838158914031566223094970549 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((3465 * 2 ^ 494 : Nat) : Int) : Int) = (11720989807701873250469910988346106334926360550667638772626080160713266323729447943853652725359667376996158100971340105821655599453557699984813858965981 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((1 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G038082P07AtanDown * q11EdgeS005G038082P07AtanH0) + ((q11EdgeS005G038082P07AtanDown * q11EdgeS005G038082P07AtanP6) / (13 : Rat))) = N3.frac (11720989807701873250469910988346106334926360550667638772626080160713266323729447943853652725359667376996158100971340105821655599453557699984813858965981) (((3465 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((72824393669 : Int) * 274877906944 - (18206098417 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge43 : (q11EdgeS005G038082P07AtanUp - q11EdgeS005G038082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt47 : ((11720989807701873250469910988346106334926360550667638772626080160713266323729447943853652725359667376996158100971340105821655599453557699984813858965981 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 494 : Nat) : Int)) * (((3465 * 2 ^ 494 : Nat) : Int) : Int) = (11720989807863057005969704772394324382563604436205902280772099813761289590299746512385679848836483504402442309270094802613061187072098333241975445080541 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G038082P07AtanDown * q11EdgeS005G038082P07AtanH0) + ((q11EdgeS005G038082P07AtanDown * q11EdgeS005G038082P07AtanP6) / (13 : Rat))) + (q11EdgeS005G038082P07AtanUp - q11EdgeS005G038082P07AtanDown)) = N3.frac (11720989807863057005969704772394324382563604436205902280772099813761289590299746512385679848836483504402442309270094802613061187072098333241975445080541) (((3465 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G038082P07AtanSeries.lo = N3.frac (11720989807701860379555531912021493308254816329014616190343786857745024683631055576791909579981601137626164101262712932458067158179318946058765713061411) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8d052f04a7749413
  have hBridge52 : q11EdgeS005G038082P07AtanSeries.hi = N3.frac (11720989807863057005969704772394324382563604436205902280772099813761289590299746512385679848836483504402442309270094802613061187072098333241975445080541) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_57d65dadb79079d2
  have hInt53 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt54 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (11720989807701860379555531912021493308254816329014616190343786857745024683631055576791909579981601137626164101262712932458067158179318946058765713061411 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) = (11720989807701860379555531912021493308254816329014616190343786857745024683631055576791909579981601137626164101262712932458067158179318946058765713061411 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G038082P07AtanDown * q11EdgeS005G038082P07AtanH0) - ((q11EdgeS005G038082P07AtanDown * q11EdgeS005G038082P07AtanP6) / (13 : Rat))) = q11EdgeS005G038082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt58 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (11720989807863057005969704772394324382563604436205902280772099813761289590299746512385679848836483504402442309270094802613061187072098333241975445080541 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) = (11720989807863057005969704772394324382563604436205902280772099813761289590299746512385679848836483504402442309270094802613061187072098333241975445080541 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G038082P07AtanDown * q11EdgeS005G038082P07AtanH0) + ((q11EdgeS005G038082P07AtanDown * q11EdgeS005G038082P07AtanP6) / (13 : Rat))) + (q11EdgeS005G038082P07AtanUp - q11EdgeS005G038082P07AtanDown)) = q11EdgeS005G038082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_6e9a319e82181f0f : q11EdgeS005G038082P07AtanShifted.lo = N3.frac (11720989807701860379555531912021493308254816329014616190343786857745024683631055576791909579981601137626164101262712932458067158179318946058765713061411) (((3465 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G038082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7a82da8673a8173c : q11EdgeS005G038082P07AtanShifted.hi = N3.frac (11720989807863057005969704772394324382563604436205902280772099813761289590299746512385679848836483504402442309270094802613061187072098333241975445080541) (((3465 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G038082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P07AtanShifted_exact : atanS q11EdgeS005G038082P07AtanReduced = q11EdgeS005G038082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G038082P07AtanReduced q11EdgeS005G038082P07AtanRatio q11EdgeS005G038082P07AtanIndex q11EdgeS005G038082P07AtanSeries q11EdgeS005G038082P07AtanShifted
    q11EdgeS005G038082P07AtanIndex_exact q11EdgeS005G038082P07AtanRatio_exact q11EdgeS005G038082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082P07AtanSeries.lo = N3.frac (11720989807701860379555531912021493308254816329014616190343786857745024683631055576791909579981601137626164101262712932458067158179318946058765713061411) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8d052f04a7749413
  have hBridge5 : q11EdgeS005G038082P07AtanSeries.hi = N3.frac (11720989807863057005969704772394324382563604436205902280772099813761289590299746512385679848836483504402442309270094802613061187072098333241975445080541) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_57d65dadb79079d2
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt8 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt9 : ((0 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) + (11720989807701860379555531912021493308254816329014616190343786857745024683631055576791909579981601137626164101262712932458067158179318946058765713061411 : Int) * 1) * (((3465 * 2 ^ 494 : Nat) : Int) : Int) = (11720989807701860379555531912021493308254816329014616190343786857745024683631055576791909579981601137626164101262712932458067158179318946058765713061411 : Int) * 1 * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS005G038082P07AtanSeries.lo) = N3.frac (11720989807701860379555531912021493308254816329014616190343786857745024683631055576791909579981601137626164101262712932458067158179318946058765713061411) (((3465 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt13 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : ((0 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) + (11720989807863057005969704772394324382563604436205902280772099813761289590299746512385679848836483504402442309270094802613061187072098333241975445080541 : Int) * 1) * (((3465 * 2 ^ 494 : Nat) : Int) : Int) = (11720989807863057005969704772394324382563604436205902280772099813761289590299746512385679848836483504402442309270094802613061187072098333241975445080541 : Int) * 1 * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS005G038082P07AtanSeries.hi) = N3.frac (11720989807863057005969704772394324382563604436205902280772099813761289590299746512385679848836483504402442309270094802613061187072098333241975445080541) (((3465 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS005G038082P07AtanShifted.lo = N3.frac (11720989807701860379555531912021493308254816329014616190343786857745024683631055576791909579981601137626164101262712932458067158179318946058765713061411) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6e9a319e82181f0f
  have hBridge17 : q11EdgeS005G038082P07AtanShifted.hi = N3.frac (11720989807863057005969704772394324382563604436205902280772099813761289590299746512385679848836483504402442309270094802613061187072098333241975445080541) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7a82da8673a8173c
  have hInt18 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt19 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : (11720989807701860379555531912021493308254816329014616190343786857745024683631055576791909579981601137626164101262712932458067158179318946058765713061411 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) = (11720989807701860379555531912021493308254816329014616190343786857745024683631055576791909579981601137626164101262712932458067158179318946058765713061411 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS005G038082P07AtanSeries.lo) = q11EdgeS005G038082P07AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (11720989807863057005969704772394324382563604436205902280772099813761289590299746512385679848836483504402442309270094802613061187072098333241975445080541 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) = (11720989807863057005969704772394324382563604436205902280772099813761289590299746512385679848836483504402442309270094802613061187072098333241975445080541 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS005G038082P07AtanSeries.hi) = q11EdgeS005G038082P07AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS005G038082P07AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_e92b235bb07ca7dd : q11EdgeS005G038082P07AtanPositive.lo = N3.frac (5086152972268666346961784635782744029003872533220418482589617055692965677213614432348223233286392671310074885502820108219482010303858040406468147256721426189744683351) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G038082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f92b1a98f988eef6 : q11EdgeS005G038082P07AtanPositive.hi = N3.frac (5086152972271740928628736576839490823780115787869396139281753984916722780747536342523983864618022262935119964394937468219066783382909969823708800240768894027867801257) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G038082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P07AtanPositive_exact : atanP q11EdgeS005G038082P07AtanMagnitude = q11EdgeS005G038082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G038082P07AtanMagnitude q11EdgeS005G038082P07AtanReduced q11EdgeS005G038082P07AtanShifted q11EdgeS005G038082P07AtanPositive
    q11EdgeS005G038082P07AtanReduced_exact q11EdgeS005G038082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082P07AtanMagnitude = N3.frac (146673285863190681548533) (9714670441428125000000) := by simp only [q11EdgeS005G038082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (9714670441428125000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 9714670441428125000000 < (146673285863190681548533 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G038082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G038082P07AtanShifted.lo = N3.frac (11720989807701860379555531912021493308254816329014616190343786857745024683631055576791909579981601137626164101262712932458067158179318946058765713061411) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6e9a319e82181f0f
  have hBridge24 : q11EdgeS005G038082P07AtanShifted.hi = N3.frac (11720989807863057005969704772394324382563604436205902280772099813761289590299746512385679848836483504402442309270094802613061187072098333241975445080541) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7a82da8673a8173c
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt33 : ((157079632679489661923 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) - (11720989807863057005969704772394324382563604436205902280772099813761289590299746512385679848836483504402442309270094802613061187072098333241975445080541 : Int) * 100000000000000000000) * (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) = (5086152972268666346961784635782744029003872533220418482589617055692965677213614432348223233286392671310074885502820108219482010303858040406468147256721426189744683351 : Int) * 100000000000000000000 * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G038082P07AtanShifted.hi) = N3.frac (5086152972268666346961784635782744029003872533220418482589617055692965677213614432348223233286392671310074885502820108219482010303858040406468147256721426189744683351) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt42 : (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt43 : ((314159265358979323847 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) - (11720989807701860379555531912021493308254816329014616190343786857745024683631055576791909579981601137626164101262712932458067158179318946058765713061411 : Int) * 200000000000000000000) * (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) = (5086152972271740928628736576839490823780115787869396139281753984916722780747536342523983864618022262935119964394937468219066783382909969823708800240768894027867801257 : Int) * 200000000000000000000 * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G038082P07AtanShifted.lo) = N3.frac (5086152972271740928628736576839490823780115787869396139281753984916722780747536342523983864618022262935119964394937468219066783382909969823708800240768894027867801257) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G038082P07AtanPositive.lo = N3.frac (5086152972268666346961784635782744029003872533220418482589617055692965677213614432348223233286392671310074885502820108219482010303858040406468147256721426189744683351) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e92b235bb07ca7dd
  have hBridge46 : q11EdgeS005G038082P07AtanPositive.hi = N3.frac (5086152972271740928628736576839490823780115787869396139281753984916722780747536342523983864618022262935119964394937468219066783382909969823708800240768894027867801257) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f92b1a98f988eef6
  have hInt47 : (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt48 : (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt49 : (5086152972268666346961784635782744029003872533220418482589617055692965677213614432348223233286392671310074885502820108219482010303858040406468147256721426189744683351 : Int) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) = (5086152972268666346961784635782744029003872533220418482589617055692965677213614432348223233286392671310074885502820108219482010303858040406468147256721426189744683351 : Int) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G038082P07AtanShifted.hi) = q11EdgeS005G038082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt52 : (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt53 : (5086152972271740928628736576839490823780115787869396139281753984916722780747536342523983864618022262935119964394937468219066783382909969823708800240768894027867801257 : Int) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) = (5086152972271740928628736576839490823780115787869396139281753984916722780747536342523983864618022262935119964394937468219066783382909969823708800240768894027867801257 : Int) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G038082P07AtanShifted.lo) = q11EdgeS005G038082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G038082P07AtanValue_exact : atanI q11EdgeS005G038082P07AtanArgument = q11EdgeS005G038082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G038082P07AtanArgument q11EdgeS005G038082P07AtanMagnitude q11EdgeS005G038082P07AtanPositive q11EdgeS005G038082P07AtanValue
    q11EdgeS005G038082P07AtanMagnitude_exact q11EdgeS005G038082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082P07AtanArgument = N3.frac (-146673285863190681548533) (9714670441428125000000) := by simp only [q11EdgeS005G038082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (9714670441428125000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-146673285863190681548533 : Int) * 1 < (0 : Int) * 9714670441428125000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G038082P07AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G038082P07AtanPositive.lo = N3.frac (5086152972268666346961784635782744029003872533220418482589617055692965677213614432348223233286392671310074885502820108219482010303858040406468147256721426189744683351) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e92b235bb07ca7dd
  have hBridge10 : q11EdgeS005G038082P07AtanPositive.hi = N3.frac (5086152972271740928628736576839490823780115787869396139281753984916722780747536342523983864618022262935119964394937468219066783382909969823708800240768894027867801257) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f92b1a98f988eef6
  have hBridge11 : (-q11EdgeS005G038082P07AtanPositive.hi) = N3.frac (-5086152972271740928628736576839490823780115787869396139281753984916722780747536342523983864618022262935119964394937468219066783382909969823708800240768894027867801257) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (5086152972271740928628736576839490823780115787869396139281753984916722780747536342523983864618022262935119964394937468219066783382909969823708800240768894027867801257) (((66089630126953125 * 2 ^ 494 : Nat) : Int)))
  have hInt12 : 0 < ((66089630126953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt13 : (-1654390643312 : Int) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) ≤ (-5086152972271740928628736576839490823780115787869396139281753984916722780747536342523983864618022262935119964394937468219066783382909969823708800240768894027867801257 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2250363129927150453942426627910119226509307279080796439771345602093019600178294731491922199929407646113618233865257411967884351146630499731941543991828733377871085568 rfl
  have hInt14 : (-5086152972271740928628736576839490823780115787869396139281753984916722780747536342523983864618022262935119964394937468219066783382909969823708800240768894027867801257 : Int) * 1099511627776 < ((-1654390643312 : Int)+1) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1129905222211884884100459122475293663934096647273617634518335293251328235762482729044596752294029753907881864989640696886092910018598846701275787208171266622128914431 rfl
  have hBridge15 : (rdn (-q11EdgeS005G038082P07AtanPositive.hi)) = N3.frac (-1654390643312) 1099511627776 := root129_rdn_cert (-1654390643312 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G038082P07AtanPositive.lo) = N3.frac (-5086152972268666346961784635782744029003872533220418482589617055692965677213614432348223233286392671310074885502820108219482010303858040406468147256721426189744683351) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (5086152972268666346961784635782744029003872533220418482589617055692965677213614432348223233286392671310074885502820108219482010303858040406468147256721426189744683351) (((66089630126953125 * 2 ^ 494 : Nat) : Int)))
  have hInt17 : 0 < ((66089630126953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt18 : ((-1654390643310 : Int)-1) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) < (-5086152972268666346961784635782744029003872533220418482589617055692965677213614432348223233286392671310074885502820108219482010303858040406468147256721426189744683351 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2250633071148691331566014789022540949303406156551957116176941743774113254859347285332882010049421988142415323381603835365877530365130594109907336337585770900303642623 rfl
  have hInt19 : (-5086152972268666346961784635782744029003872533220418482589617055692965677213614432348223233286392671310074885502820108219482010303858040406468147256721426189744683351 : Int) * 1099511627776 ≤ (-1654390643310 : Int) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1129635280990344006476870961362871941139997769802456958112739151570234581081430175203636942174015411879084775473294273488099730800098752323309994862414229099696357376 rfl
  have hBridge20 : (rup (-q11EdgeS005G038082P07AtanPositive.lo)) = N3.frac (-1654390643310) 1099511627776 := root129_rup_cert (-1654390643310 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G038082P07AtanValue.lo = N3.frac (-103399415207) (68719476736) := by simp only [q11EdgeS005G038082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G038082P07AtanValue.hi = N3.frac (-827195321655) (549755813888) := by simp only [q11EdgeS005G038082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1654390643312 : Int) * 68719476736 = (-103399415207 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G038082P07AtanPositive.hi)) = q11EdgeS005G038082P07AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1654390643310 : Int) * 549755813888 = (-827195321655 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G038082P07AtanPositive.lo)) = q11EdgeS005G038082P07AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G038082P07 : EV := ⟨⟨((229937936683 : Rat) / 274877906944), ((919751746735 : Rat) / 1099511627776)⟩, ⟨((533421112935 : Rat) / 2199023255552), ((266710556469 : Rat) / 1099511627776)⟩, ⟨((-103399415207 : Rat) / 68719476736), ((-827195321655 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G038082P07AtU_exact : edge q11EdgeS005G038082P07U q11EdgeS005G038082Y = q11EdgeS005G038082P07 := by
  refine q11Edge082_exact q11EdgeS005G038082P07U q11EdgeS005G038082Y q11EdgeS005G038082P07LogArgument q11EdgeS005G038082P07AtanArgument q11EdgeS005G038082P07LogValue q11EdgeS005G038082P07AtanValue q11EdgeS005G038082P07
    q11EdgeS005G038082P07LogArgument_exact q11EdgeS005G038082P07AtanArgument_exact q11EdgeS005G038082P07LogValue_exact q11EdgeS005G038082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082P07U = N3.frac (-146673285863190681548533) (115333088623894825555625) := by simp only [q11EdgeS005G038082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (115333088623894825555625 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-146673285863190681548533 : Int) * 1 < (0 : Int) * 115333088623894825555625 := by decide +kernel
  have hBridge19 : q11EdgeS005G038082P07U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (184532941798231720889 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 184532941798231720889 ≤ (15543472706285000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G038082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G038082P07LogValue.lo = N3.frac (533421112935) (1099511627776) := by simp only [q11EdgeS005G038082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G038082P07LogValue.hi = N3.frac (266710556469) (549755813888) := by simp only [q11EdgeS005G038082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (533421112935 : Int) * (2199023255552 : Int) = (533421112935 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P07LogValue.lo) = N3.frac (533421112935) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (266710556469 : Int) * (1099511627776 : Int) = (266710556469 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P07LogValue.hi) = N3.frac (266710556469) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G038082P07AtanValue.lo = N3.frac (-103399415207) (68719476736) := by simp only [q11EdgeS005G038082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G038082P07AtanValue.hi = N3.frac (-827195321655) (549755813888) := by simp only [q11EdgeS005G038082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((266710556469 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-832801071307 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P07LogValue.hi) - (1 : Rat)) = N3.frac (-832801071307) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (115333088623894825555625 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (126810072009292267495688807383040000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-146673285863190681548533 : Int) * (-832801071307 : Int) * (126810072009292267495688807383040000 : Int) = (122149669598983057830837760114242631 : Int) * 115333088623894825555625 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G038082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P07LogValue.hi) - (1 : Rat))) = N3.frac (122149669598983057830837760114242631) (126810072009292267495688807383040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (198140737514519167962013761536 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (15543472706285000000 : Int) * (-103399415207 : Int) * (198140737514519167962013761536 : Int) = (-25112281064309916773062421875 : Int) * 184532941798231720889 * 68719476736 := by decide +kernel
  have hBridge52 : (q11EdgeS005G038082Y * q11EdgeS005G038082P07AtanValue.lo) = N3.frac (-25112281064309916773062421875) (198140737514519167962013761536) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (126810072009292267495688807383040000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (198140737514519167962013761536 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (126810072009292267495688807383040000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((122149669598983057830837760114242631 : Int) * 198140737514519167962013761536 + (-25112281064309916773062421875 : Int) * 126810072009292267495688807383040000) * (126810072009292267495688807383040000 : Int) = (106077809717824711096077810114242631 : Int) * 126810072009292267495688807383040000 * 198140737514519167962013761536 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G038082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G038082Y * q11EdgeS005G038082P07AtanValue.lo)) = N3.frac (106077809717824711096077810114242631) (126810072009292267495688807383040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((533421112935 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1665602142617 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1665602142617) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (115333088623894825555625 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (253620144018584534991377614766080000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-146673285863190681548533 : Int) * (-1665602142617 : Int) * (253620144018584534991377614766080000 : Int) = (244299339198406135519265092273130861 : Int) * 115333088623894825555625 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G038082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P07LogValue.lo) - (1 : Rat))) = N3.frac (244299339198406135519265092273130861) (253620144018584534991377614766080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (1585125900116153343696110092288 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (15543472706285000000 : Int) * (-827195321655 : Int) * (1585125900116153343696110092288 : Int) = (-200898248514236467423463671875 : Int) * 184532941798231720889 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G038082Y * q11EdgeS005G038082P07AtanValue.hi) = N3.frac (-200898248514236467423463671875) (1585125900116153343696110092288) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (253620144018584534991377614766080000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1585125900116153343696110092288 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (253620144018584534991377614766080000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((244299339198406135519265092273130861 : Int) * 1585125900116153343696110092288 + (-200898248514236467423463671875 : Int) * 253620144018584534991377614766080000) * (253620144018584534991377614766080000 : Int) = (212155619436128300731510904773130861 : Int) * 253620144018584534991377614766080000 * 1585125900116153343696110092288 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G038082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G038082Y * q11EdgeS005G038082P07AtanValue.hi)) = N3.frac (212155619436128300731510904773130861) (253620144018584534991377614766080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (126810072009292267495688807383040000 : Nat) := by decide +kernel
  have hInt79 : (919751746732 : Int) * 126810072009292267495688807383040000 ≤ (106077809717824711096077810114242631 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (106077809717824711096077810114242631 : Int) * 1099511627776 < ((919751746732 : Int)+1) * 126810072009292267495688807383040000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G038082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G038082Y * q11EdgeS005G038082P07AtanValue.lo))) = N3.frac (919751746732) 1099511627776 := root129_rdn_cert (919751746732 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (253620144018584534991377614766080000 : Nat) := by decide +kernel
  have hInt83 : ((919751746735 : Int)-1) * 253620144018584534991377614766080000 < (212155619436128300731510904773130861 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (212155619436128300731510904773130861 : Int) * 1099511627776 ≤ (919751746735 : Int) * 253620144018584534991377614766080000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G038082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G038082Y * q11EdgeS005G038082P07AtanValue.hi))) = N3.frac (919751746735) 1099511627776 := root129_rup_cert (919751746735 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G038082P07.g.lo = N3.frac (229937936683) (274877906944) := by simp only [q11EdgeS005G038082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (919751746732 : Int) * 274877906944 = (229937936683 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G038082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G038082Y * q11EdgeS005G038082P07AtanValue.lo))) = q11EdgeS005G038082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G038082P07.g.hi = N3.frac (919751746735) (1099511627776) := by simp only [q11EdgeS005G038082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (919751746735 : Int) * 1099511627776 = (919751746735 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G038082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G038082Y * q11EdgeS005G038082P07AtanValue.hi))) = q11EdgeS005G038082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G038082P07.l.lo = N3.frac (533421112935) (2199023255552) := by simp only [q11EdgeS005G038082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (533421112935 : Int) * 2199023255552 = (533421112935 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P07LogValue.lo) = q11EdgeS005G038082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G038082P07.l.hi = N3.frac (266710556469) (1099511627776) := by simp only [q11EdgeS005G038082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (266710556469 : Int) * 1099511627776 = (266710556469 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P07LogValue.hi) = q11EdgeS005G038082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G038082P07.a.lo = N3.frac (-103399415207) (68719476736) := by simp only [q11EdgeS005G038082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-103399415207 : Int) * 68719476736 = (-103399415207 : Int) * 68719476736 := by decide +kernel
  have hBridge110 : q11EdgeS005G038082P07AtanValue.lo = q11EdgeS005G038082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G038082P07.a.hi = N3.frac (-827195321655) (549755813888) := by simp only [q11EdgeS005G038082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-827195321655 : Int) * 549755813888 = (-827195321655 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G038082P07AtanValue.hi = q11EdgeS005G038082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G038082P07_exact : edge (q11EdgeS005G038082X - pinnedEdge 7) q11EdgeS005G038082Y = q11EdgeS005G038082P07 := by
  rw [q11EdgeS005G038082P07U_exact]
  exact q11EdgeS005G038082P07AtU_exact

end Li2Lean.P0.Q11Data
end
