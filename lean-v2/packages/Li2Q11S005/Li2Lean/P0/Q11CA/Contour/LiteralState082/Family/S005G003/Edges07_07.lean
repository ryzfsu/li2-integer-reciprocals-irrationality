/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G003.Coordinates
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

def q11EdgeS005G003082P07U : Rat := ((290354388325195754003 : Rat) / 1025345523584382250625)
def q11EdgeS005G003082P07LogArgument : Rat := ((1396463145962735422687333071249579690524009 : Rat) / 1051333442734530978139518018595540312890625)
def q11EdgeS005G003082P07AtanArgument : Rat := ((290354388325195754003 : Rat) / 1145494423881250000000)
theorem q11EdgeS005G003082P07U_exact : q11EdgeS005G003082X - pinnedEdge 7 = q11EdgeS005G003082P07U := by
  have hBridge1 : q11EdgeS005G003082X = N3.frac (11550944818861006287649) (8202764188675058005000) := by simp only [q11EdgeS005G003082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1025345523584382250625 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((11550944818861006287649 : Int) * 32 - (36 : Int) * 8202764188675058005000) * (1025345523584382250625 : Int) = (290354388325195754003 : Int) * 8202764188675058005000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G003082X - pinnedEdge 7) = N3.frac (290354388325195754003) (1025345523584382250625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G003082P07U = N3.frac (290354388325195754003) (1025345523584382250625) := by simp only [q11EdgeS005G003082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (1025345523584382250625 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1025345523584382250625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (290354388325195754003 : Int) * 1025345523584382250625 = (290354388325195754003 : Int) * 1025345523584382250625 := by decide +kernel
  have hBridge12 : (q11EdgeS005G003082X - pinnedEdge 7) = q11EdgeS005G003082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G003082P07LogArgument_exact : q11EdgeS005G003082P07U ^ 2 + q11EdgeS005G003082Y ^ 2 = q11EdgeS005G003082P07LogArgument := by
  have hBridge1 : q11EdgeS005G003082P07U = N3.frac (290354388325195754003) (1025345523584382250625) := by simp only [q11EdgeS005G003082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1025345523584382250625 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1025345523584382250625 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1051333442734530978139518018595540312890625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (290354388325195754003 : Int) * (290354388325195754003 : Int) * (1051333442734530978139518018595540312890625 : Int) = (84305670819698572373231508749579690524009 : Int) * 1025345523584382250625 * 1025345523584382250625 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082P07U * q11EdgeS005G003082P07U) = N3.frac (84305670819698572373231508749579690524009) (1051333442734530978139518018595540312890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P07U ^ 2) = (q11EdgeS005G003082P07U * q11EdgeS005G003082P07U) := pow_two q11EdgeS005G003082P07U
  have hBridge8 : (q11EdgeS005G003082P07U ^ 2) = N3.frac (84305670819698572373231508749579690524009) (1051333442734530978139518018595540312890625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082Y = N3.frac (1832791078210000000) (1640552837735011601) := by simp only [q11EdgeS005G003082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1640552837735011601 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1640552837735011601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2691413613400399304037166127604583201 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1832791078210000000 : Int) * (1832791078210000000 : Int) * (2691413613400399304037166127604583201 : Int) = (3359123136366174336804100000000000000 : Int) * 1640552837735011601 * 1640552837735011601 := by decide +kernel
  have hBridge14 : (q11EdgeS005G003082Y * q11EdgeS005G003082Y) = N3.frac (3359123136366174336804100000000000000) (2691413613400399304037166127604583201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G003082Y ^ 2) = (q11EdgeS005G003082Y * q11EdgeS005G003082Y) := pow_two q11EdgeS005G003082Y
  have hBridge16 : (q11EdgeS005G003082Y ^ 2) = N3.frac (3359123136366174336804100000000000000) (2691413613400399304037166127604583201) := hBridge15.trans hBridge14
  have hInt17 : (1051333442734530978139518018595540312890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2691413613400399304037166127604583201 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1051333442734530978139518018595540312890625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((84305670819698572373231508749579690524009 : Int) * 2691413613400399304037166127604583201 + (3359123136366174336804100000000000000 : Int) * 1051333442734530978139518018595540312890625) * (1051333442734530978139518018595540312890625 : Int) = (1396463145962735422687333071249579690524009 : Int) * 1051333442734530978139518018595540312890625 * 2691413613400399304037166127604583201 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G003082P07U ^ 2) + (q11EdgeS005G003082Y ^ 2)) = N3.frac (1396463145962735422687333071249579690524009) (1051333442734530978139518018595540312890625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G003082P07LogArgument = N3.frac (1396463145962735422687333071249579690524009) (1051333442734530978139518018595540312890625) := by simp only [q11EdgeS005G003082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1051333442734530978139518018595540312890625 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1051333442734530978139518018595540312890625 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1396463145962735422687333071249579690524009 : Int) * 1051333442734530978139518018595540312890625 = (1396463145962735422687333071249579690524009 : Int) * 1051333442734530978139518018595540312890625 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G003082P07U ^ 2) + (q11EdgeS005G003082Y ^ 2)) = q11EdgeS005G003082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G003082P07AtanArgument_exact : q11EdgeS005G003082P07U / q11EdgeS005G003082Y = q11EdgeS005G003082P07AtanArgument := by
  have hBridge1 : q11EdgeS005G003082P07U = N3.frac (290354388325195754003) (1025345523584382250625) := by simp only [q11EdgeS005G003082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082Y = N3.frac (1832791078210000000) (1640552837735011601) := by simp only [q11EdgeS005G003082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1025345523584382250625 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1640552837735011601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1145494423881250000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1832791078210000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (290354388325195754003 : Int) * 1640552837735011601 * (1145494423881250000000 : Int) = (290354388325195754003 : Int) * 1025345523584382250625 * (1832791078210000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082P07U / q11EdgeS005G003082Y) = N3.frac (290354388325195754003) (1145494423881250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G003082P07AtanArgument = N3.frac (290354388325195754003) (1145494423881250000000) := by simp only [q11EdgeS005G003082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1145494423881250000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1145494423881250000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (290354388325195754003 : Int) * 1145494423881250000000 = (290354388325195754003 : Int) * 1145494423881250000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G003082P07U / q11EdgeS005G003082Y) = q11EdgeS005G003082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G003082P07LogK : Int := 0
def q11EdgeS005G003082P07LogDown : Rat := ((730228586067 : Rat) / 549755813888)
def q11EdgeS005G003082P07LogUp : Rat := ((1460457172135 : Rat) / 1099511627776)
def q11EdgeS005G003082P07LogY : Rat := ((180472772179 : Rat) / 1279984399955)
theorem q11EdgeS005G003082P07LogK_exact : logRed q11EdgeS005G003082P07LogArgument = q11EdgeS005G003082P07LogK := by
  have hBridge1 : q11EdgeS005G003082P07LogArgument = N3.frac (1396463145962735422687333071249579690524009) (1051333442734530978139518018595540312890625) := by simp only [q11EdgeS005G003082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1051333442734530978139518018595540312890625 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (173949371517218508393283630308205624778639 : Int) * 1396463145962735422687333071249579690524009 + (-231053133775858636904595582338870341285542 : Int) * 1051333442734530978139518018595540312890625 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G003082P07LogArgument.num = (1396463145962735422687333071249579690524009 : Int) ∧ q11EdgeS005G003082P07LogArgument.den = (1051333442734530978139518018595540312890625 : Nat) := N3.canonical hInt2 (173949371517218508393283630308205624778639) (-231053133775858636904595582338870341285542) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 1396463145962735422687333071249579690524009 := by decide +kernel
  have hInt6 : (1396463145962735422687333071249579690524009 : Nat) < 2 ^ (140 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 1396463145962735422687333071249579690524009 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 139 ≤ 1051333442734530978139518018595540312890625 := by decide +kernel
  have hInt9 : (1051333442734530978139518018595540312890625 : Nat) < 2 ^ (139 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 1051333442734530978139518018595540312890625 = 139 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1051333442734530978139518018595540312890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2102666885469061956279036037191080625781250 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1396463145962735422687333071249579690524009 : Int) * 1 * (2102666885469061956279036037191080625781250 : Int) = (1396463145962735422687333071249579690524009 : Int) * 1051333442734530978139518018595540312890625 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G003082P07LogArgument / pow2z (1 : Int)) = N3.frac (1396463145962735422687333071249579690524009) (2102666885469061956279036037191080625781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (2102666885469061956279036037191080625781250 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (1396463145962735422687333071249579690524009 : Int) * 3 ≤ (4 : Int) * 2102666885469061956279036037191080625781250 := by decide +kernel
  have hBridge42 : (q11EdgeS005G003082P07LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (2102666885469061956279036037191080625781250 : Int) := by decide +kernel
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : (1396463145962735422687333071249579690524009 : Int) * 3 < (2 : Int) * 2102666885469061956279036037191080625781250 := by decide +kernel
  have hBridge46 : (q11EdgeS005G003082P07LogArgument / pow2z (1 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 139 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G003082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G003082P07LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1396463145962735422687333071249579690524009 : Int) - (Nat.log2 1051333442734530978139518018595540312890625 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS005G003082P07LogArgument 1 he hBridge42 hBridge46
theorem q11EdgeS005G003082P07LogDown_exact : rdn (q11EdgeS005G003082P07LogArgument / pow2z q11EdgeS005G003082P07LogK) = q11EdgeS005G003082P07LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G003082P07LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G003082P07LogK]
  have hBridge8 : pow2z q11EdgeS005G003082P07LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082P07LogArgument = N3.frac (1396463145962735422687333071249579690524009) (1051333442734530978139518018595540312890625) := by simp only [q11EdgeS005G003082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1051333442734530978139518018595540312890625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1051333442734530978139518018595540312890625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1396463145962735422687333071249579690524009 : Int) * 1 * (1051333442734530978139518018595540312890625 : Int) = (1396463145962735422687333071249579690524009 : Int) * 1051333442734530978139518018595540312890625 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082P07LogArgument / pow2z q11EdgeS005G003082P07LogK) = N3.frac (1396463145962735422687333071249579690524009) (1051333442734530978139518018595540312890625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1051333442734530978139518018595540312890625 : Nat) := by decide +kernel
  have hInt17 : (1460457172134 : Int) * 1051333442734530978139518018595540312890625 ≤ (1396463145962735422687333071249579690524009 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1396463145962735422687333071249579690524009 : Int) * 1099511627776 < ((1460457172134 : Int)+1) * 1051333442734530978139518018595540312890625 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G003082P07LogArgument / pow2z q11EdgeS005G003082P07LogK)) = N3.frac (1460457172134) 1099511627776 := root129_rdn_cert (1460457172134 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G003082P07LogDown = N3.frac (730228586067) (549755813888) := by simp only [q11EdgeS005G003082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1460457172134 : Int) * 549755813888 = (730228586067 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G003082P07LogArgument / pow2z q11EdgeS005G003082P07LogK)) = q11EdgeS005G003082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G003082P07LogUp_exact : rup (q11EdgeS005G003082P07LogArgument / pow2z q11EdgeS005G003082P07LogK) = q11EdgeS005G003082P07LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G003082P07LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G003082P07LogK]
  have hBridge8 : pow2z q11EdgeS005G003082P07LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082P07LogArgument = N3.frac (1396463145962735422687333071249579690524009) (1051333442734530978139518018595540312890625) := by simp only [q11EdgeS005G003082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1051333442734530978139518018595540312890625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1051333442734530978139518018595540312890625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1396463145962735422687333071249579690524009 : Int) * 1 * (1051333442734530978139518018595540312890625 : Int) = (1396463145962735422687333071249579690524009 : Int) * 1051333442734530978139518018595540312890625 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082P07LogArgument / pow2z q11EdgeS005G003082P07LogK) = N3.frac (1396463145962735422687333071249579690524009) (1051333442734530978139518018595540312890625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1051333442734530978139518018595540312890625 : Nat) := by decide +kernel
  have hInt17 : ((1460457172135 : Int)-1) * 1051333442734530978139518018595540312890625 < (1396463145962735422687333071249579690524009 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1396463145962735422687333071249579690524009 : Int) * 1099511627776 ≤ (1460457172135 : Int) * 1051333442734530978139518018595540312890625 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G003082P07LogArgument / pow2z q11EdgeS005G003082P07LogK)) = N3.frac (1460457172135) 1099511627776 := root129_rup_cert (1460457172135 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G003082P07LogUp = N3.frac (1460457172135) (1099511627776) := by simp only [q11EdgeS005G003082P07LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1460457172135 : Int) * 1099511627776 = (1460457172135 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G003082P07LogArgument / pow2z q11EdgeS005G003082P07LogK)) = q11EdgeS005G003082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G003082P07LogY_exact : logCoordinate q11EdgeS005G003082P07LogDown = q11EdgeS005G003082P07LogY := by
  have hBridge1 : q11EdgeS005G003082P07LogDown = N3.frac (730228586067) (549755813888) := by simp only [q11EdgeS005G003082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((730228586067 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (180472772179 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G003082P07LogDown - (1 : Rat)) = N3.frac (180472772179) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((730228586067 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1279984399955 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G003082P07LogDown + (1 : Rat)) = N3.frac (1279984399955) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1279984399955 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1279984399955 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (180472772179 : Int) * 549755813888 * (1279984399955 : Int) = (180472772179 : Int) * 549755813888 * (1279984399955 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G003082P07LogDown - (1 : Rat)) / (q11EdgeS005G003082P07LogDown + (1 : Rat))) = N3.frac (180472772179) (1279984399955) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G003082P07LogDown = ((q11EdgeS005G003082P07LogDown - (1 : Rat)) / (q11EdgeS005G003082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G003082P07LogDown = N3.frac (180472772179) (1279984399955) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G003082P07LogY = N3.frac (180472772179) (1279984399955) := by simp only [q11EdgeS005G003082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1279984399955 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1279984399955 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (180472772179 : Int) * 1279984399955 = (180472772179 : Int) * 1279984399955 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G003082P07LogDown = q11EdgeS005G003082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G003082P07LogH0 : Rat := ((1176481137759872529484364594332591330008937154349317381238686232758804850584322327685036697339479379831385016161767365862084 : Rat) / 1168643266153649482465454157688851881305918096909649536043671906192432649027378095435930744265415315692507652488825185546875)
def q11EdgeS005G003082P07LogH1 : Rat := ((240643849411367771569252214812519872364319770376475543943827384043234180888754053063619375930993249 : Rat) / 713300630149046328457151173087118421306746558121189633489226992555656245402068075692491947413671875)
def q11EdgeS005G003082P07LogH2 : Rat := ((88330840151946487635586962691683964716613384472160372360744901306788268064 : Rat) / 435374766369578749163268388726967726193077532914294187864514412239572796875)
def q11EdgeS005G003082P07LogH3 : Rat := ((269913858706502039045595363334101920441952073588703 : Rat) / 1860167023912912971662822088104334396892539441733125)
def q11EdgeS005G003082P07LogH4 : Rat := ((18315094498891534571694644 : Rat) / 162197646348687978996200475)
def q11EdgeS005G003082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G003082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G003082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G003082P07LogP1 : Rat := ((32570421497973236408041 : Rat) / 1638360064128161404002025)
def q11EdgeS005G003082P07LogP2 : Rat := ((1060832356555637161062190489220690547849457681 : Rat) / 2684223699730033148142600415734970269686204100625)
def q11EdgeS005G003082P07LogP3 : Rat := ((34551756991705334139419898153424791056805140971160775087666277612921 : Rat) / 4397724912824027769325943320474421476697752857720143311762771840803765625)
def q11EdgeS005G003082P07LogP4 : Rat := ((1125365288715386493610242653154806130391580703997776341746542943042485788268061365809897761 : Rat) / 7205056870192387156132840132193115366734813718395854883729565581370265105071394703964565125390625)
def q11EdgeS005G003082P07LogP5 : Rat := ((36653621792648482237469886111909890816176118524357597090566582693197320432839082028119673352349957640761088296201 : Rat) / 11804477435895449317832870279685372538443617140501510465087595012044774232599778741777078224903185006995026792816416015625)
def q11EdgeS005G003082P07LogP6 : Rat := ((1193823911213858441646882365662437238305566059611952337805345750019775094194414938094117771016808064060411651424392978055733705906152241 : Rat) / 19339984408873102643368002541321016029211288623809892504633069099575591801006581942176134235741906934137731081934079488034133920066039179931640625)
theorem q11EdgeS005G003082P07LogH6_exact : hsum (q11EdgeS005G003082P07LogY ^ 2) 6 0 = q11EdgeS005G003082P07LogH6 := by
  have hBridge1 : q11EdgeS005G003082P07LogY = N3.frac (180472772179) (1279984399955) := by simp only [q11EdgeS005G003082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1279984399955 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1279984399955 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1638360064128161404002025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (180472772179 : Int) * (180472772179 : Int) * (1638360064128161404002025 : Int) = (32570421497973236408041 : Int) * 1279984399955 * 1279984399955 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082P07LogY * q11EdgeS005G003082P07LogY) = N3.frac (32570421497973236408041) (1638360064128161404002025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P07LogY ^ 2) = (q11EdgeS005G003082P07LogY * q11EdgeS005G003082P07LogY) := pow_two q11EdgeS005G003082P07LogY
  have hBridge8 : (q11EdgeS005G003082P07LogY ^ 2) = N3.frac (32570421497973236408041) (1638360064128161404002025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082P07LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G003082P07LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G003082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G003082P07LogH5_exact : hsum (q11EdgeS005G003082P07LogY ^ 2) 5 1 = q11EdgeS005G003082P07LogH5 := by
  have hBridge1 : q11EdgeS005G003082P07LogY = N3.frac (180472772179) (1279984399955) := by simp only [q11EdgeS005G003082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1279984399955 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1279984399955 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1638360064128161404002025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (180472772179 : Int) * (180472772179 : Int) * (1638360064128161404002025 : Int) = (32570421497973236408041 : Int) * 1279984399955 * 1279984399955 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082P07LogY * q11EdgeS005G003082P07LogY) = N3.frac (32570421497973236408041) (1638360064128161404002025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P07LogY ^ 2) = (q11EdgeS005G003082P07LogY * q11EdgeS005G003082P07LogY) := pow_two q11EdgeS005G003082P07LogY
  have hBridge8 : (q11EdgeS005G003082P07LogY ^ 2) = N3.frac (32570421497973236408041) (1638360064128161404002025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082P07LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G003082P07LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G003082P07LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G003082P07LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1638360064128161404002025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (32570421497973236408041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1638360064128161404002025 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G003082P07LogY ^ 2) * q11EdgeS005G003082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G003082P07LogY ^ 2) * q11EdgeS005G003082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G003082P07LogY ^ 2) * q11EdgeS005G003082P07LogH6)) = q11EdgeS005G003082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G003082P07LogY ^ 2) 5 0 q11EdgeS005G003082P07LogH6 q11EdgeS005G003082P07LogH5 q11EdgeS005G003082P07LogH6_exact hBridge32
theorem q11EdgeS005G003082P07LogH4_exact : hsum (q11EdgeS005G003082P07LogY ^ 2) 4 2 = q11EdgeS005G003082P07LogH4 := by
  have hBridge1 : q11EdgeS005G003082P07LogY = N3.frac (180472772179) (1279984399955) := by simp only [q11EdgeS005G003082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1279984399955 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1279984399955 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1638360064128161404002025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (180472772179 : Int) * (180472772179 : Int) * (1638360064128161404002025 : Int) = (32570421497973236408041 : Int) * 1279984399955 * 1279984399955 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082P07LogY * q11EdgeS005G003082P07LogY) = N3.frac (32570421497973236408041) (1638360064128161404002025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P07LogY ^ 2) = (q11EdgeS005G003082P07LogY * q11EdgeS005G003082P07LogY) := pow_two q11EdgeS005G003082P07LogY
  have hBridge8 : (q11EdgeS005G003082P07LogY ^ 2) = N3.frac (32570421497973236408041) (1638360064128161404002025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082P07LogH4 = N3.frac (18315094498891534571694644) (162197646348687978996200475) := by simp only [q11EdgeS005G003082P07LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G003082P07LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G003082P07LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1638360064128161404002025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (18021960705409775444022275 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (32570421497973236408041 : Int) * (1 : Int) * (18021960705409775444022275 : Int) = (32570421497973236408041 : Int) * 1638360064128161404002025 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G003082P07LogY ^ 2) * q11EdgeS005G003082P07LogH5) = N3.frac (32570421497973236408041) (18021960705409775444022275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (18021960705409775444022275 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (162197646348687978996200475 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 18021960705409775444022275 + (32570421497973236408041 : Int) * 9) * (162197646348687978996200475 : Int) = (18315094498891534571694644 : Int) * 9 * 18021960705409775444022275 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G003082P07LogY ^ 2) * q11EdgeS005G003082P07LogH5)) = N3.frac (18315094498891534571694644) (162197646348687978996200475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (162197646348687978996200475 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (162197646348687978996200475 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (18315094498891534571694644 : Int) * 162197646348687978996200475 = (18315094498891534571694644 : Int) * 162197646348687978996200475 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G003082P07LogY ^ 2) * q11EdgeS005G003082P07LogH5)) = q11EdgeS005G003082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G003082P07LogY ^ 2) 4 1 q11EdgeS005G003082P07LogH5 q11EdgeS005G003082P07LogH4 q11EdgeS005G003082P07LogH5_exact hBridge32
theorem q11EdgeS005G003082P07LogH3_exact : hsum (q11EdgeS005G003082P07LogY ^ 2) 3 3 = q11EdgeS005G003082P07LogH3 := by
  have hBridge1 : q11EdgeS005G003082P07LogY = N3.frac (180472772179) (1279984399955) := by simp only [q11EdgeS005G003082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1279984399955 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1279984399955 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1638360064128161404002025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (180472772179 : Int) * (180472772179 : Int) * (1638360064128161404002025 : Int) = (32570421497973236408041 : Int) * 1279984399955 * 1279984399955 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082P07LogY * q11EdgeS005G003082P07LogY) = N3.frac (32570421497973236408041) (1638360064128161404002025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P07LogY ^ 2) = (q11EdgeS005G003082P07LogY * q11EdgeS005G003082P07LogY) := pow_two q11EdgeS005G003082P07LogY
  have hBridge8 : (q11EdgeS005G003082P07LogY ^ 2) = N3.frac (32570421497973236408041) (1638360064128161404002025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082P07LogH3 = N3.frac (269913858706502039045595363334101920441952073588703) (1860167023912912971662822088104334396892539441733125) := by simp only [q11EdgeS005G003082P07LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G003082P07LogH4 = N3.frac (18315094498891534571694644) (162197646348687978996200475) := by simp only [q11EdgeS005G003082P07LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1638360064128161404002025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (162197646348687978996200475 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (265738146273273281666117441157762056698934205961875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (32570421497973236408041 : Int) * (18315094498891534571694644 : Int) * (265738146273273281666117441157762056698934205961875 : Int) = (596530347604108197068274596619980534716838232404 : Int) * 1638360064128161404002025 * 162197646348687978996200475 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G003082P07LogY ^ 2) * q11EdgeS005G003082P07LogH4) = N3.frac (596530347604108197068274596619980534716838232404) (265738146273273281666117441157762056698934205961875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (265738146273273281666117441157762056698934205961875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1860167023912912971662822088104334396892539441733125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 265738146273273281666117441157762056698934205961875 + (596530347604108197068274596619980534716838232404 : Int) * 7) * (1860167023912912971662822088104334396892539441733125 : Int) = (269913858706502039045595363334101920441952073588703 : Int) * 7 * 265738146273273281666117441157762056698934205961875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G003082P07LogY ^ 2) * q11EdgeS005G003082P07LogH4)) = N3.frac (269913858706502039045595363334101920441952073588703) (1860167023912912971662822088104334396892539441733125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1860167023912912971662822088104334396892539441733125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1860167023912912971662822088104334396892539441733125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (269913858706502039045595363334101920441952073588703 : Int) * 1860167023912912971662822088104334396892539441733125 = (269913858706502039045595363334101920441952073588703 : Int) * 1860167023912912971662822088104334396892539441733125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G003082P07LogY ^ 2) * q11EdgeS005G003082P07LogH4)) = q11EdgeS005G003082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G003082P07LogY ^ 2) 3 2 q11EdgeS005G003082P07LogH4 q11EdgeS005G003082P07LogH3 q11EdgeS005G003082P07LogH4_exact hBridge32
theorem q11EdgeS005G003082P07LogH2_exact : hsum (q11EdgeS005G003082P07LogY ^ 2) 2 4 = q11EdgeS005G003082P07LogH2 := by
  have hBridge1 : q11EdgeS005G003082P07LogY = N3.frac (180472772179) (1279984399955) := by simp only [q11EdgeS005G003082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1279984399955 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1279984399955 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1638360064128161404002025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (180472772179 : Int) * (180472772179 : Int) * (1638360064128161404002025 : Int) = (32570421497973236408041 : Int) * 1279984399955 * 1279984399955 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082P07LogY * q11EdgeS005G003082P07LogY) = N3.frac (32570421497973236408041) (1638360064128161404002025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P07LogY ^ 2) = (q11EdgeS005G003082P07LogY * q11EdgeS005G003082P07LogY) := pow_two q11EdgeS005G003082P07LogY
  have hBridge8 : (q11EdgeS005G003082P07LogY ^ 2) = N3.frac (32570421497973236408041) (1638360064128161404002025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082P07LogH2 = N3.frac (88330840151946487635586962691683964716613384472160372360744901306788268064) (435374766369578749163268388726967726193077532914294187864514412239572796875) := by simp only [q11EdgeS005G003082P07LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G003082P07LogH3 = N3.frac (269913858706502039045595363334101920441952073588703) (1860167023912912971662822088104334396892539441733125) := by simp only [q11EdgeS005G003082P07LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1638360064128161404002025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1860167023912912971662822088104334396892539441733125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (435374766369578749163268388726967726193077532914294187864514412239572796875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (32570421497973236408041 : Int) * (269913858706502039045595363334101920441952073588703 : Int) * (435374766369578749163268388726967726193077532914294187864514412239572796875 : Int) = (1255886878030737802933284946290419477997877889301534787842018858873708689 : Int) * 1638360064128161404002025 * 1860167023912912971662822088104334396892539441733125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G003082P07LogY ^ 2) * q11EdgeS005G003082P07LogH3) = N3.frac (1255886878030737802933284946290419477997877889301534787842018858873708689) (435374766369578749163268388726967726193077532914294187864514412239572796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (435374766369578749163268388726967726193077532914294187864514412239572796875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (435374766369578749163268388726967726193077532914294187864514412239572796875 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 435374766369578749163268388726967726193077532914294187864514412239572796875 + (1255886878030737802933284946290419477997877889301534787842018858873708689 : Int) * 5) * (435374766369578749163268388726967726193077532914294187864514412239572796875 : Int) = (88330840151946487635586962691683964716613384472160372360744901306788268064 : Int) * 5 * 435374766369578749163268388726967726193077532914294187864514412239572796875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G003082P07LogY ^ 2) * q11EdgeS005G003082P07LogH3)) = N3.frac (88330840151946487635586962691683964716613384472160372360744901306788268064) (435374766369578749163268388726967726193077532914294187864514412239572796875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (435374766369578749163268388726967726193077532914294187864514412239572796875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (435374766369578749163268388726967726193077532914294187864514412239572796875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (88330840151946487635586962691683964716613384472160372360744901306788268064 : Int) * 435374766369578749163268388726967726193077532914294187864514412239572796875 = (88330840151946487635586962691683964716613384472160372360744901306788268064 : Int) * 435374766369578749163268388726967726193077532914294187864514412239572796875 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G003082P07LogY ^ 2) * q11EdgeS005G003082P07LogH3)) = q11EdgeS005G003082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G003082P07LogY ^ 2) 2 3 q11EdgeS005G003082P07LogH3 q11EdgeS005G003082P07LogH2 q11EdgeS005G003082P07LogH3_exact hBridge32
theorem q11EdgeS005G003082P07LogH1_exact : hsum (q11EdgeS005G003082P07LogY ^ 2) 1 5 = q11EdgeS005G003082P07LogH1 := by
  have hBridge1 : q11EdgeS005G003082P07LogY = N3.frac (180472772179) (1279984399955) := by simp only [q11EdgeS005G003082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1279984399955 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1279984399955 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1638360064128161404002025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (180472772179 : Int) * (180472772179 : Int) * (1638360064128161404002025 : Int) = (32570421497973236408041 : Int) * 1279984399955 * 1279984399955 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082P07LogY * q11EdgeS005G003082P07LogY) = N3.frac (32570421497973236408041) (1638360064128161404002025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P07LogY ^ 2) = (q11EdgeS005G003082P07LogY * q11EdgeS005G003082P07LogY) := pow_two q11EdgeS005G003082P07LogY
  have hBridge8 : (q11EdgeS005G003082P07LogY ^ 2) = N3.frac (32570421497973236408041) (1638360064128161404002025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082P07LogH1 = N3.frac (240643849411367771569252214812519872364319770376475543943827384043234180888754053063619375930993249) (713300630149046328457151173087118421306746558121189633489226992555656245402068075692491947413671875) := by simp only [q11EdgeS005G003082P07LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G003082P07LogH2 = N3.frac (88330840151946487635586962691683964716613384472160372360744901306788268064) (435374766369578749163268388726967726193077532914294187864514412239572796875) := by simp only [q11EdgeS005G003082P07LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1638360064128161404002025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (435374766369578749163268388726967726193077532914294187864514412239572796875 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (713300630149046328457151173087118421306746558121189633489226992555656245402068075692491947413671875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (32570421497973236408041 : Int) * (88330840151946487635586962691683964716613384472160372360744901306788268064 : Int) * (713300630149046328457151173087118421306746558121189633489226992555656245402068075692491947413671875 : Int) = (2876972695018995416868490450147065262070917669412332780751719858015432421398027832788726793102624 : Int) * 1638360064128161404002025 * 435374766369578749163268388726967726193077532914294187864514412239572796875 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G003082P07LogY ^ 2) * q11EdgeS005G003082P07LogH2) = N3.frac (2876972695018995416868490450147065262070917669412332780751719858015432421398027832788726793102624) (713300630149046328457151173087118421306746558121189633489226992555656245402068075692491947413671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (713300630149046328457151173087118421306746558121189633489226992555656245402068075692491947413671875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (713300630149046328457151173087118421306746558121189633489226992555656245402068075692491947413671875 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 713300630149046328457151173087118421306746558121189633489226992555656245402068075692491947413671875 + (2876972695018995416868490450147065262070917669412332780751719858015432421398027832788726793102624 : Int) * 3) * (713300630149046328457151173087118421306746558121189633489226992555656245402068075692491947413671875 : Int) = (240643849411367771569252214812519872364319770376475543943827384043234180888754053063619375930993249 : Int) * 3 * 713300630149046328457151173087118421306746558121189633489226992555656245402068075692491947413671875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G003082P07LogY ^ 2) * q11EdgeS005G003082P07LogH2)) = N3.frac (240643849411367771569252214812519872364319770376475543943827384043234180888754053063619375930993249) (713300630149046328457151173087118421306746558121189633489226992555656245402068075692491947413671875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (713300630149046328457151173087118421306746558121189633489226992555656245402068075692491947413671875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (713300630149046328457151173087118421306746558121189633489226992555656245402068075692491947413671875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (240643849411367771569252214812519872364319770376475543943827384043234180888754053063619375930993249 : Int) * 713300630149046328457151173087118421306746558121189633489226992555656245402068075692491947413671875 = (240643849411367771569252214812519872364319770376475543943827384043234180888754053063619375930993249 : Int) * 713300630149046328457151173087118421306746558121189633489226992555656245402068075692491947413671875 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G003082P07LogY ^ 2) * q11EdgeS005G003082P07LogH2)) = q11EdgeS005G003082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G003082P07LogY ^ 2) 1 4 q11EdgeS005G003082P07LogH2 q11EdgeS005G003082P07LogH1 q11EdgeS005G003082P07LogH2_exact hBridge32
theorem q11EdgeS005G003082P07LogH0_exact : hsum (q11EdgeS005G003082P07LogY ^ 2) 0 6 = q11EdgeS005G003082P07LogH0 := by
  have hBridge1 : q11EdgeS005G003082P07LogY = N3.frac (180472772179) (1279984399955) := by simp only [q11EdgeS005G003082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1279984399955 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1279984399955 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1638360064128161404002025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (180472772179 : Int) * (180472772179 : Int) * (1638360064128161404002025 : Int) = (32570421497973236408041 : Int) * 1279984399955 * 1279984399955 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082P07LogY * q11EdgeS005G003082P07LogY) = N3.frac (32570421497973236408041) (1638360064128161404002025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P07LogY ^ 2) = (q11EdgeS005G003082P07LogY * q11EdgeS005G003082P07LogY) := pow_two q11EdgeS005G003082P07LogY
  have hBridge8 : (q11EdgeS005G003082P07LogY ^ 2) = N3.frac (32570421497973236408041) (1638360064128161404002025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082P07LogH0 = N3.frac (1176481137759872529484364594332591330008937154349317381238686232758804850584322327685036697339479379831385016161767365862084) (1168643266153649482465454157688851881305918096909649536043671906192432649027378095435930744265415315692507652488825185546875) := by simp only [q11EdgeS005G003082P07LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G003082P07LogH1 = N3.frac (240643849411367771569252214812519872364319770376475543943827384043234180888754053063619375930993249) (713300630149046328457151173087118421306746558121189633489226992555656245402068075692491947413671875) := by simp only [q11EdgeS005G003082P07LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1638360064128161404002025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (713300630149046328457151173087118421306746558121189633489226992555656245402068075692491947413671875 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1168643266153649482465454157688851881305918096909649536043671906192432649027378095435930744265415315692507652488825185546875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (32570421497973236408041 : Int) * (240643849411367771569252214812519872364319770376475543943827384043234180888754053063619375930993249 : Int) * (1168643266153649482465454157688851881305918096909649536043671906192432649027378095435930744265415315692507652488825185546875 : Int) = (7837871606223047018910436643739448703019057439667845195014326566372201556944232249105953074064064138877363672942180315209 : Int) * 1638360064128161404002025 * 713300630149046328457151173087118421306746558121189633489226992555656245402068075692491947413671875 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G003082P07LogY ^ 2) * q11EdgeS005G003082P07LogH1) = N3.frac (7837871606223047018910436643739448703019057439667845195014326566372201556944232249105953074064064138877363672942180315209) (1168643266153649482465454157688851881305918096909649536043671906192432649027378095435930744265415315692507652488825185546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1168643266153649482465454157688851881305918096909649536043671906192432649027378095435930744265415315692507652488825185546875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1168643266153649482465454157688851881305918096909649536043671906192432649027378095435930744265415315692507652488825185546875 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1168643266153649482465454157688851881305918096909649536043671906192432649027378095435930744265415315692507652488825185546875 + (7837871606223047018910436643739448703019057439667845195014326566372201556944232249105953074064064138877363672942180315209 : Int) * 1) * (1168643266153649482465454157688851881305918096909649536043671906192432649027378095435930744265415315692507652488825185546875 : Int) = (1176481137759872529484364594332591330008937154349317381238686232758804850584322327685036697339479379831385016161767365862084 : Int) * 1 * 1168643266153649482465454157688851881305918096909649536043671906192432649027378095435930744265415315692507652488825185546875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G003082P07LogY ^ 2) * q11EdgeS005G003082P07LogH1)) = N3.frac (1176481137759872529484364594332591330008937154349317381238686232758804850584322327685036697339479379831385016161767365862084) (1168643266153649482465454157688851881305918096909649536043671906192432649027378095435930744265415315692507652488825185546875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1168643266153649482465454157688851881305918096909649536043671906192432649027378095435930744265415315692507652488825185546875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1168643266153649482465454157688851881305918096909649536043671906192432649027378095435930744265415315692507652488825185546875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1176481137759872529484364594332591330008937154349317381238686232758804850584322327685036697339479379831385016161767365862084 : Int) * 1168643266153649482465454157688851881305918096909649536043671906192432649027378095435930744265415315692507652488825185546875 = (1176481137759872529484364594332591330008937154349317381238686232758804850584322327685036697339479379831385016161767365862084 : Int) * 1168643266153649482465454157688851881305918096909649536043671906192432649027378095435930744265415315692507652488825185546875 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G003082P07LogY ^ 2) * q11EdgeS005G003082P07LogH1)) = q11EdgeS005G003082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G003082P07LogY ^ 2) 0 5 q11EdgeS005G003082P07LogH1 q11EdgeS005G003082P07LogH0 q11EdgeS005G003082P07LogH1_exact hBridge32
theorem q11EdgeS005G003082P07LogP0_exact : (q11EdgeS005G003082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G003082P07LogP0 := by
  have hBridge1 : q11EdgeS005G003082P07LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G003082P07LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G003082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G003082P07LogP1_exact : (q11EdgeS005G003082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G003082P07LogP1 := by
  have hBridge1 : q11EdgeS005G003082P07LogP1 = N3.frac (32570421497973236408041) (1638360064128161404002025) := by simp only [q11EdgeS005G003082P07LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082P07LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G003082P07LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082P07LogY = N3.frac (180472772179) (1279984399955) := by simp only [q11EdgeS005G003082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1279984399955 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1279984399955 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1638360064128161404002025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (180472772179 : Int) * (180472772179 : Int) * (1638360064128161404002025 : Int) = (32570421497973236408041 : Int) * 1279984399955 * 1279984399955 := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082P07LogY * q11EdgeS005G003082P07LogY) = N3.frac (32570421497973236408041) (1638360064128161404002025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P07LogY ^ 2) = (q11EdgeS005G003082P07LogY * q11EdgeS005G003082P07LogY) := pow_two q11EdgeS005G003082P07LogY
  have hBridge10 : (q11EdgeS005G003082P07LogY ^ 2) = N3.frac (32570421497973236408041) (1638360064128161404002025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1638360064128161404002025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1638360064128161404002025 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (32570421497973236408041 : Int) * (1638360064128161404002025 : Int) = (32570421497973236408041 : Int) * 1 * 1638360064128161404002025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082P07LogP0 * (q11EdgeS005G003082P07LogY ^ 2)) = N3.frac (32570421497973236408041) (1638360064128161404002025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1638360064128161404002025 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1638360064128161404002025 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (32570421497973236408041 : Int) * 1638360064128161404002025 = (32570421497973236408041 : Int) * 1638360064128161404002025 := by decide +kernel
  have hBridge19 : (q11EdgeS005G003082P07LogP0 * (q11EdgeS005G003082P07LogY ^ 2)) = q11EdgeS005G003082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P07LogY ^ 2) 0 q11EdgeS005G003082P07LogP0 q11EdgeS005G003082P07LogP1 q11EdgeS005G003082P07LogP0_exact hBridge19
theorem q11EdgeS005G003082P07LogP2_exact : (q11EdgeS005G003082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G003082P07LogP2 := by
  have hBridge1 : q11EdgeS005G003082P07LogP2 = N3.frac (1060832356555637161062190489220690547849457681) (2684223699730033148142600415734970269686204100625) := by simp only [q11EdgeS005G003082P07LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082P07LogP1 = N3.frac (32570421497973236408041) (1638360064128161404002025) := by simp only [q11EdgeS005G003082P07LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082P07LogY = N3.frac (180472772179) (1279984399955) := by simp only [q11EdgeS005G003082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1279984399955 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1279984399955 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1638360064128161404002025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (180472772179 : Int) * (180472772179 : Int) * (1638360064128161404002025 : Int) = (32570421497973236408041 : Int) * 1279984399955 * 1279984399955 := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082P07LogY * q11EdgeS005G003082P07LogY) = N3.frac (32570421497973236408041) (1638360064128161404002025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P07LogY ^ 2) = (q11EdgeS005G003082P07LogY * q11EdgeS005G003082P07LogY) := pow_two q11EdgeS005G003082P07LogY
  have hBridge10 : (q11EdgeS005G003082P07LogY ^ 2) = N3.frac (32570421497973236408041) (1638360064128161404002025) := hBridge9.trans hBridge8
  have hInt11 : (1638360064128161404002025 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1638360064128161404002025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2684223699730033148142600415734970269686204100625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (32570421497973236408041 : Int) * (32570421497973236408041 : Int) * (2684223699730033148142600415734970269686204100625 : Int) = (1060832356555637161062190489220690547849457681 : Int) * 1638360064128161404002025 * 1638360064128161404002025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082P07LogP1 * (q11EdgeS005G003082P07LogY ^ 2)) = N3.frac (1060832356555637161062190489220690547849457681) (2684223699730033148142600415734970269686204100625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2684223699730033148142600415734970269686204100625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2684223699730033148142600415734970269686204100625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1060832356555637161062190489220690547849457681 : Int) * 2684223699730033148142600415734970269686204100625 = (1060832356555637161062190489220690547849457681 : Int) * 2684223699730033148142600415734970269686204100625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G003082P07LogP1 * (q11EdgeS005G003082P07LogY ^ 2)) = q11EdgeS005G003082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P07LogY ^ 2) 1 q11EdgeS005G003082P07LogP1 q11EdgeS005G003082P07LogP2 q11EdgeS005G003082P07LogP1_exact hBridge19
theorem q11EdgeS005G003082P07LogP3_exact : (q11EdgeS005G003082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G003082P07LogP3 := by
  have hBridge1 : q11EdgeS005G003082P07LogP3 = N3.frac (34551756991705334139419898153424791056805140971160775087666277612921) (4397724912824027769325943320474421476697752857720143311762771840803765625) := by simp only [q11EdgeS005G003082P07LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082P07LogP2 = N3.frac (1060832356555637161062190489220690547849457681) (2684223699730033148142600415734970269686204100625) := by simp only [q11EdgeS005G003082P07LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082P07LogY = N3.frac (180472772179) (1279984399955) := by simp only [q11EdgeS005G003082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1279984399955 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1279984399955 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1638360064128161404002025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (180472772179 : Int) * (180472772179 : Int) * (1638360064128161404002025 : Int) = (32570421497973236408041 : Int) * 1279984399955 * 1279984399955 := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082P07LogY * q11EdgeS005G003082P07LogY) = N3.frac (32570421497973236408041) (1638360064128161404002025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P07LogY ^ 2) = (q11EdgeS005G003082P07LogY * q11EdgeS005G003082P07LogY) := pow_two q11EdgeS005G003082P07LogY
  have hBridge10 : (q11EdgeS005G003082P07LogY ^ 2) = N3.frac (32570421497973236408041) (1638360064128161404002025) := hBridge9.trans hBridge8
  have hInt11 : (2684223699730033148142600415734970269686204100625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1638360064128161404002025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4397724912824027769325943320474421476697752857720143311762771840803765625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1060832356555637161062190489220690547849457681 : Int) * (32570421497973236408041 : Int) * (4397724912824027769325943320474421476697752857720143311762771840803765625 : Int) = (34551756991705334139419898153424791056805140971160775087666277612921 : Int) * 2684223699730033148142600415734970269686204100625 * 1638360064128161404002025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082P07LogP2 * (q11EdgeS005G003082P07LogY ^ 2)) = N3.frac (34551756991705334139419898153424791056805140971160775087666277612921) (4397724912824027769325943320474421476697752857720143311762771840803765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4397724912824027769325943320474421476697752857720143311762771840803765625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4397724912824027769325943320474421476697752857720143311762771840803765625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (34551756991705334139419898153424791056805140971160775087666277612921 : Int) * 4397724912824027769325943320474421476697752857720143311762771840803765625 = (34551756991705334139419898153424791056805140971160775087666277612921 : Int) * 4397724912824027769325943320474421476697752857720143311762771840803765625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G003082P07LogP2 * (q11EdgeS005G003082P07LogY ^ 2)) = q11EdgeS005G003082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P07LogY ^ 2) 2 q11EdgeS005G003082P07LogP2 q11EdgeS005G003082P07LogP3 q11EdgeS005G003082P07LogP2_exact hBridge19
theorem q11EdgeS005G003082P07LogP4_exact : (q11EdgeS005G003082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G003082P07LogP4 := by
  have hBridge1 : q11EdgeS005G003082P07LogP4 = N3.frac (1125365288715386493610242653154806130391580703997776341746542943042485788268061365809897761) (7205056870192387156132840132193115366734813718395854883729565581370265105071394703964565125390625) := by simp only [q11EdgeS005G003082P07LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082P07LogP3 = N3.frac (34551756991705334139419898153424791056805140971160775087666277612921) (4397724912824027769325943320474421476697752857720143311762771840803765625) := by simp only [q11EdgeS005G003082P07LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082P07LogY = N3.frac (180472772179) (1279984399955) := by simp only [q11EdgeS005G003082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1279984399955 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1279984399955 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1638360064128161404002025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (180472772179 : Int) * (180472772179 : Int) * (1638360064128161404002025 : Int) = (32570421497973236408041 : Int) * 1279984399955 * 1279984399955 := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082P07LogY * q11EdgeS005G003082P07LogY) = N3.frac (32570421497973236408041) (1638360064128161404002025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P07LogY ^ 2) = (q11EdgeS005G003082P07LogY * q11EdgeS005G003082P07LogY) := pow_two q11EdgeS005G003082P07LogY
  have hBridge10 : (q11EdgeS005G003082P07LogY ^ 2) = N3.frac (32570421497973236408041) (1638360064128161404002025) := hBridge9.trans hBridge8
  have hInt11 : (4397724912824027769325943320474421476697752857720143311762771840803765625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1638360064128161404002025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (7205056870192387156132840132193115366734813718395854883729565581370265105071394703964565125390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (34551756991705334139419898153424791056805140971160775087666277612921 : Int) * (32570421497973236408041 : Int) * (7205056870192387156132840132193115366734813718395854883729565581370265105071394703964565125390625 : Int) = (1125365288715386493610242653154806130391580703997776341746542943042485788268061365809897761 : Int) * 4397724912824027769325943320474421476697752857720143311762771840803765625 * 1638360064128161404002025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082P07LogP3 * (q11EdgeS005G003082P07LogY ^ 2)) = N3.frac (1125365288715386493610242653154806130391580703997776341746542943042485788268061365809897761) (7205056870192387156132840132193115366734813718395854883729565581370265105071394703964565125390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7205056870192387156132840132193115366734813718395854883729565581370265105071394703964565125390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (7205056870192387156132840132193115366734813718395854883729565581370265105071394703964565125390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1125365288715386493610242653154806130391580703997776341746542943042485788268061365809897761 : Int) * 7205056870192387156132840132193115366734813718395854883729565581370265105071394703964565125390625 = (1125365288715386493610242653154806130391580703997776341746542943042485788268061365809897761 : Int) * 7205056870192387156132840132193115366734813718395854883729565581370265105071394703964565125390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G003082P07LogP3 * (q11EdgeS005G003082P07LogY ^ 2)) = q11EdgeS005G003082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P07LogY ^ 2) 3 q11EdgeS005G003082P07LogP3 q11EdgeS005G003082P07LogP4 q11EdgeS005G003082P07LogP3_exact hBridge19
theorem q11EdgeS005G003082P07LogP5_exact : (q11EdgeS005G003082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G003082P07LogP5 := by
  have hBridge1 : q11EdgeS005G003082P07LogP5 = N3.frac (36653621792648482237469886111909890816176118524357597090566582693197320432839082028119673352349957640761088296201) (11804477435895449317832870279685372538443617140501510465087595012044774232599778741777078224903185006995026792816416015625) := by simp only [q11EdgeS005G003082P07LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082P07LogP4 = N3.frac (1125365288715386493610242653154806130391580703997776341746542943042485788268061365809897761) (7205056870192387156132840132193115366734813718395854883729565581370265105071394703964565125390625) := by simp only [q11EdgeS005G003082P07LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082P07LogY = N3.frac (180472772179) (1279984399955) := by simp only [q11EdgeS005G003082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1279984399955 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1279984399955 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1638360064128161404002025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (180472772179 : Int) * (180472772179 : Int) * (1638360064128161404002025 : Int) = (32570421497973236408041 : Int) * 1279984399955 * 1279984399955 := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082P07LogY * q11EdgeS005G003082P07LogY) = N3.frac (32570421497973236408041) (1638360064128161404002025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P07LogY ^ 2) = (q11EdgeS005G003082P07LogY * q11EdgeS005G003082P07LogY) := pow_two q11EdgeS005G003082P07LogY
  have hBridge10 : (q11EdgeS005G003082P07LogY ^ 2) = N3.frac (32570421497973236408041) (1638360064128161404002025) := hBridge9.trans hBridge8
  have hInt11 : (7205056870192387156132840132193115366734813718395854883729565581370265105071394703964565125390625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1638360064128161404002025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (11804477435895449317832870279685372538443617140501510465087595012044774232599778741777078224903185006995026792816416015625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1125365288715386493610242653154806130391580703997776341746542943042485788268061365809897761 : Int) * (32570421497973236408041 : Int) * (11804477435895449317832870279685372538443617140501510465087595012044774232599778741777078224903185006995026792816416015625 : Int) = (36653621792648482237469886111909890816176118524357597090566582693197320432839082028119673352349957640761088296201 : Int) * 7205056870192387156132840132193115366734813718395854883729565581370265105071394703964565125390625 * 1638360064128161404002025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082P07LogP4 * (q11EdgeS005G003082P07LogY ^ 2)) = N3.frac (36653621792648482237469886111909890816176118524357597090566582693197320432839082028119673352349957640761088296201) (11804477435895449317832870279685372538443617140501510465087595012044774232599778741777078224903185006995026792816416015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11804477435895449317832870279685372538443617140501510465087595012044774232599778741777078224903185006995026792816416015625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (11804477435895449317832870279685372538443617140501510465087595012044774232599778741777078224903185006995026792816416015625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (36653621792648482237469886111909890816176118524357597090566582693197320432839082028119673352349957640761088296201 : Int) * 11804477435895449317832870279685372538443617140501510465087595012044774232599778741777078224903185006995026792816416015625 = (36653621792648482237469886111909890816176118524357597090566582693197320432839082028119673352349957640761088296201 : Int) * 11804477435895449317832870279685372538443617140501510465087595012044774232599778741777078224903185006995026792816416015625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G003082P07LogP4 * (q11EdgeS005G003082P07LogY ^ 2)) = q11EdgeS005G003082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P07LogY ^ 2) 4 q11EdgeS005G003082P07LogP4 q11EdgeS005G003082P07LogP5 q11EdgeS005G003082P07LogP4_exact hBridge19
theorem q11EdgeS005G003082P07LogP6_exact : (q11EdgeS005G003082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G003082P07LogP6 := by
  have hBridge1 : q11EdgeS005G003082P07LogP6 = N3.frac (1193823911213858441646882365662437238305566059611952337805345750019775094194414938094117771016808064060411651424392978055733705906152241) (19339984408873102643368002541321016029211288623809892504633069099575591801006581942176134235741906934137731081934079488034133920066039179931640625) := by simp only [q11EdgeS005G003082P07LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082P07LogP5 = N3.frac (36653621792648482237469886111909890816176118524357597090566582693197320432839082028119673352349957640761088296201) (11804477435895449317832870279685372538443617140501510465087595012044774232599778741777078224903185006995026792816416015625) := by simp only [q11EdgeS005G003082P07LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082P07LogY = N3.frac (180472772179) (1279984399955) := by simp only [q11EdgeS005G003082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1279984399955 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1279984399955 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1638360064128161404002025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (180472772179 : Int) * (180472772179 : Int) * (1638360064128161404002025 : Int) = (32570421497973236408041 : Int) * 1279984399955 * 1279984399955 := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082P07LogY * q11EdgeS005G003082P07LogY) = N3.frac (32570421497973236408041) (1638360064128161404002025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P07LogY ^ 2) = (q11EdgeS005G003082P07LogY * q11EdgeS005G003082P07LogY) := pow_two q11EdgeS005G003082P07LogY
  have hBridge10 : (q11EdgeS005G003082P07LogY ^ 2) = N3.frac (32570421497973236408041) (1638360064128161404002025) := hBridge9.trans hBridge8
  have hInt11 : (11804477435895449317832870279685372538443617140501510465087595012044774232599778741777078224903185006995026792816416015625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1638360064128161404002025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (19339984408873102643368002541321016029211288623809892504633069099575591801006581942176134235741906934137731081934079488034133920066039179931640625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (36653621792648482237469886111909890816176118524357597090566582693197320432839082028119673352349957640761088296201 : Int) * (32570421497973236408041 : Int) * (19339984408873102643368002541321016029211288623809892504633069099575591801006581942176134235741906934137731081934079488034133920066039179931640625 : Int) = (1193823911213858441646882365662437238305566059611952337805345750019775094194414938094117771016808064060411651424392978055733705906152241 : Int) * 11804477435895449317832870279685372538443617140501510465087595012044774232599778741777078224903185006995026792816416015625 * 1638360064128161404002025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082P07LogP5 * (q11EdgeS005G003082P07LogY ^ 2)) = N3.frac (1193823911213858441646882365662437238305566059611952337805345750019775094194414938094117771016808064060411651424392978055733705906152241) (19339984408873102643368002541321016029211288623809892504633069099575591801006581942176134235741906934137731081934079488034133920066039179931640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19339984408873102643368002541321016029211288623809892504633069099575591801006581942176134235741906934137731081934079488034133920066039179931640625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (19339984408873102643368002541321016029211288623809892504633069099575591801006581942176134235741906934137731081934079488034133920066039179931640625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1193823911213858441646882365662437238305566059611952337805345750019775094194414938094117771016808064060411651424392978055733705906152241 : Int) * 19339984408873102643368002541321016029211288623809892504633069099575591801006581942176134235741906934137731081934079488034133920066039179931640625 = (1193823911213858441646882365662437238305566059611952337805345750019775094194414938094117771016808064060411651424392978055733705906152241 : Int) * 19339984408873102643368002541321016029211288623809892504633069099575591801006581942176134235741906934137731081934079488034133920066039179931640625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G003082P07LogP5 * (q11EdgeS005G003082P07LogY ^ 2)) = q11EdgeS005G003082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P07LogY ^ 2) 5 q11EdgeS005G003082P07LogP5 q11EdgeS005G003082P07LogP6 q11EdgeS005G003082P07LogP5_exact hBridge19
def q11EdgeS005G003082P07LogPositive : QI := ⟨((312133112223 : Rat) / 1099511627776), ((39016639033 : Rat) / 137438953472)⟩
theorem q11EdgeS005G003082P07LogPositive_exact : logPos q11EdgeS005G003082P07LogArgument q11EdgeS005G003082P07LogK = q11EdgeS005G003082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G003082P07LogArgument q11EdgeS005G003082P07LogK q11EdgeS005G003082P07LogDown q11EdgeS005G003082P07LogUp q11EdgeS005G003082P07LogY q11EdgeS005G003082P07LogH0 q11EdgeS005G003082P07LogP6 q11EdgeS005G003082P07LogPositive
    q11EdgeS005G003082P07LogDown_exact q11EdgeS005G003082P07LogUp_exact q11EdgeS005G003082P07LogY_exact q11EdgeS005G003082P07LogH0_exact q11EdgeS005G003082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G003082P07LogDown = N3.frac (730228586067) (549755813888) := by simp only [q11EdgeS005G003082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G003082P07LogUp = N3.frac (1460457172135) (1099511627776) := by simp only [q11EdgeS005G003082P07LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G003082P07LogY = N3.frac (180472772179) (1279984399955) := by simp only [q11EdgeS005G003082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G003082P07LogH0 = N3.frac (1176481137759872529484364594332591330008937154349317381238686232758804850584322327685036697339479379831385016161767365862084) (1168643266153649482465454157688851881305918096909649536043671906192432649027378095435930744265415315692507652488825185546875) := by simp only [q11EdgeS005G003082P07LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G003082P07LogP6 = N3.frac (1193823911213858441646882365662437238305566059611952337805345750019775094194414938094117771016808064060411651424392978055733705906152241) (19339984408873102643368002541321016029211288623809892504633069099575591801006581942176134235741906934137731081934079488034133920066039179931640625) := by simp only [q11EdgeS005G003082P07LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (730228586067 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G003082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (1279984399955 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 1279984399955 ≤ (180472772179 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G003082P07LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1279984399955 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1168643266153649482465454157688851881305918096909649536043671906192432649027378095435930744265415315692507652488825185546875 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1495845149789130393646940634045925024886228457063273301242203529522611953027059665853470537845504180115541302860154567465108335400390625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (180472772179 : Int) * (1176481137759872529484364594332591330008937154349317381238686232758804850584322327685036697339479379831385016161767365862084 : Int) * (1495845149789130393646940634045925024886228457063273301242203529522611953027059665853470537845504180115541302860154567465108335400390625 : Int) = (212322812347828189421712191775559509655413521090812914728454309305943554455824538473404612346202437538777755455796874829224827666161036 : Int) * 1279984399955 * 1168643266153649482465454157688851881305918096909649536043671906192432649027378095435930744265415315692507652488825185546875 := by decide +kernel
  have hBridge21 : (q11EdgeS005G003082P07LogY * q11EdgeS005G003082P07LogH0) = N3.frac (212322812347828189421712191775559509655413521090812914728454309305943554455824538473404612346202437538777755455796874829224827666161036) (1495845149789130393646940634045925024886228457063273301242203529522611953027059665853470537845504180115541302860154567465108335400390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1495845149789130393646940634045925024886228457063273301242203529522611953027059665853470537845504180115541302860154567465108335400390625 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1495845149789130393646940634045925024886228457063273301242203529522611953027059665853470537845504180115541302860154567465108335400390625 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (212322812347828189421712191775559509655413521090812914728454309305943554455824538473404612346202437538777755455796874829224827666161036 : Int) * (1495845149789130393646940634045925024886228457063273301242203529522611953027059665853470537845504180115541302860154567465108335400390625 : Int) = (424645624695656378843424383551119019310827042181625829456908618611887108911649076946809224692404875077555510911593749658449655332322072 : Int) * 1 * 1495845149789130393646940634045925024886228457063273301242203529522611953027059665853470537845504180115541302860154567465108335400390625 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G003082P07LogY * q11EdgeS005G003082P07LogH0)) = N3.frac (424645624695656378843424383551119019310827042181625829456908618611887108911649076946809224692404875077555510911593749658449655332322072) (1495845149789130393646940634045925024886228457063273301242203529522611953027059665853470537845504180115541302860154567465108335400390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1279984399955 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (19339984408873102643368002541321016029211288623809892504633069099575591801006581942176134235741906934137731081934079488034133920066039179931640625 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (24754878338730493664710517093099695795180948021059622983535811008870316016575427552261857686657637261339737424234545674356644508233841093698321303309326171875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (180472772179 : Int) * (1193823911213858441646882365662437238305566059611952337805345750019775094194414938094117771016808064060411651424392978055733705906152241 : Int) * (24754878338730493664710517093099695795180948021059622983535811008870316016575427552261857686657637261339737424234545674356644508233841093698321303309326171875 : Int) = (215452710750341397886893766743809608126606355463982607406150612391644755319366912656854104948711690924944709660471634772019775470692400144483303139 : Int) * 1279984399955 * 19339984408873102643368002541321016029211288623809892504633069099575591801006581942176134235741906934137731081934079488034133920066039179931640625 := by decide +kernel
  have hBridge31 : (q11EdgeS005G003082P07LogY * q11EdgeS005G003082P07LogP6) = N3.frac (215452710750341397886893766743809608126606355463982607406150612391644755319366912656854104948711690924944709660471634772019775470692400144483303139) (24754878338730493664710517093099695795180948021059622983535811008870316016575427552261857686657637261339737424234545674356644508233841093698321303309326171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1279984399955 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1279984399955 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1638360064128161404002025 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (180472772179 : Int) * (180472772179 : Int) * (1638360064128161404002025 : Int) = (32570421497973236408041 : Int) * 1279984399955 * 1279984399955 := by decide +kernel
  have hBridge36 : (q11EdgeS005G003082P07LogY * q11EdgeS005G003082P07LogY) = N3.frac (32570421497973236408041) (1638360064128161404002025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G003082P07LogY ^ 2) = (q11EdgeS005G003082P07LogY * q11EdgeS005G003082P07LogY) := pow_two q11EdgeS005G003082P07LogY
  have hBridge38 : (q11EdgeS005G003082P07LogY ^ 2) = N3.frac (32570421497973236408041) (1638360064128161404002025) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1638360064128161404002025 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1638360064128161404002025 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 1638360064128161404002025 - (32570421497973236408041 : Int) * 1) * (1638360064128161404002025 : Int) = (1605789642630188167593984 : Int) * 1 * 1638360064128161404002025 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G003082P07LogY ^ 2)) = N3.frac (1605789642630188167593984) (1638360064128161404002025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (24754878338730493664710517093099695795180948021059622983535811008870316016575427552261857686657637261339737424234545674356644508233841093698321303309326171875 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1638360064128161404002025 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (24262754025353413982379802827157169175132338945691539703351920096296826998303810001554101514698340465584937775409050057964075867064744417398934732800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1605789642630188167593984 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (215452710750341397886893766743809608126606355463982607406150612391644755319366912656854104948711690924944709660471634772019775470692400144483303139 : Int) * 1638360064128161404002025 * (24262754025353413982379802827157169175132338945691539703351920096296826998303810001554101514698340465584937775409050057964075867064744417398934732800000000000 : Int) = (215452710750341397886893766743809608126606355463982607406150612391644755319366912656854104948711690924944709660471634772019775470692400144483303139 : Int) * 24754878338730493664710517093099695795180948021059622983535811008870316016575427552261857686657637261339737424234545674356644508233841093698321303309326171875 * (1605789642630188167593984 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G003082P07LogY * q11EdgeS005G003082P07LogP6) / ((1 : Rat) - (q11EdgeS005G003082P07LogY ^ 2))) = N3.frac (215452710750341397886893766743809608126606355463982607406150612391644755319366912656854104948711690924944709660471634772019775470692400144483303139) (24262754025353413982379802827157169175132338945691539703351920096296826998303810001554101514698340465584937775409050057964075867064744417398934732800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (24262754025353413982379802827157169175132338945691539703351920096296826998303810001554101514698340465584937775409050057964075867064744417398934732800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (12131377012676706991189901413578584587566169472845769851675960048148413499151905000777050757349170232792468887704525028982037933532372208699467366400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (215452710750341397886893766743809608126606355463982607406150612391644755319366912656854104948711690924944709660471634772019775470692400144483303139 : Int) * (12131377012676706991189901413578584587566169472845769851675960048148413499151905000777050757349170232792468887704525028982037933532372208699467366400000000000 : Int) = (215452710750341397886893766743809608126606355463982607406150612391644755319366912656854104948711690924944709660471634772019775470692400144483303139 : Int) * 1 * 24262754025353413982379802827157169175132338945691539703351920096296826998303810001554101514698340465584937775409050057964075867064744417398934732800000000000 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G003082P07LogY * q11EdgeS005G003082P07LogP6) / ((1 : Rat) - (q11EdgeS005G003082P07LogY ^ 2)))) = N3.frac (215452710750341397886893766743809608126606355463982607406150612391644755319366912656854104948711690924944709660471634772019775470692400144483303139) (12131377012676706991189901413578584587566169472845769851675960048148413499151905000777050757349170232792468887704525028982037933532372208699467366400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G003082P07LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G003082P07LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G003082P07LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G003082P07LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1460457172135 : Int) * 549755813888 - (730228586067 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge70 : (q11EdgeS005G003082P07LogUp - q11EdgeS005G003082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1460457172134 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (730228586067 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 549755813888 * (1460457172134 : Int) = (1 : Int) * 1099511627776 * (730228586067 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G003082P07LogUp - q11EdgeS005G003082P07LogDown) / q11EdgeS005G003082P07LogDown) = N3.frac (1) (1460457172134) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1495845149789130393646940634045925024886228457063273301242203529522611953027059665853470537845504180115541302860154567465108335400390625 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (12131377012676706991189901413578584587566169472845769851675960048148413499151905000777050757349170232792468887704525028982037933532372208699467366400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (44481715713147925634362971849788143487742621400434489456145186843210849496890318336182519443613624186905719254916591772934139089618698098564713676800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((424645624695656378843424383551119019310827042181625829456908618611887108911649076946809224692404875077555510911593749658449655332322072 : Int) * 12131377012676706991189901413578584587566169472845769851675960048148413499151905000777050757349170232792468887704525028982037933532372208699467366400000000000 - (215452710750341397886893766743809608126606355463982607406150612391644755319366912656854104948711690924944709660471634772019775470692400144483303139 : Int) * 1495845149789130393646940634045925024886228457063273301242203529522611953027059665853470537845504180115541302860154567465108335400390625) * (44481715713147925634362971849788143487742621400434489456145186843210849496890318336182519443613624186905719254916591772934139089618698098564713676800000000000 : Int) = (12627621220034285683577584279989575624210499536985914033564565577955437052662332404450689601910849978125351275285153258905529766027412993243768726882005992469 : Int) * 1495845149789130393646940634045925024886228457063273301242203529522611953027059665853470537845504180115541302860154567465108335400390625 * 12131377012676706991189901413578584587566169472845769851675960048148413499151905000777050757349170232792468887704525028982037933532372208699467366400000000000 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G003082P07LogY * q11EdgeS005G003082P07LogH0)) - ((2 : Rat) * ((q11EdgeS005G003082P07LogY * q11EdgeS005G003082P07LogP6) / ((1 : Rat) - (q11EdgeS005G003082P07LogY ^ 2))))) = N3.frac (12627621220034285683577584279989575624210499536985914033564565577955437052662332404450689601910849978125351275285153258905529766027412993243768726882005992469) (44481715713147925634362971849788143487742621400434489456145186843210849496890318336182519443613624186905719254916591772934139089618698098564713676800000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G003082P07LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (44481715713147925634362971849788143487742621400434489456145186843210849496890318336182519443613624186905719254916591772934139089618698098564713676800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (44481715713147925634362971849788143487742621400434489456145186843210849496890318336182519443613624186905719254916591772934139089618698098564713676800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((12627621220034285683577584279989575624210499536985914033564565577955437052662332404450689601910849978125351275285153258905529766027412993243768726882005992469 : Int) * 1 + (0 : Int) * 44481715713147925634362971849788143487742621400434489456145186843210849496890318336182519443613624186905719254916591772934139089618698098564713676800000000000) * (44481715713147925634362971849788143487742621400434489456145186843210849496890318336182519443613624186905719254916591772934139089618698098564713676800000000000 : Int) = (12627621220034285683577584279989575624210499536985914033564565577955437052662332404450689601910849978125351275285153258905529766027412993243768726882005992469 : Int) * 44481715713147925634362971849788143487742621400434489456145186843210849496890318336182519443613624186905719254916591772934139089618698098564713676800000000000 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G003082P07LogY * q11EdgeS005G003082P07LogH0)) - ((2 : Rat) * ((q11EdgeS005G003082P07LogY * q11EdgeS005G003082P07LogP6) / ((1 : Rat) - (q11EdgeS005G003082P07LogY ^ 2))))) + ((q11EdgeS005G003082P07LogK : Rat) * L2.lo)) = N3.frac (12627621220034285683577584279989575624210499536985914033564565577955437052662332404450689601910849978125351275285153258905529766027412993243768726882005992469) (44481715713147925634362971849788143487742621400434489456145186843210849496890318336182519443613624186905719254916591772934139089618698098564713676800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1495845149789130393646940634045925024886228457063273301242203529522611953027059665853470537845504180115541302860154567465108335400390625 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (12131377012676706991189901413578584587566169472845769851675960048148413499151905000777050757349170232792468887704525028982037933532372208699467366400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (26689029427888755380617783109872886092645572840260693673687112105926509698134191001709511666168174512143431552949955063760483453771218859138828206080000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((424645624695656378843424383551119019310827042181625829456908618611887108911649076946809224692404875077555510911593749658449655332322072 : Int) * 12131377012676706991189901413578584587566169472845769851675960048148413499151905000777050757349170232792468887704525028982037933532372208699467366400000000000 + (215452710750341397886893766743809608126606355463982607406150612391644755319366912656854104948711690924944709660471634772019775470692400144483303139 : Int) * 1495845149789130393646940634045925024886228457063273301242203529522611953027059665853470537845504180115541302860154567465108335400390625) * (26689029427888755380617783109872886092645572840260693673687112105926509698134191001709511666168174512143431552949955063760483453771218859138828206080000000000 : Int) = (7576572732968563337448052718696077948199061997948616384180262819360324926120636366075628176836668048649542205240848677849393052613334808017307796764930129293 : Int) * 1495845149789130393646940634045925024886228457063273301242203529522611953027059665853470537845504180115541302860154567465108335400390625 * 12131377012676706991189901413578584587566169472845769851675960048148413499151905000777050757349170232792468887704525028982037933532372208699467366400000000000 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G003082P07LogY * q11EdgeS005G003082P07LogH0)) + ((2 : Rat) * ((q11EdgeS005G003082P07LogY * q11EdgeS005G003082P07LogP6) / ((1 : Rat) - (q11EdgeS005G003082P07LogY ^ 2))))) = N3.frac (7576572732968563337448052718696077948199061997948616384180262819360324926120636366075628176836668048649542205240848677849393052613334808017307796764930129293) (26689029427888755380617783109872886092645572840260693673687112105926509698134191001709511666168174512143431552949955063760483453771218859138828206080000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (26689029427888755380617783109872886092645572840260693673687112105926509698134191001709511666168174512143431552949955063760483453771218859138828206080000000000 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1460457172134 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (8896343142629585126872594369957628697548524280086897891229037368642169899378063667236503888722724837381143850983318354586827817923739619712942735360000000000 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((7576572732968563337448052718696077948199061997948616384180262819360324926120636366075628176836668048649542205240848677849393052613334808017307796764930129293 : Int) * 1460457172134 + (1 : Int) * 26689029427888755380617783109872886092645572840260693673687112105926509698134191001709511666168174512143431552949955063760483453771218859138828206080000000000) * (8896343142629585126872594369957628697548524280086897891229037368642169899378063667236503888722724837381143850983318354586827817923739619712942735360000000000 : Int) = (2525524244328945924095815651795989921049992045793436240504647060350017850949747305509179676811399068199348766610217155985587048474683908138881373961643376431 : Int) * 26689029427888755380617783109872886092645572840260693673687112105926509698134191001709511666168174512143431552949955063760483453771218859138828206080000000000 * 1460457172134 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G003082P07LogY * q11EdgeS005G003082P07LogH0)) + ((2 : Rat) * ((q11EdgeS005G003082P07LogY * q11EdgeS005G003082P07LogP6) / ((1 : Rat) - (q11EdgeS005G003082P07LogY ^ 2))))) + ((q11EdgeS005G003082P07LogUp - q11EdgeS005G003082P07LogDown) / q11EdgeS005G003082P07LogDown)) = N3.frac (2525524244328945924095815651795989921049992045793436240504647060350017850949747305509179676811399068199348766610217155985587048474683908138881373961643376431) (8896343142629585126872594369957628697548524280086897891229037368642169899378063667236503888722724837381143850983318354586827817923739619712942735360000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G003082P07LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (8896343142629585126872594369957628697548524280086897891229037368642169899378063667236503888722724837381143850983318354586827817923739619712942735360000000000 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (8896343142629585126872594369957628697548524280086897891229037368642169899378063667236503888722724837381143850983318354586827817923739619712942735360000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((2525524244328945924095815651795989921049992045793436240504647060350017850949747305509179676811399068199348766610217155985587048474683908138881373961643376431 : Int) * 1 + (0 : Int) * 8896343142629585126872594369957628697548524280086897891229037368642169899378063667236503888722724837381143850983318354586827817923739619712942735360000000000) * (8896343142629585126872594369957628697548524280086897891229037368642169899378063667236503888722724837381143850983318354586827817923739619712942735360000000000 : Int) = (2525524244328945924095815651795989921049992045793436240504647060350017850949747305509179676811399068199348766610217155985587048474683908138881373961643376431 : Int) * 8896343142629585126872594369957628697548524280086897891229037368642169899378063667236503888722724837381143850983318354586827817923739619712942735360000000000 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G003082P07LogY * q11EdgeS005G003082P07LogH0)) + ((2 : Rat) * ((q11EdgeS005G003082P07LogY * q11EdgeS005G003082P07LogP6) / ((1 : Rat) - (q11EdgeS005G003082P07LogY ^ 2))))) + ((q11EdgeS005G003082P07LogUp - q11EdgeS005G003082P07LogDown) / q11EdgeS005G003082P07LogDown)) + ((q11EdgeS005G003082P07LogK : Rat) * L2.hi)) = N3.frac (2525524244328945924095815651795989921049992045793436240504647060350017850949747305509179676811399068199348766610217155985587048474683908138881373961643376431) (8896343142629585126872594369957628697548524280086897891229037368642169899378063667236503888722724837381143850983318354586827817923739619712942735360000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (44481715713147925634362971849788143487742621400434489456145186843210849496890318336182519443613624186905719254916591772934139089618698098564713676800000000000 : Nat) := by decide +kernel
  have hInt113 : (312133112223 : Int) * 44481715713147925634362971849788143487742621400434489456145186843210849496890318336182519443613624186905719254916591772934139089618698098564713676800000000000 ≤ (12627621220034285683577584279989575624210499536985914033564565577955437052662332404450689601910849978125351275285153258905529766027412993243768726882005992469 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (12627621220034285683577584279989575624210499536985914033564565577955437052662332404450689601910849978125351275285153258905529766027412993243768726882005992469 : Int) * 1099511627776 < ((312133112223 : Int)+1) * 44481715713147925634362971849788143487742621400434489456145186843210849496890318336182519443613624186905719254916591772934139089618698098564713676800000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G003082P07LogY * q11EdgeS005G003082P07LogH0)) - ((2 : Rat) * ((q11EdgeS005G003082P07LogY * q11EdgeS005G003082P07LogP6) / ((1 : Rat) - (q11EdgeS005G003082P07LogY ^ 2))))) + ((q11EdgeS005G003082P07LogK : Rat) * L2.lo))) = N3.frac (312133112223) 1099511627776 := root129_rdn_cert (312133112223 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (8896343142629585126872594369957628697548524280086897891229037368642169899378063667236503888722724837381143850983318354586827817923739619712942735360000000000 : Nat) := by decide +kernel
  have hInt117 : ((312133112264 : Int)-1) * 8896343142629585126872594369957628697548524280086897891229037368642169899378063667236503888722724837381143850983318354586827817923739619712942735360000000000 < (2525524244328945924095815651795989921049992045793436240504647060350017850949747305509179676811399068199348766610217155985587048474683908138881373961643376431 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (2525524244328945924095815651795989921049992045793436240504647060350017850949747305509179676811399068199348766610217155985587048474683908138881373961643376431 : Int) * 1099511627776 ≤ (312133112264 : Int) * 8896343142629585126872594369957628697548524280086897891229037368642169899378063667236503888722724837381143850983318354586827817923739619712942735360000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G003082P07LogY * q11EdgeS005G003082P07LogH0)) + ((2 : Rat) * ((q11EdgeS005G003082P07LogY * q11EdgeS005G003082P07LogP6) / ((1 : Rat) - (q11EdgeS005G003082P07LogY ^ 2))))) + ((q11EdgeS005G003082P07LogUp - q11EdgeS005G003082P07LogDown) / q11EdgeS005G003082P07LogDown)) + ((q11EdgeS005G003082P07LogK : Rat) * L2.hi))) = N3.frac (312133112264) 1099511627776 := root129_rup_cert (312133112264 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G003082P07LogPositive.lo = N3.frac (312133112223) (1099511627776) := by simp only [q11EdgeS005G003082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G003082P07LogPositive.hi = N3.frac (39016639033) (137438953472) := by simp only [q11EdgeS005G003082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (312133112223 : Int) * 1099511627776 = (312133112223 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G003082P07LogY * q11EdgeS005G003082P07LogH0)) - ((2 : Rat) * ((q11EdgeS005G003082P07LogY * q11EdgeS005G003082P07LogP6) / ((1 : Rat) - (q11EdgeS005G003082P07LogY ^ 2))))) + ((q11EdgeS005G003082P07LogK : Rat) * L2.lo))) = q11EdgeS005G003082P07LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (312133112264 : Int) * 137438953472 = (39016639033 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G003082P07LogY * q11EdgeS005G003082P07LogH0)) + ((2 : Rat) * ((q11EdgeS005G003082P07LogY * q11EdgeS005G003082P07LogP6) / ((1 : Rat) - (q11EdgeS005G003082P07LogY ^ 2))))) + ((q11EdgeS005G003082P07LogUp - q11EdgeS005G003082P07LogDown) / q11EdgeS005G003082P07LogDown)) + ((q11EdgeS005G003082P07LogK : Rat) * L2.hi))) = q11EdgeS005G003082P07LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G003082P07LogValue : QI := ⟨((312133112223 : Rat) / 1099511627776), ((39016639033 : Rat) / 137438953472)⟩
theorem q11EdgeS005G003082P07LogValue_exact : logI q11EdgeS005G003082P07LogArgument = q11EdgeS005G003082P07LogValue := by
  refine q11LogI082_exact q11EdgeS005G003082P07LogArgument q11EdgeS005G003082P07LogK q11EdgeS005G003082P07LogPositive q11EdgeS005G003082P07LogValue q11EdgeS005G003082P07LogK_exact q11EdgeS005G003082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G003082P07LogArgument = N3.frac (1396463145962735422687333071249579690524009) (1051333442734530978139518018595540312890625) := by simp only [q11EdgeS005G003082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1051333442734530978139518018595540312890625 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1051333442734530978139518018595540312890625 < (1396463145962735422687333071249579690524009 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G003082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G003082P07LogPositive.lo = N3.frac (312133112223) (1099511627776) := by simp only [q11EdgeS005G003082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G003082P07LogPositive.hi = N3.frac (39016639033) (137438953472) := by simp only [q11EdgeS005G003082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G003082P07LogValue.lo = N3.frac (312133112223) (1099511627776) := by simp only [q11EdgeS005G003082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G003082P07LogValue.hi = N3.frac (39016639033) (137438953472) := by simp only [q11EdgeS005G003082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (312133112223 : Int) * 1099511627776 = (312133112223 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G003082P07LogPositive.lo = q11EdgeS005G003082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (39016639033 : Int) * 137438953472 = (39016639033 : Int) * 137438953472 := by decide +kernel
  have hBridge20 : q11EdgeS005G003082P07LogPositive.hi = q11EdgeS005G003082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G003082P07AtanMagnitude : Rat := ((290354388325195754003 : Rat) / 1145494423881250000000)
def q11EdgeS005G003082P07AtanReduced : Rat := ((290354388325195754003 : Rat) / 1145494423881250000000)
def q11EdgeS005G003082P07AtanRatio : Rat := ((936654671737236236 : Rat) / 286607769638246809059)
def q11EdgeS005G003082P07AtanDown : Rat := ((3593282569 : Rat) / 1099511627776)
def q11EdgeS005G003082P07AtanUp : Rat := ((1796641285 : Rat) / 549755813888)
def q11EdgeS005G003082P07AtanIndex : Nat := 1
theorem q11EdgeS005G003082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G003082P07AtanArgument = q11EdgeS005G003082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS005G003082P07AtanArgument = N3.frac (290354388325195754003) (1145494423881250000000) := by simp only [q11EdgeS005G003082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1145494423881250000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 1145494423881250000000 ≤ (290354388325195754003 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G003082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G003082P07AtanMagnitude = N3.frac (290354388325195754003) (1145494423881250000000) := by simp only [q11EdgeS005G003082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1145494423881250000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1145494423881250000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (290354388325195754003 : Int) * 1145494423881250000000 = (290354388325195754003 : Int) * 1145494423881250000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G003082P07AtanArgument = q11EdgeS005G003082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G003082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS005G003082P07AtanMagnitude = q11EdgeS005G003082P07AtanReduced := by
  have hBridge1 : q11EdgeS005G003082P07AtanMagnitude = N3.frac (290354388325195754003) (1145494423881250000000) := by simp only [q11EdgeS005G003082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1145494423881250000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (290354388325195754003 : Int) * 1 ≤ (1 : Int) * 1145494423881250000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G003082P07AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G003082P07AtanReduced = N3.frac (290354388325195754003) (1145494423881250000000) := by simp only [q11EdgeS005G003082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1145494423881250000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1145494423881250000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (290354388325195754003 : Int) * 1145494423881250000000 = (290354388325195754003 : Int) * 1145494423881250000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G003082P07AtanMagnitude = q11EdgeS005G003082P07AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G003082P07AtanIndex_exact : atIdx q11EdgeS005G003082P07AtanReduced = q11EdgeS005G003082P07AtanIndex := by
  have hBridge1 : q11EdgeS005G003082P07AtanReduced = N3.frac (290354388325195754003) (1145494423881250000000) := by simp only [q11EdgeS005G003082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (1145494423881250000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 1145494423881250000000 ≤ (290354388325195754003 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G003082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (1145494423881250000000 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (290354388325195754003 : Int) * 8 < (3 : Int) * 1145494423881250000000 := by decide +kernel
  have hBridge25 : q11EdgeS005G003082P07AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G003082P07AtanIndex]
theorem q11EdgeS005G003082P07AtanRatio_exact : (q11EdgeS005G003082P07AtanReduced - (q11EdgeS005G003082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS005G003082P07AtanReduced * ((q11EdgeS005G003082P07AtanIndex : Rat) / 4)) = q11EdgeS005G003082P07AtanRatio := by
  have hBridge1 : q11EdgeS005G003082P07AtanReduced = N3.frac (290354388325195754003) (1145494423881250000000) := by simp only [q11EdgeS005G003082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G003082P07AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G003082P07AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G003082P07AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G003082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1145494423881250000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1145494423881250000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((290354388325195754003 : Int) * 4 - (1 : Int) * 1145494423881250000000) * (1145494423881250000000 : Int) = (3980782354883254003 : Int) * 1145494423881250000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G003082P07AtanReduced - ((q11EdgeS005G003082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (3980782354883254003) (1145494423881250000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1145494423881250000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4581977695525000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (290354388325195754003 : Int) * (1 : Int) * (4581977695525000000000 : Int) = (290354388325195754003 : Int) * 1145494423881250000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G003082P07AtanReduced * ((q11EdgeS005G003082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (290354388325195754003) (4581977695525000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (4581977695525000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4581977695525000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 4581977695525000000000 + (290354388325195754003 : Int) * 1) * (4581977695525000000000 : Int) = (4872332083850195754003 : Int) * 1 * 4581977695525000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G003082P07AtanReduced * ((q11EdgeS005G003082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (4872332083850195754003) (4581977695525000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1145494423881250000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (4581977695525000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (286607769638246809059 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4872332083850195754003 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (3980782354883254003 : Int) * 4581977695525000000000 * (286607769638246809059 : Int) = (936654671737236236 : Int) * 1145494423881250000000 * (4872332083850195754003 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G003082P07AtanReduced - ((q11EdgeS005G003082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G003082P07AtanReduced * ((q11EdgeS005G003082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (936654671737236236) (286607769638246809059) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G003082P07AtanRatio = N3.frac (936654671737236236) (286607769638246809059) := by simp only [q11EdgeS005G003082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (286607769638246809059 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (286607769638246809059 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (936654671737236236 : Int) * 286607769638246809059 = (936654671737236236 : Int) * 286607769638246809059 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G003082P07AtanReduced - ((q11EdgeS005G003082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G003082P07AtanReduced * ((q11EdgeS005G003082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G003082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G003082P07AtanDown_exact : rdn q11EdgeS005G003082P07AtanRatio = q11EdgeS005G003082P07AtanDown := by
  have hBridge1 : q11EdgeS005G003082P07AtanRatio = N3.frac (936654671737236236) (286607769638246809059) := by simp only [q11EdgeS005G003082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (286607769638246809059 : Nat) := by decide +kernel
  have hInt3 : (3593282569 : Int) * 286607769638246809059 ≤ (936654671737236236 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (936654671737236236 : Int) * 1099511627776 < ((3593282569 : Int)+1) * 286607769638246809059 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G003082P07AtanRatio) = N3.frac (3593282569) 1099511627776 := root129_rdn_cert (3593282569 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G003082P07AtanDown = N3.frac (3593282569) (1099511627776) := by simp only [q11EdgeS005G003082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (3593282569 : Int) * 1099511627776 = (3593282569 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G003082P07AtanRatio) = q11EdgeS005G003082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G003082P07AtanUp_exact : rup q11EdgeS005G003082P07AtanRatio = q11EdgeS005G003082P07AtanUp := by
  have hBridge1 : q11EdgeS005G003082P07AtanRatio = N3.frac (936654671737236236) (286607769638246809059) := by simp only [q11EdgeS005G003082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (286607769638246809059 : Nat) := by decide +kernel
  have hInt3 : ((3593282570 : Int)-1) * 286607769638246809059 < (936654671737236236 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (936654671737236236 : Int) * 1099511627776 ≤ (3593282570 : Int) * 286607769638246809059 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G003082P07AtanRatio) = N3.frac (3593282570) 1099511627776 := root129_rup_cert (3593282570 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G003082P07AtanUp = N3.frac (1796641285) (549755813888) := by simp only [q11EdgeS005G003082P07AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (3593282570 : Int) * 549755813888 = (1796641285 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G003082P07AtanRatio) = q11EdgeS005G003082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G003082P07AtanH0 : Rat := ((8947463973822036997006826001401929904126988915075862871609113641608147509656925324769491367758022814178845854481061987441813 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G003082P07AtanH1 : Rat := ((2467049217225731706410319482425955506203957969518588371894481218990906536217806975987174982309395707 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G003082P07AtanH2 : Rat := ((1224415675100764630037195955375048545691431019726506284412517458612228363893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G003082P07AtanH3 : Rat := ((144687460193021373152792270679727488827283669270175 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G003082P07AtanH4 : Rat := ((13298067810644334808610087 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G003082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G003082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G003082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G003082P07AtanP1 : Rat := ((12911679620679239761 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G003082P07AtanP2 : Rat := ((166711470627063596758856108292923337121 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G003082P07AtanP3 : Rat := ((2152525097828922722179905665552537039757880539517390468081 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G003082P07AtanP4 : Rat := ((27792714438638288391521029044138177058809407088310085417832051566103016568641 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G003082P07AtanP5 : Rat := ((358850624620723645489326571683132799388595436802818254745096733101939229693743819471882752934801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G003082P07AtanP6 : Rat := ((4633364296783413335618723867734793772220276652179916928975870659200384755429252906389770359231074047779076279822561 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G003082P07AtanH6_exact : hsum (-q11EdgeS005G003082P07AtanDown ^ 2) 6 0 = q11EdgeS005G003082P07AtanH6 := by
  have hBridge1 : q11EdgeS005G003082P07AtanDown = N3.frac (3593282569) (1099511627776) := by simp only [q11EdgeS005G003082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3593282569 : Int) * (3593282569 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12911679620679239761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G003082P07AtanDown * q11EdgeS005G003082P07AtanDown) = N3.frac (12911679620679239761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P07AtanDown ^ 2) = (q11EdgeS005G003082P07AtanDown * q11EdgeS005G003082P07AtanDown) := pow_two q11EdgeS005G003082P07AtanDown
  have hBridge8 : (q11EdgeS005G003082P07AtanDown ^ 2) = N3.frac (12911679620679239761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082P07AtanDown ^ 2)) = N3.frac (-12911679620679239761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12911679620679239761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082P07AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G003082P07AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G003082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G003082P07AtanH5_exact : hsum (-q11EdgeS005G003082P07AtanDown ^ 2) 5 1 = q11EdgeS005G003082P07AtanH5 := by
  have hBridge1 : q11EdgeS005G003082P07AtanDown = N3.frac (3593282569) (1099511627776) := by simp only [q11EdgeS005G003082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3593282569 : Int) * (3593282569 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12911679620679239761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G003082P07AtanDown * q11EdgeS005G003082P07AtanDown) = N3.frac (12911679620679239761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P07AtanDown ^ 2) = (q11EdgeS005G003082P07AtanDown * q11EdgeS005G003082P07AtanDown) := pow_two q11EdgeS005G003082P07AtanDown
  have hBridge8 : (q11EdgeS005G003082P07AtanDown ^ 2) = N3.frac (12911679620679239761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082P07AtanDown ^ 2)) = N3.frac (-12911679620679239761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12911679620679239761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082P07AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G003082P07AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G003082P07AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G003082P07AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-12911679620679239761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G003082P07AtanDown ^ 2)) * q11EdgeS005G003082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G003082P07AtanDown ^ 2)) * q11EdgeS005G003082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G003082P07AtanDown ^ 2)) * q11EdgeS005G003082P07AtanH6)) = q11EdgeS005G003082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G003082P07AtanDown ^ 2) 5 0 q11EdgeS005G003082P07AtanH6 q11EdgeS005G003082P07AtanH5 q11EdgeS005G003082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4fd0ae8fe2adea97 : q11EdgeS005G003082P07AtanH4 = N3.frac (13298067810644334808610087) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G003082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P07AtanH4_exact : hsum (-q11EdgeS005G003082P07AtanDown ^ 2) 4 2 = q11EdgeS005G003082P07AtanH4 := by
  have hBridge1 : q11EdgeS005G003082P07AtanDown = N3.frac (3593282569) (1099511627776) := by simp only [q11EdgeS005G003082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3593282569 : Int) * (3593282569 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12911679620679239761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G003082P07AtanDown * q11EdgeS005G003082P07AtanDown) = N3.frac (12911679620679239761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P07AtanDown ^ 2) = (q11EdgeS005G003082P07AtanDown * q11EdgeS005G003082P07AtanDown) := pow_two q11EdgeS005G003082P07AtanDown
  have hBridge8 : (q11EdgeS005G003082P07AtanDown ^ 2) = N3.frac (12911679620679239761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082P07AtanDown ^ 2)) = N3.frac (-12911679620679239761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12911679620679239761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082P07AtanH4 = N3.frac (13298067810644334808610087) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4fd0ae8fe2adea97
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G003082P07AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G003082P07AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-12911679620679239761 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-12911679620679239761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G003082P07AtanDown ^ 2)) * q11EdgeS005G003082P07AtanH5) = N3.frac (-12911679620679239761) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-12911679620679239761 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13298067810644334808610087 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G003082P07AtanDown ^ 2)) * q11EdgeS005G003082P07AtanH5)) = N3.frac (13298067810644334808610087) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13298067810644334808610087 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13298067810644334808610087 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G003082P07AtanDown ^ 2)) * q11EdgeS005G003082P07AtanH5)) = q11EdgeS005G003082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G003082P07AtanDown ^ 2) 4 1 q11EdgeS005G003082P07AtanH5 q11EdgeS005G003082P07AtanH4 q11EdgeS005G003082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_68cc1f449576b554 : q11EdgeS005G003082P07AtanH3 = N3.frac (144687460193021373152792270679727488827283669270175) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G003082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P07AtanH3_exact : hsum (-q11EdgeS005G003082P07AtanDown ^ 2) 3 3 = q11EdgeS005G003082P07AtanH3 := by
  have hBridge1 : q11EdgeS005G003082P07AtanDown = N3.frac (3593282569) (1099511627776) := by simp only [q11EdgeS005G003082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3593282569 : Int) * (3593282569 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12911679620679239761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G003082P07AtanDown * q11EdgeS005G003082P07AtanDown) = N3.frac (12911679620679239761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P07AtanDown ^ 2) = (q11EdgeS005G003082P07AtanDown * q11EdgeS005G003082P07AtanDown) := pow_two q11EdgeS005G003082P07AtanDown
  have hBridge8 : (q11EdgeS005G003082P07AtanDown ^ 2) = N3.frac (12911679620679239761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082P07AtanDown ^ 2)) = N3.frac (-12911679620679239761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12911679620679239761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082P07AtanH3 = N3.frac (144687460193021373152792270679727488827283669270175) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_68cc1f449576b554
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G003082P07AtanH4 = N3.frac (13298067810644334808610087) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4fd0ae8fe2adea97
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-12911679620679239761 : Int) * (13298067810644334808610087 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-171700391145107053218251312075731236236069207 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G003082P07AtanDown ^ 2)) * q11EdgeS005G003082P07AtanH4) = N3.frac (-171700391145107053218251312075731236236069207) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-171700391145107053218251312075731236236069207 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144687460193021373152792270679727488827283669270175 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G003082P07AtanDown ^ 2)) * q11EdgeS005G003082P07AtanH4)) = N3.frac (144687460193021373152792270679727488827283669270175) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144687460193021373152792270679727488827283669270175 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144687460193021373152792270679727488827283669270175 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G003082P07AtanDown ^ 2)) * q11EdgeS005G003082P07AtanH4)) = q11EdgeS005G003082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G003082P07AtanDown ^ 2) 3 2 q11EdgeS005G003082P07AtanH4 q11EdgeS005G003082P07AtanH3 q11EdgeS005G003082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_69e02473de2bddc2 : q11EdgeS005G003082P07AtanH2 = N3.frac (1224415675100764630037195955375048545691431019726506284412517458612228363893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G003082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P07AtanH2_exact : hsum (-q11EdgeS005G003082P07AtanDown ^ 2) 2 4 = q11EdgeS005G003082P07AtanH2 := by
  have hBridge1 : q11EdgeS005G003082P07AtanDown = N3.frac (3593282569) (1099511627776) := by simp only [q11EdgeS005G003082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3593282569 : Int) * (3593282569 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12911679620679239761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G003082P07AtanDown * q11EdgeS005G003082P07AtanDown) = N3.frac (12911679620679239761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P07AtanDown ^ 2) = (q11EdgeS005G003082P07AtanDown * q11EdgeS005G003082P07AtanDown) := pow_two q11EdgeS005G003082P07AtanDown
  have hBridge8 : (q11EdgeS005G003082P07AtanDown ^ 2) = N3.frac (12911679620679239761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082P07AtanDown ^ 2)) = N3.frac (-12911679620679239761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12911679620679239761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082P07AtanH2 = N3.frac (1224415675100764630037195955375048545691431019726506284412517458612228363893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_69e02473de2bddc2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G003082P07AtanH3 = N3.frac (144687460193021373152792270679727488827283669270175) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_68cc1f449576b554
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-12911679620679239761 : Int) * (144687460193021373152792270679727488827283669270175 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1868158131142072805842527958797155403064161659530713151127776711428175 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G003082P07AtanDown ^ 2)) * q11EdgeS005G003082P07AtanH3) = N3.frac (-1868158131142072805842527958797155403064161659530713151127776711428175) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1868158131142072805842527958797155403064161659530713151127776711428175 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224415675100764630037195955375048545691431019726506284412517458612228363893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G003082P07AtanDown ^ 2)) * q11EdgeS005G003082P07AtanH3)) = N3.frac (1224415675100764630037195955375048545691431019726506284412517458612228363893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224415675100764630037195955375048545691431019726506284412517458612228363893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224415675100764630037195955375048545691431019726506284412517458612228363893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G003082P07AtanDown ^ 2)) * q11EdgeS005G003082P07AtanH3)) = q11EdgeS005G003082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G003082P07AtanDown ^ 2) 2 3 q11EdgeS005G003082P07AtanH3 q11EdgeS005G003082P07AtanH2 q11EdgeS005G003082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a5ad4e6e894924b4 : q11EdgeS005G003082P07AtanH1 = N3.frac (2467049217225731706410319482425955506203957969518588371894481218990906536217806975987174982309395707) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G003082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P07AtanH1_exact : hsum (-q11EdgeS005G003082P07AtanDown ^ 2) 1 5 = q11EdgeS005G003082P07AtanH1 := by
  have hBridge1 : q11EdgeS005G003082P07AtanDown = N3.frac (3593282569) (1099511627776) := by simp only [q11EdgeS005G003082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3593282569 : Int) * (3593282569 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12911679620679239761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G003082P07AtanDown * q11EdgeS005G003082P07AtanDown) = N3.frac (12911679620679239761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P07AtanDown ^ 2) = (q11EdgeS005G003082P07AtanDown * q11EdgeS005G003082P07AtanDown) := pow_two q11EdgeS005G003082P07AtanDown
  have hBridge8 : (q11EdgeS005G003082P07AtanDown ^ 2) = N3.frac (12911679620679239761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082P07AtanDown ^ 2)) = N3.frac (-12911679620679239761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12911679620679239761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082P07AtanH1 = N3.frac (2467049217225731706410319482425955506203957969518588371894481218990906536217806975987174982309395707) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a5ad4e6e894924b4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G003082P07AtanH2 = N3.frac (1224415675100764630037195955375048545691431019726506284412517458612228363893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_69e02473de2bddc2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-12911679620679239761 : Int) * (1224415675100764630037195955375048545691431019726506284412517458612228363893 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-15809262919438755930588199877186162165753803345577394351838043757247058832859289346228102349573 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G003082P07AtanDown ^ 2)) * q11EdgeS005G003082P07AtanH2) = N3.frac (-15809262919438755930588199877186162165753803345577394351838043757247058832859289346228102349573) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-15809262919438755930588199877186162165753803345577394351838043757247058832859289346228102349573 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2467049217225731706410319482425955506203957969518588371894481218990906536217806975987174982309395707 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G003082P07AtanDown ^ 2)) * q11EdgeS005G003082P07AtanH2)) = N3.frac (2467049217225731706410319482425955506203957969518588371894481218990906536217806975987174982309395707) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2467049217225731706410319482425955506203957969518588371894481218990906536217806975987174982309395707 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2467049217225731706410319482425955506203957969518588371894481218990906536217806975987174982309395707 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G003082P07AtanDown ^ 2)) * q11EdgeS005G003082P07AtanH2)) = q11EdgeS005G003082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G003082P07AtanDown ^ 2) 1 4 q11EdgeS005G003082P07AtanH2 q11EdgeS005G003082P07AtanH1 q11EdgeS005G003082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_53c3845e708cfd79 : q11EdgeS005G003082P07AtanH0 = N3.frac (8947463973822036997006826001401929904126988915075862871609113641608147509656925324769491367758022814178845854481061987441813) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G003082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P07AtanH0_exact : hsum (-q11EdgeS005G003082P07AtanDown ^ 2) 0 6 = q11EdgeS005G003082P07AtanH0 := by
  have hBridge1 : q11EdgeS005G003082P07AtanDown = N3.frac (3593282569) (1099511627776) := by simp only [q11EdgeS005G003082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3593282569 : Int) * (3593282569 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12911679620679239761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G003082P07AtanDown * q11EdgeS005G003082P07AtanDown) = N3.frac (12911679620679239761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P07AtanDown ^ 2) = (q11EdgeS005G003082P07AtanDown * q11EdgeS005G003082P07AtanDown) := pow_two q11EdgeS005G003082P07AtanDown
  have hBridge8 : (q11EdgeS005G003082P07AtanDown ^ 2) = N3.frac (12911679620679239761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082P07AtanDown ^ 2)) = N3.frac (-12911679620679239761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12911679620679239761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082P07AtanH0 = N3.frac (8947463973822036997006826001401929904126988915075862871609113641608147509656925324769491367758022814178845854481061987441813) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_53c3845e708cfd79
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G003082P07AtanH1 = N3.frac (2467049217225731706410319482425955506203957969518588371894481218990906536217806975987174982309395707) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a5ad4e6e894924b4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-12911679620679239761 : Int) * (2467049217225731706410319482425955506203957969518588371894481218990906536217806975987174982309395707 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-31853749101266150933929588506240425441657077396600349121028805196500631429414622229781357654771746558636404508077106027 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G003082P07AtanDown ^ 2)) * q11EdgeS005G003082P07AtanH1) = N3.frac (-31853749101266150933929588506240425441657077396600349121028805196500631429414622229781357654771746558636404508077106027) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-31853749101266150933929588506240425441657077396600349121028805196500631429414622229781357654771746558636404508077106027 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947463973822036997006826001401929904126988915075862871609113641608147509656925324769491367758022814178845854481061987441813 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G003082P07AtanDown ^ 2)) * q11EdgeS005G003082P07AtanH1)) = N3.frac (8947463973822036997006826001401929904126988915075862871609113641608147509656925324769491367758022814178845854481061987441813) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947463973822036997006826001401929904126988915075862871609113641608147509656925324769491367758022814178845854481061987441813 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947463973822036997006826001401929904126988915075862871609113641608147509656925324769491367758022814178845854481061987441813 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G003082P07AtanDown ^ 2)) * q11EdgeS005G003082P07AtanH1)) = q11EdgeS005G003082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G003082P07AtanDown ^ 2) 0 5 q11EdgeS005G003082P07AtanH1 q11EdgeS005G003082P07AtanH0 q11EdgeS005G003082P07AtanH1_exact hBridge33
theorem q11EdgeS005G003082P07AtanP0_exact : (q11EdgeS005G003082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G003082P07AtanP0 := by
  have hBridge1 : q11EdgeS005G003082P07AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G003082P07AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G003082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1b18dbdfb75d16c2 : q11EdgeS005G003082P07AtanP1 = N3.frac (12911679620679239761) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G003082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P07AtanP1_exact : (q11EdgeS005G003082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G003082P07AtanP1 := by
  have hBridge1 : q11EdgeS005G003082P07AtanP1 = N3.frac (12911679620679239761) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1b18dbdfb75d16c2
  have hBridge2 : q11EdgeS005G003082P07AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G003082P07AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082P07AtanDown = N3.frac (3593282569) (1099511627776) := by simp only [q11EdgeS005G003082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3593282569 : Int) * (3593282569 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12911679620679239761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G003082P07AtanDown * q11EdgeS005G003082P07AtanDown) = N3.frac (12911679620679239761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P07AtanDown ^ 2) = (q11EdgeS005G003082P07AtanDown * q11EdgeS005G003082P07AtanDown) := pow_two q11EdgeS005G003082P07AtanDown
  have hBridge10 : (q11EdgeS005G003082P07AtanDown ^ 2) = N3.frac (12911679620679239761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (12911679620679239761 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12911679620679239761 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G003082P07AtanP0 * (q11EdgeS005G003082P07AtanDown ^ 2)) = N3.frac (12911679620679239761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12911679620679239761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (12911679620679239761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G003082P07AtanP0 * (q11EdgeS005G003082P07AtanDown ^ 2)) = q11EdgeS005G003082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P07AtanDown ^ 2) 0 q11EdgeS005G003082P07AtanP0 q11EdgeS005G003082P07AtanP1 q11EdgeS005G003082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_549735450be05935 : q11EdgeS005G003082P07AtanP2 = N3.frac (166711470627063596758856108292923337121) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G003082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P07AtanP2_exact : (q11EdgeS005G003082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G003082P07AtanP2 := by
  have hBridge1 : q11EdgeS005G003082P07AtanP2 = N3.frac (166711470627063596758856108292923337121) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_549735450be05935
  have hBridge2 : q11EdgeS005G003082P07AtanP1 = N3.frac (12911679620679239761) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1b18dbdfb75d16c2
  have hBridge3 : q11EdgeS005G003082P07AtanDown = N3.frac (3593282569) (1099511627776) := by simp only [q11EdgeS005G003082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3593282569 : Int) * (3593282569 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12911679620679239761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G003082P07AtanDown * q11EdgeS005G003082P07AtanDown) = N3.frac (12911679620679239761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P07AtanDown ^ 2) = (q11EdgeS005G003082P07AtanDown * q11EdgeS005G003082P07AtanDown) := pow_two q11EdgeS005G003082P07AtanDown
  have hBridge10 : (q11EdgeS005G003082P07AtanDown ^ 2) = N3.frac (12911679620679239761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12911679620679239761 : Int) * (12911679620679239761 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (166711470627063596758856108292923337121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G003082P07AtanP1 * (q11EdgeS005G003082P07AtanDown ^ 2)) = N3.frac (166711470627063596758856108292923337121) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (166711470627063596758856108292923337121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (166711470627063596758856108292923337121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G003082P07AtanP1 * (q11EdgeS005G003082P07AtanDown ^ 2)) = q11EdgeS005G003082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P07AtanDown ^ 2) 1 q11EdgeS005G003082P07AtanP1 q11EdgeS005G003082P07AtanP2 q11EdgeS005G003082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d6176b0ab3a9c190 : q11EdgeS005G003082P07AtanP3 = N3.frac (2152525097828922722179905665552537039757880539517390468081) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G003082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P07AtanP3_exact : (q11EdgeS005G003082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G003082P07AtanP3 := by
  have hBridge1 : q11EdgeS005G003082P07AtanP3 = N3.frac (2152525097828922722179905665552537039757880539517390468081) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d6176b0ab3a9c190
  have hBridge2 : q11EdgeS005G003082P07AtanP2 = N3.frac (166711470627063596758856108292923337121) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_549735450be05935
  have hBridge3 : q11EdgeS005G003082P07AtanDown = N3.frac (3593282569) (1099511627776) := by simp only [q11EdgeS005G003082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3593282569 : Int) * (3593282569 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12911679620679239761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G003082P07AtanDown * q11EdgeS005G003082P07AtanDown) = N3.frac (12911679620679239761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P07AtanDown ^ 2) = (q11EdgeS005G003082P07AtanDown * q11EdgeS005G003082P07AtanDown) := pow_two q11EdgeS005G003082P07AtanDown
  have hBridge10 : (q11EdgeS005G003082P07AtanDown ^ 2) = N3.frac (12911679620679239761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (166711470627063596758856108292923337121 : Int) * (12911679620679239761 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2152525097828922722179905665552537039757880539517390468081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G003082P07AtanP2 * (q11EdgeS005G003082P07AtanDown ^ 2)) = N3.frac (2152525097828922722179905665552537039757880539517390468081) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2152525097828922722179905665552537039757880539517390468081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2152525097828922722179905665552537039757880539517390468081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G003082P07AtanP2 * (q11EdgeS005G003082P07AtanDown ^ 2)) = q11EdgeS005G003082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P07AtanDown ^ 2) 2 q11EdgeS005G003082P07AtanP2 q11EdgeS005G003082P07AtanP3 q11EdgeS005G003082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d88d0bd88795e20e : q11EdgeS005G003082P07AtanP4 = N3.frac (27792714438638288391521029044138177058809407088310085417832051566103016568641) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G003082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P07AtanP4_exact : (q11EdgeS005G003082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G003082P07AtanP4 := by
  have hBridge1 : q11EdgeS005G003082P07AtanP4 = N3.frac (27792714438638288391521029044138177058809407088310085417832051566103016568641) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d88d0bd88795e20e
  have hBridge2 : q11EdgeS005G003082P07AtanP3 = N3.frac (2152525097828922722179905665552537039757880539517390468081) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d6176b0ab3a9c190
  have hBridge3 : q11EdgeS005G003082P07AtanDown = N3.frac (3593282569) (1099511627776) := by simp only [q11EdgeS005G003082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3593282569 : Int) * (3593282569 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12911679620679239761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G003082P07AtanDown * q11EdgeS005G003082P07AtanDown) = N3.frac (12911679620679239761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P07AtanDown ^ 2) = (q11EdgeS005G003082P07AtanDown * q11EdgeS005G003082P07AtanDown) := pow_two q11EdgeS005G003082P07AtanDown
  have hBridge10 : (q11EdgeS005G003082P07AtanDown ^ 2) = N3.frac (12911679620679239761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2152525097828922722179905665552537039757880539517390468081 : Int) * (12911679620679239761 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (27792714438638288391521029044138177058809407088310085417832051566103016568641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G003082P07AtanP3 * (q11EdgeS005G003082P07AtanDown ^ 2)) = N3.frac (27792714438638288391521029044138177058809407088310085417832051566103016568641) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (27792714438638288391521029044138177058809407088310085417832051566103016568641 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (27792714438638288391521029044138177058809407088310085417832051566103016568641 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G003082P07AtanP3 * (q11EdgeS005G003082P07AtanDown ^ 2)) = q11EdgeS005G003082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P07AtanDown ^ 2) 3 q11EdgeS005G003082P07AtanP3 q11EdgeS005G003082P07AtanP4 q11EdgeS005G003082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e1219585416cdc98 : q11EdgeS005G003082P07AtanP5 = N3.frac (358850624620723645489326571683132799388595436802818254745096733101939229693743819471882752934801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G003082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P07AtanP5_exact : (q11EdgeS005G003082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G003082P07AtanP5 := by
  have hBridge1 : q11EdgeS005G003082P07AtanP5 = N3.frac (358850624620723645489326571683132799388595436802818254745096733101939229693743819471882752934801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e1219585416cdc98
  have hBridge2 : q11EdgeS005G003082P07AtanP4 = N3.frac (27792714438638288391521029044138177058809407088310085417832051566103016568641) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d88d0bd88795e20e
  have hBridge3 : q11EdgeS005G003082P07AtanDown = N3.frac (3593282569) (1099511627776) := by simp only [q11EdgeS005G003082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3593282569 : Int) * (3593282569 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12911679620679239761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G003082P07AtanDown * q11EdgeS005G003082P07AtanDown) = N3.frac (12911679620679239761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P07AtanDown ^ 2) = (q11EdgeS005G003082P07AtanDown * q11EdgeS005G003082P07AtanDown) := pow_two q11EdgeS005G003082P07AtanDown
  have hBridge10 : (q11EdgeS005G003082P07AtanDown ^ 2) = N3.frac (12911679620679239761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (27792714438638288391521029044138177058809407088310085417832051566103016568641 : Int) * (12911679620679239761 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (358850624620723645489326571683132799388595436802818254745096733101939229693743819471882752934801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G003082P07AtanP4 * (q11EdgeS005G003082P07AtanDown ^ 2)) = N3.frac (358850624620723645489326571683132799388595436802818254745096733101939229693743819471882752934801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (358850624620723645489326571683132799388595436802818254745096733101939229693743819471882752934801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (358850624620723645489326571683132799388595436802818254745096733101939229693743819471882752934801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G003082P07AtanP4 * (q11EdgeS005G003082P07AtanDown ^ 2)) = q11EdgeS005G003082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P07AtanDown ^ 2) 4 q11EdgeS005G003082P07AtanP4 q11EdgeS005G003082P07AtanP5 q11EdgeS005G003082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b06decae38f65712 : q11EdgeS005G003082P07AtanP6 = N3.frac (4633364296783413335618723867734793772220276652179916928975870659200384755429252906389770359231074047779076279822561) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G003082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P07AtanP6_exact : (q11EdgeS005G003082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G003082P07AtanP6 := by
  have hBridge1 : q11EdgeS005G003082P07AtanP6 = N3.frac (4633364296783413335618723867734793772220276652179916928975870659200384755429252906389770359231074047779076279822561) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b06decae38f65712
  have hBridge2 : q11EdgeS005G003082P07AtanP5 = N3.frac (358850624620723645489326571683132799388595436802818254745096733101939229693743819471882752934801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e1219585416cdc98
  have hBridge3 : q11EdgeS005G003082P07AtanDown = N3.frac (3593282569) (1099511627776) := by simp only [q11EdgeS005G003082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3593282569 : Int) * (3593282569 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12911679620679239761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G003082P07AtanDown * q11EdgeS005G003082P07AtanDown) = N3.frac (12911679620679239761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P07AtanDown ^ 2) = (q11EdgeS005G003082P07AtanDown * q11EdgeS005G003082P07AtanDown) := pow_two q11EdgeS005G003082P07AtanDown
  have hBridge10 : (q11EdgeS005G003082P07AtanDown ^ 2) = N3.frac (12911679620679239761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (358850624620723645489326571683132799388595436802818254745096733101939229693743819471882752934801 : Int) * (12911679620679239761 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (4633364296783413335618723867734793772220276652179916928975870659200384755429252906389770359231074047779076279822561 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G003082P07AtanP5 * (q11EdgeS005G003082P07AtanDown ^ 2)) = N3.frac (4633364296783413335618723867734793772220276652179916928975870659200384755429252906389770359231074047779076279822561) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4633364296783413335618723867734793772220276652179916928975870659200384755429252906389770359231074047779076279822561 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (4633364296783413335618723867734793772220276652179916928975870659200384755429252906389770359231074047779076279822561 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G003082P07AtanP5 * (q11EdgeS005G003082P07AtanDown ^ 2)) = q11EdgeS005G003082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P07AtanDown ^ 2) 5 q11EdgeS005G003082P07AtanP5 q11EdgeS005G003082P07AtanP6 q11EdgeS005G003082P07AtanP5_exact hBridge19
def q11EdgeS005G003082P07AtanSeries : QI := ⟨((505282590038676240298942351734100894839446209005869249115055317142001398109843504123237954881422716661222637837348699955687181326092949454071444503143956988751 : Rat) / (45045 * 2 ^ 520)), ((505282590179295403747926221796800319536522154606931754739015355605569468470470239993848903298676736818114690107930979115374486208688301016302295194505675685041 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G003082P07AtanShifted : QI := ⟨((3660394949277211378099301120055161648017647758603225546270213191967066568926017266525409654060490342553992348366320373239035664673674287967129014739860720105021547480024378399 : Rat) / (4295825958251953125 * 2 ^ 520)), ((3660394949290621866586373938874520734942051489672378746714993708740149613219115748885259940650437226425524097260456563614233992427621031628295492958016481339002431755877848033 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G003082P07AtanPositive : QI := ⟨((3660394949277211378099301120055161648017647758603225546270213191967066568926017266525409654060490342553992348366320373239035664673674287967129014739860720105021547480024378399 : Rat) / (4295825958251953125 * 2 ^ 520)), ((3660394949290621866586373938874520734942051489672378746714993708740149613219115748885259940650437226425524097260456563614233992427621031628295492958016481339002431755877848033 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G003082P07AtanValue : QI := ⟨((272950158441 : Rat) / 1099511627776), ((272950158443 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_f55bb74fc4d86c6a : q11EdgeS005G003082P07AtanSeries.lo = N3.frac (505282590038676240298942351734100894839446209005869249115055317142001398109843504123237954881422716661222637837348699955687181326092949454071444503143956988751) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G003082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_650ddf2914036b48 : q11EdgeS005G003082P07AtanSeries.hi = N3.frac (505282590179295403747926221796800319536522154606931754739015355605569468470470239993848903298676736818114690107930979115374486208688301016302295194505675685041) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G003082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P07AtanSeries_exact : atser q11EdgeS005G003082P07AtanRatio = q11EdgeS005G003082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G003082P07AtanRatio q11EdgeS005G003082P07AtanDown q11EdgeS005G003082P07AtanUp q11EdgeS005G003082P07AtanH0 q11EdgeS005G003082P07AtanP6 q11EdgeS005G003082P07AtanSeries
    q11EdgeS005G003082P07AtanDown_exact q11EdgeS005G003082P07AtanUp_exact q11EdgeS005G003082P07AtanH0_exact q11EdgeS005G003082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G003082P07AtanDown = N3.frac (3593282569) (1099511627776) := by simp only [q11EdgeS005G003082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G003082P07AtanUp = N3.frac (1796641285) (549755813888) := by simp only [q11EdgeS005G003082P07AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G003082P07AtanH0 = N3.frac (8947463973822036997006826001401929904126988915075862871609113641608147509656925324769491367758022814178845854481061987441813) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_53c3845e708cfd79
  have hBridge7 : q11EdgeS005G003082P07AtanP6 = N3.frac (4633364296783413335618723867734793772220276652179916928975870659200384755429252906389770359231074047779076279822561) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b06decae38f65712
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (3593282569 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G003082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (3593282569 : Int) * (8947463973822036997006826001401929904126988915075862871609113641608147509656925324769491367758022814178845854481061987441813 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (32150766333890197849417733044853524287459350430998319369187313029930669574830988939628877274760871988093172857444710580083163554657597 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G003082P07AtanDown * q11EdgeS005G003082P07AtanH0) = N3.frac (32150766333890197849417733044853524287459350430998319369187313029930669574830988939628877274760871988093172857444710580083163554657597) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (3593282569 : Int) * (4633364296783413335618723867734793772220276652179916928975870659200384755429252906389770359231074047779076279822561 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (16648987163458781907200907303955695976528876522635771352757007061303282019777262581222950551737886619032827959207774854239209 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G003082P07AtanDown * q11EdgeS005G003082P07AtanP6) = N3.frac (16648987163458781907200907303955695976528876522635771352757007061303282019777262581222950551737886619032827959207774854239209) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (16648987163458781907200907303955695976528876522635771352757007061303282019777262581222950551737886619032827959207774854239209 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (16648987163458781907200907303955695976528876522635771352757007061303282019777262581222950551737886619032827959207774854239209 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G003082P07AtanDown * q11EdgeS005G003082P07AtanP6) / (13 : Rat)) = N3.frac (16648987163458781907200907303955695976528876522635771352757007061303282019777262581222950551737886619032827959207774854239209) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((32150766333890197849417733044853524287459350430998319369187313029930669574830988939628877274760871988093172857444710580083163554657597 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (16648987163458781907200907303955695976528876522635771352757007061303282019777262581222950551737886619032827959207774854239209 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (505282590038676240298942351734100894839446209005869249115055317142001398109843504123237954881422716661222637837348699955687181326092949454071444503143956988751 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G003082P07AtanDown * q11EdgeS005G003082P07AtanH0) - ((q11EdgeS005G003082P07AtanDown * q11EdgeS005G003082P07AtanP6) / (13 : Rat))) = N3.frac (505282590038676240298942351734100894839446209005869249115055317142001398109843504123237954881422716661222637837348699955687181326092949454071444503143956988751) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((32150766333890197849417733044853524287459350430998319369187313029930669574830988939628877274760871988093172857444710580083163554657597 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (16648987163458781907200907303955695976528876522635771352757007061303282019777262581222950551737886619032827959207774854239209 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (505282590038676240298942351734216272320488978364486151402671730115118743224145370018712560940357548405619694267036575003010724880362846951828754382883834707121 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G003082P07AtanDown * q11EdgeS005G003082P07AtanH0) + ((q11EdgeS005G003082P07AtanDown * q11EdgeS005G003082P07AtanP6) / (13 : Rat))) = N3.frac (505282590038676240298942351734216272320488978364486151402671730115118743224145370018712560940357548405619694267036575003010724880362846951828754382883834707121) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1796641285 : Int) * 1099511627776 - (3593282569 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G003082P07AtanUp - q11EdgeS005G003082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((505282590038676240298942351734216272320488978364486151402671730115118743224145370018712560940357548405619694267036575003010724880362846951828754382883834707121 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (505282590179295403747926221796800319536522154606931754739015355605569468470470239993848903298676736818114690107930979115374486208688301016302295194505675685041 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G003082P07AtanDown * q11EdgeS005G003082P07AtanH0) + ((q11EdgeS005G003082P07AtanDown * q11EdgeS005G003082P07AtanP6) / (13 : Rat))) + (q11EdgeS005G003082P07AtanUp - q11EdgeS005G003082P07AtanDown)) = N3.frac (505282590179295403747926221796800319536522154606931754739015355605569468470470239993848903298676736818114690107930979115374486208688301016302295194505675685041) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G003082P07AtanSeries.lo = N3.frac (505282590038676240298942351734100894839446209005869249115055317142001398109843504123237954881422716661222637837348699955687181326092949454071444503143956988751) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f55bb74fc4d86c6a
  have hBridge52 : q11EdgeS005G003082P07AtanSeries.hi = N3.frac (505282590179295403747926221796800319536522154606931754739015355605569468470470239993848903298676736818114690107930979115374486208688301016302295194505675685041) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_650ddf2914036b48
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (505282590038676240298942351734100894839446209005869249115055317142001398109843504123237954881422716661222637837348699955687181326092949454071444503143956988751 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (505282590038676240298942351734100894839446209005869249115055317142001398109843504123237954881422716661222637837348699955687181326092949454071444503143956988751 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G003082P07AtanDown * q11EdgeS005G003082P07AtanH0) - ((q11EdgeS005G003082P07AtanDown * q11EdgeS005G003082P07AtanP6) / (13 : Rat))) = q11EdgeS005G003082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (505282590179295403747926221796800319536522154606931754739015355605569468470470239993848903298676736818114690107930979115374486208688301016302295194505675685041 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (505282590179295403747926221796800319536522154606931754739015355605569468470470239993848903298676736818114690107930979115374486208688301016302295194505675685041 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G003082P07AtanDown * q11EdgeS005G003082P07AtanH0) + ((q11EdgeS005G003082P07AtanDown * q11EdgeS005G003082P07AtanP6) / (13 : Rat))) + (q11EdgeS005G003082P07AtanUp - q11EdgeS005G003082P07AtanDown)) = q11EdgeS005G003082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ad6c6d261328aed5 : q11EdgeS005G003082P07AtanShifted.lo = N3.frac (3660394949277211378099301120055161648017647758603225546270213191967066568926017266525409654060490342553992348366320373239035664673674287967129014739860720105021547480024378399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G003082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d7154d6d45fba63d : q11EdgeS005G003082P07AtanShifted.hi = N3.frac (3660394949290621866586373938874520734942051489672378746714993708740149613219115748885259940650437226425524097260456563614233992427621031628295492958016481339002431755877848033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G003082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P07AtanShifted_exact : atanS q11EdgeS005G003082P07AtanReduced = q11EdgeS005G003082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G003082P07AtanReduced q11EdgeS005G003082P07AtanRatio q11EdgeS005G003082P07AtanIndex q11EdgeS005G003082P07AtanSeries q11EdgeS005G003082P07AtanShifted
    q11EdgeS005G003082P07AtanIndex_exact q11EdgeS005G003082P07AtanRatio_exact q11EdgeS005G003082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G003082P07AtanSeries.lo = N3.frac (505282590038676240298942351734100894839446209005869249115055317142001398109843504123237954881422716661222637837348699955687181326092949454071444503143956988751) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f55bb74fc4d86c6a
  have hBridge9 : q11EdgeS005G003082P07AtanSeries.hi = N3.frac (505282590179295403747926221796800319536522154606931754739015355605569468470470239993848903298676736818114690107930979115374486208688301016302295194505675685041) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_650ddf2914036b48
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (505282590038676240298942351734100894839446209005869249115055317142001398109843504123237954881422716661222637837348699955687181326092949454071444503143956988751 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3660394949277211378099301120055161648017647758603225546270213191967066568926017266525409654060490342553992348366320373239035664673674287967129014739860720105021547480024378399 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G003082P07AtanSeries.lo) = N3.frac (3660394949277211378099301120055161648017647758603225546270213191967066568926017266525409654060490342553992348366320373239035664673674287967129014739860720105021547480024378399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (505282590179295403747926221796800319536522154606931754739015355605569468470470239993848903298676736818114690107930979115374486208688301016302295194505675685041 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3660394949290621866586373938874520734942051489672378746714993708740149613219115748885259940650437226425524097260456563614233992427621031628295492958016481339002431755877848033 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G003082P07AtanSeries.hi) = N3.frac (3660394949290621866586373938874520734942051489672378746714993708740149613219115748885259940650437226425524097260456563614233992427621031628295492958016481339002431755877848033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G003082P07AtanShifted.lo = N3.frac (3660394949277211378099301120055161648017647758603225546270213191967066568926017266525409654060490342553992348366320373239035664673674287967129014739860720105021547480024378399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ad6c6d261328aed5
  have hBridge21 : q11EdgeS005G003082P07AtanShifted.hi = N3.frac (3660394949290621866586373938874520734942051489672378746714993708740149613219115748885259940650437226425524097260456563614233992427621031628295492958016481339002431755877848033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d7154d6d45fba63d
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (3660394949277211378099301120055161648017647758603225546270213191967066568926017266525409654060490342553992348366320373239035664673674287967129014739860720105021547480024378399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3660394949277211378099301120055161648017647758603225546270213191967066568926017266525409654060490342553992348366320373239035664673674287967129014739860720105021547480024378399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G003082P07AtanSeries.lo) = q11EdgeS005G003082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (3660394949290621866586373938874520734942051489672378746714993708740149613219115748885259940650437226425524097260456563614233992427621031628295492958016481339002431755877848033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3660394949290621866586373938874520734942051489672378746714993708740149613219115748885259940650437226425524097260456563614233992427621031628295492958016481339002431755877848033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G003082P07AtanSeries.hi) = q11EdgeS005G003082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G003082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_6d75468d52902e73 : q11EdgeS005G003082P07AtanPositive.lo = N3.frac (3660394949277211378099301120055161648017647758603225546270213191967066568926017266525409654060490342553992348366320373239035664673674287967129014739860720105021547480024378399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G003082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8354e652813496fe : q11EdgeS005G003082P07AtanPositive.hi = N3.frac (3660394949290621866586373938874520734942051489672378746714993708740149613219115748885259940650437226425524097260456563614233992427621031628295492958016481339002431755877848033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G003082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P07AtanPositive_exact : atanP q11EdgeS005G003082P07AtanMagnitude = q11EdgeS005G003082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G003082P07AtanMagnitude q11EdgeS005G003082P07AtanReduced q11EdgeS005G003082P07AtanShifted q11EdgeS005G003082P07AtanPositive
    q11EdgeS005G003082P07AtanReduced_exact q11EdgeS005G003082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G003082P07AtanMagnitude = N3.frac (290354388325195754003) (1145494423881250000000) := by simp only [q11EdgeS005G003082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1145494423881250000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (290354388325195754003 : Int) * 1 ≤ (1 : Int) * 1145494423881250000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G003082P07AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G003082P07AtanShifted.lo = N3.frac (3660394949277211378099301120055161648017647758603225546270213191967066568926017266525409654060490342553992348366320373239035664673674287967129014739860720105021547480024378399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ad6c6d261328aed5
  have hBridge10 : q11EdgeS005G003082P07AtanShifted.hi = N3.frac (3660394949290621866586373938874520734942051489672378746714993708740149613219115748885259940650437226425524097260456563614233992427621031628295492958016481339002431755877848033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d7154d6d45fba63d
  have hBridge11 : q11EdgeS005G003082P07AtanPositive.lo = N3.frac (3660394949277211378099301120055161648017647758603225546270213191967066568926017266525409654060490342553992348366320373239035664673674287967129014739860720105021547480024378399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6d75468d52902e73
  have hBridge12 : q11EdgeS005G003082P07AtanPositive.hi = N3.frac (3660394949290621866586373938874520734942051489672378746714993708740149613219115748885259940650437226425524097260456563614233992427621031628295492958016481339002431755877848033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8354e652813496fe
  have hInt13 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (3660394949277211378099301120055161648017647758603225546270213191967066568926017266525409654060490342553992348366320373239035664673674287967129014739860720105021547480024378399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3660394949277211378099301120055161648017647758603225546270213191967066568926017266525409654060490342553992348366320373239035664673674287967129014739860720105021547480024378399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G003082P07AtanShifted.lo = q11EdgeS005G003082P07AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (3660394949290621866586373938874520734942051489672378746714993708740149613219115748885259940650437226425524097260456563614233992427621031628295492958016481339002431755877848033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3660394949290621866586373938874520734942051489672378746714993708740149613219115748885259940650437226425524097260456563614233992427621031628295492958016481339002431755877848033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G003082P07AtanShifted.hi = q11EdgeS005G003082P07AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G003082P07AtanValue_exact : atanI q11EdgeS005G003082P07AtanArgument = q11EdgeS005G003082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G003082P07AtanArgument q11EdgeS005G003082P07AtanMagnitude q11EdgeS005G003082P07AtanPositive q11EdgeS005G003082P07AtanValue
    q11EdgeS005G003082P07AtanMagnitude_exact q11EdgeS005G003082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G003082P07AtanArgument = N3.frac (290354388325195754003) (1145494423881250000000) := by simp only [q11EdgeS005G003082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1145494423881250000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1145494423881250000000 ≤ (290354388325195754003 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G003082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G003082P07AtanPositive.lo = N3.frac (3660394949277211378099301120055161648017647758603225546270213191967066568926017266525409654060490342553992348366320373239035664673674287967129014739860720105021547480024378399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6d75468d52902e73
  have hBridge10 : q11EdgeS005G003082P07AtanPositive.hi = N3.frac (3660394949290621866586373938874520734942051489672378746714993708740149613219115748885259940650437226425524097260456563614233992427621031628295492958016481339002431755877848033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8354e652813496fe
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (272950158441 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (3660394949277211378099301120055161648017647758603225546270213191967066568926017266525409654060490342553992348366320373239035664673674287967129014739860720105021547480024378399 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9645706547859862494572067309960634173754180928217692641726922291621284844513521829967228876586974150462736464798999180456126894282271201613217721295646669316075137647062810624 rfl
  have hInt13 : (3660394949277211378099301120055161648017647758603225546270213191967066568926017266525409654060490342553992348366320373239035664673674287967129014739860720105021547480024378399 : Int) * 1099511627776 < ((272950158441 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5099281445408308558902345679399286207405683168183292702500563675967749841391334702504461254295061125423432603853595159404892237828669551395500631230697522683924862352937189375 rfl
  have hBridge14 : (rdn q11EdgeS005G003082P07AtanPositive.lo) = N3.frac (272950158441) 1099511627776 := root129_rdn_cert (272950158441 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((272950158443 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (3660394949290621866586373938874520734942051489672378746714993708740149613219115748885259940650437226425524097260456563614233992427621031628295492958016481339002431755877848033 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9645706580284433994615890485908937598646697074777340497722445176762469740762875693668141268671652967632337977012142368170249893475094713174188439856022951927606546583789764607 rfl
  have hInt17 : (3660394949290621866586373938874520734942051489672378746714993708740149613219115748885259940650437226425524097260456563614233992427621031628295492958016481339002431755877848033 : Int) * 1099511627776 ≤ (272950158443 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5099281412983737058858522503450982782513167021623644846505040790826564945141980838803548862210382308253831091640451971690769238635846039834529912670321240072393453416210235392 rfl
  have hBridge18 : (rup q11EdgeS005G003082P07AtanPositive.hi) = N3.frac (272950158443) 1099511627776 := root129_rup_cert (272950158443 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G003082P07AtanValue.lo = N3.frac (272950158441) (1099511627776) := by simp only [q11EdgeS005G003082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G003082P07AtanValue.hi = N3.frac (272950158443) (1099511627776) := by simp only [q11EdgeS005G003082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (272950158441 : Int) * 1099511627776 = (272950158441 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G003082P07AtanPositive.lo) = q11EdgeS005G003082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (272950158443 : Int) * 1099511627776 = (272950158443 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G003082P07AtanPositive.hi) = q11EdgeS005G003082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G003082P07 : EV := ⟨⟨((37772113789 : Rat) / 1099511627776), ((18886056899 : Rat) / 549755813888)⟩, ⟨((312133112223 : Rat) / 2199023255552), ((39016639033 : Rat) / 274877906944)⟩, ⟨((272950158441 : Rat) / 1099511627776), ((272950158443 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G003082P07AtU_exact : edge q11EdgeS005G003082P07U q11EdgeS005G003082Y = q11EdgeS005G003082P07 := by
  refine q11Edge082_exact q11EdgeS005G003082P07U q11EdgeS005G003082Y q11EdgeS005G003082P07LogArgument q11EdgeS005G003082P07AtanArgument q11EdgeS005G003082P07LogValue q11EdgeS005G003082P07AtanValue q11EdgeS005G003082P07
    q11EdgeS005G003082P07LogArgument_exact q11EdgeS005G003082P07AtanArgument_exact q11EdgeS005G003082P07LogValue_exact q11EdgeS005G003082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G003082P07U = N3.frac (290354388325195754003) (1025345523584382250625) := by simp only [q11EdgeS005G003082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G003082Y = N3.frac (1832791078210000000) (1640552837735011601) := by simp only [q11EdgeS005G003082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (1025345523584382250625 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 1025345523584382250625 ≤ (290354388325195754003 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G003082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (1640552837735011601 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 1640552837735011601 ≤ (1832791078210000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G003082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G003082P07LogValue.lo = N3.frac (312133112223) (1099511627776) := by simp only [q11EdgeS005G003082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G003082P07LogValue.hi = N3.frac (39016639033) (137438953472) := by simp only [q11EdgeS005G003082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (312133112223 : Int) * (2199023255552 : Int) = (312133112223 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P07LogValue.lo) = N3.frac (312133112223) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (39016639033 : Int) * (274877906944 : Int) = (39016639033 : Int) * 2 * 137438953472 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P07LogValue.hi) = N3.frac (39016639033) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G003082P07AtanValue.lo = N3.frac (272950158441) (1099511627776) := by simp only [q11EdgeS005G003082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G003082P07AtanValue.hi = N3.frac (272950158443) (1099511627776) := by simp only [q11EdgeS005G003082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((312133112223 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1886890143329 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1886890143329) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1025345523584382250625 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (2254758651338198252952192286720000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (290354388325195754003 : Int) * (-1886890143329 : Int) * (2254758651338198252952192286720000 : Int) = (-547866833403132740532702895495987 : Int) * 1025345523584382250625 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G003082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P07LogValue.lo) - (1 : Rat))) = N3.frac (-547866833403132740532702895495987) (2254758651338198252952192286720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1640552837735011601 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (14092241570863739080951201792 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (1832791078210000000 : Int) * (272950158441 : Int) * (14092241570863739080951201792 : Int) = (3908286056145865020864140625 : Int) * 1640552837735011601 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G003082Y * q11EdgeS005G003082P07AtanValue.lo) = N3.frac (3908286056145865020864140625) (14092241570863739080951201792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2254758651338198252952192286720000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (14092241570863739080951201792 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (2254758651338198252952192286720000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-547866833403132740532702895495987 : Int) * 14092241570863739080951201792 + (3908286056145865020864140625 : Int) * 2254758651338198252952192286720000) * (2254758651338198252952192286720000 : Int) = (77458935580205662805559604504013 : Int) * 2254758651338198252952192286720000 * 14092241570863739080951201792 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G003082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G003082Y * q11EdgeS005G003082P07AtanValue.lo)) = N3.frac (77458935580205662805559604504013) (2254758651338198252952192286720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((39016639033 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-235861267911 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P07LogValue.hi) - (1 : Rat)) = N3.frac (-235861267911) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1025345523584382250625 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (281844831417274781619024035840000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (290354388325195754003 : Int) * (-235861267911 : Int) * (281844831417274781619024035840000 : Int) = (-68483354173903526326421233697733 : Int) * 1025345523584382250625 * 274877906944 := by decide +kernel
  have hBridge67 : (q11EdgeS005G003082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P07LogValue.hi) - (1 : Rat))) = N3.frac (-68483354173903526326421233697733) (281844831417274781619024035840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1640552837735011601 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (14092241570863739080951201792 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (1832791078210000000 : Int) * (272950158443 : Int) * (14092241570863739080951201792 : Int) = (3908286056174502381461171875 : Int) * 1640552837735011601 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G003082Y * q11EdgeS005G003082P07AtanValue.hi) = N3.frac (3908286056174502381461171875) (14092241570863739080951201792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (281844831417274781619024035840000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (14092241570863739080951201792 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (281844831417274781619024035840000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-68483354173903526326421233697733 : Int) * 14092241570863739080951201792 + (3908286056174502381461171875 : Int) * 281844831417274781619024035840000) * (281844831417274781619024035840000 : Int) = (9682366949586521302802203802267 : Int) * 281844831417274781619024035840000 * 14092241570863739080951201792 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G003082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G003082Y * q11EdgeS005G003082P07AtanValue.hi)) = N3.frac (9682366949586521302802203802267) (281844831417274781619024035840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2254758651338198252952192286720000 : Nat) := by decide +kernel
  have hInt79 : (37772113789 : Int) * 2254758651338198252952192286720000 ≤ (77458935580205662805559604504013 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (77458935580205662805559604504013 : Int) * 1099511627776 < ((37772113789 : Int)+1) * 2254758651338198252952192286720000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G003082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G003082Y * q11EdgeS005G003082P07AtanValue.lo))) = N3.frac (37772113789) 1099511627776 := root129_rdn_cert (37772113789 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (281844831417274781619024035840000 : Nat) := by decide +kernel
  have hInt83 : ((37772113798 : Int)-1) * 281844831417274781619024035840000 < (9682366949586521302802203802267 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (9682366949586521302802203802267 : Int) * 1099511627776 ≤ (37772113798 : Int) * 281844831417274781619024035840000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G003082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G003082Y * q11EdgeS005G003082P07AtanValue.hi))) = N3.frac (37772113798) 1099511627776 := root129_rup_cert (37772113798 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G003082P07.g.lo = N3.frac (37772113789) (1099511627776) := by simp only [q11EdgeS005G003082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (37772113789 : Int) * 1099511627776 = (37772113789 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G003082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G003082Y * q11EdgeS005G003082P07AtanValue.lo))) = q11EdgeS005G003082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G003082P07.g.hi = N3.frac (18886056899) (549755813888) := by simp only [q11EdgeS005G003082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (37772113798 : Int) * 549755813888 = (18886056899 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G003082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G003082Y * q11EdgeS005G003082P07AtanValue.hi))) = q11EdgeS005G003082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G003082P07.l.lo = N3.frac (312133112223) (2199023255552) := by simp only [q11EdgeS005G003082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (312133112223 : Int) * 2199023255552 = (312133112223 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P07LogValue.lo) = q11EdgeS005G003082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G003082P07.l.hi = N3.frac (39016639033) (274877906944) := by simp only [q11EdgeS005G003082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (39016639033 : Int) * 274877906944 = (39016639033 : Int) * 274877906944 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P07LogValue.hi) = q11EdgeS005G003082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G003082P07.a.lo = N3.frac (272950158441) (1099511627776) := by simp only [q11EdgeS005G003082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (272950158441 : Int) * 1099511627776 = (272950158441 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G003082P07AtanValue.lo = q11EdgeS005G003082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G003082P07.a.hi = N3.frac (272950158443) (1099511627776) := by simp only [q11EdgeS005G003082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (272950158443 : Int) * 1099511627776 = (272950158443 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G003082P07AtanValue.hi = q11EdgeS005G003082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G003082P07_exact : edge (q11EdgeS005G003082X - pinnedEdge 7) q11EdgeS005G003082Y = q11EdgeS005G003082P07 := by
  rw [q11EdgeS005G003082P07U_exact]
  exact q11EdgeS005G003082P07AtU_exact

end Li2Lean.P0.Q11Data
end
