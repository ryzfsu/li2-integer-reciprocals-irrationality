/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G027.Coordinates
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

def q11EdgeS005G027082P07U : Rat := ((-1785108131445363647533 : Rat) / 1713124907030554930625)
def q11EdgeS005G027082P07LogArgument : Rat := ((4462299744070940996825951950814898256986089 : Rat) / 2934796947088447474371622757535498562890625)
def q11EdgeS005G027082P07AtanArgument : Rat := ((-1785108131445363647533 : Rat) / 1129463900759375000000)
theorem q11EdgeS005G027082P07U_exact : q11EdgeS005G027082X - pinnedEdge 7 = q11EdgeS005G027082P07U := by
  have hBridge1 : q11EdgeS005G027082X = N3.frac (1137259111712085195361) (13704999256244439445000) := by simp only [q11EdgeS005G027082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1713124907030554930625 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1137259111712085195361 : Int) * 32 - (36 : Int) * 13704999256244439445000) * (1713124907030554930625 : Int) = (-1785108131445363647533 : Int) * 13704999256244439445000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G027082X - pinnedEdge 7) = N3.frac (-1785108131445363647533) (1713124907030554930625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G027082P07U = N3.frac (-1785108131445363647533) (1713124907030554930625) := by simp only [q11EdgeS005G027082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (1713124907030554930625 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1713124907030554930625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-1785108131445363647533 : Int) * 1713124907030554930625 = (-1785108131445363647533 : Int) * 1713124907030554930625 := by decide +kernel
  have hBridge12 : (q11EdgeS005G027082X - pinnedEdge 7) = q11EdgeS005G027082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G027082P07LogArgument_exact : q11EdgeS005G027082P07U ^ 2 + q11EdgeS005G027082Y ^ 2 = q11EdgeS005G027082P07LogArgument := by
  have hBridge1 : q11EdgeS005G027082P07U = N3.frac (-1785108131445363647533) (1713124907030554930625) := by simp only [q11EdgeS005G027082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1713124907030554930625 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1713124907030554930625 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2934796947088447474371622757535498562890625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-1785108131445363647533 : Int) * (-1785108131445363647533 : Int) * (2934796947088447474371622757535498562890625 : Int) = (3186611040952357698124301560189898256986089 : Int) * 1713124907030554930625 * 1713124907030554930625 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082P07U * q11EdgeS005G027082P07U) = N3.frac (3186611040952357698124301560189898256986089) (2934796947088447474371622757535498562890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P07U ^ 2) = (q11EdgeS005G027082P07U * q11EdgeS005G027082P07U) := pow_two q11EdgeS005G027082P07U
  have hBridge8 : (q11EdgeS005G027082P07U ^ 2) = N3.frac (3186611040952357698124301560189898256986089) (2934796947088447474371622757535498562890625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082Y = N3.frac (1807142241215000000) (2740999851248887889) := by simp only [q11EdgeS005G027082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (7513080184546425534391354259290876321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1807142241215000000 : Int) * (1807142241215000000 : Int) * (7513080184546425534391354259290876321 : Int) = (3265763079983573244676225000000000000 : Int) * 2740999851248887889 * 2740999851248887889 := by decide +kernel
  have hBridge14 : (q11EdgeS005G027082Y * q11EdgeS005G027082Y) = N3.frac (3265763079983573244676225000000000000) (7513080184546425534391354259290876321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G027082Y ^ 2) = (q11EdgeS005G027082Y * q11EdgeS005G027082Y) := pow_two q11EdgeS005G027082Y
  have hBridge16 : (q11EdgeS005G027082Y ^ 2) = N3.frac (3265763079983573244676225000000000000) (7513080184546425534391354259290876321) := hBridge15.trans hBridge14
  have hInt17 : (2934796947088447474371622757535498562890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (7513080184546425534391354259290876321 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2934796947088447474371622757535498562890625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((3186611040952357698124301560189898256986089 : Int) * 7513080184546425534391354259290876321 + (3265763079983573244676225000000000000 : Int) * 2934796947088447474371622757535498562890625) * (2934796947088447474371622757535498562890625 : Int) = (4462299744070940996825951950814898256986089 : Int) * 2934796947088447474371622757535498562890625 * 7513080184546425534391354259290876321 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G027082P07U ^ 2) + (q11EdgeS005G027082Y ^ 2)) = N3.frac (4462299744070940996825951950814898256986089) (2934796947088447474371622757535498562890625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G027082P07LogArgument = N3.frac (4462299744070940996825951950814898256986089) (2934796947088447474371622757535498562890625) := by simp only [q11EdgeS005G027082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2934796947088447474371622757535498562890625 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2934796947088447474371622757535498562890625 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4462299744070940996825951950814898256986089 : Int) * 2934796947088447474371622757535498562890625 = (4462299744070940996825951950814898256986089 : Int) * 2934796947088447474371622757535498562890625 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G027082P07U ^ 2) + (q11EdgeS005G027082Y ^ 2)) = q11EdgeS005G027082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G027082P07AtanArgument_exact : q11EdgeS005G027082P07U / q11EdgeS005G027082Y = q11EdgeS005G027082P07AtanArgument := by
  have hBridge1 : q11EdgeS005G027082P07U = N3.frac (-1785108131445363647533) (1713124907030554930625) := by simp only [q11EdgeS005G027082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082Y = N3.frac (1807142241215000000) (2740999851248887889) := by simp only [q11EdgeS005G027082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1713124907030554930625 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1129463900759375000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1807142241215000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-1785108131445363647533 : Int) * 2740999851248887889 * (1129463900759375000000 : Int) = (-1785108131445363647533 : Int) * 1713124907030554930625 * (1807142241215000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082P07U / q11EdgeS005G027082Y) = N3.frac (-1785108131445363647533) (1129463900759375000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G027082P07AtanArgument = N3.frac (-1785108131445363647533) (1129463900759375000000) := by simp only [q11EdgeS005G027082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1129463900759375000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1129463900759375000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-1785108131445363647533 : Int) * 1129463900759375000000 = (-1785108131445363647533 : Int) * 1129463900759375000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G027082P07U / q11EdgeS005G027082Y) = q11EdgeS005G027082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G027082P07LogK : Int := 1
def q11EdgeS005G027082P07LogDown : Rat := ((208973165081 : Rat) / 274877906944)
def q11EdgeS005G027082P07LogUp : Rat := ((835892660325 : Rat) / 1099511627776)
def q11EdgeS005G027082P07LogY : Rat := ((-65904741863 : Rat) / 483851072025)
theorem q11EdgeS005G027082P07LogK_exact : logRed q11EdgeS005G027082P07LogArgument = q11EdgeS005G027082P07LogK := by
  have hBridge1 : q11EdgeS005G027082P07LogArgument = N3.frac (4462299744070940996825951950814898256986089) (2934796947088447474371622757535498562890625) := by simp only [q11EdgeS005G027082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2934796947088447474371622757535498562890625 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-1360627030247620255139477889578337643903816 : Int) * 4462299744070940996825951950814898256986089 + (2068806039502459551179796003501132264400137 : Int) * 2934796947088447474371622757535498562890625 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G027082P07LogArgument.num = (4462299744070940996825951950814898256986089 : Int) ∧ q11EdgeS005G027082P07LogArgument.den = (2934796947088447474371622757535498562890625 : Nat) := N3.canonical hInt2 (-1360627030247620255139477889578337643903816) (2068806039502459551179796003501132264400137) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4462299744070940996825951950814898256986089 := by decide +kernel
  have hInt6 : (4462299744070940996825951950814898256986089 : Nat) < 2 ^ (141 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 4462299744070940996825951950814898256986089 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 141 ≤ 2934796947088447474371622757535498562890625 := by decide +kernel
  have hInt9 : (2934796947088447474371622757535498562890625 : Nat) < 2 ^ (141 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 2934796947088447474371622757535498562890625 = 141 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (2934796947088447474371622757535498562890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2934796947088447474371622757535498562890625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4462299744070940996825951950814898256986089 : Int) * 1 * (2934796947088447474371622757535498562890625 : Int) = (4462299744070940996825951950814898256986089 : Int) * 2934796947088447474371622757535498562890625 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G027082P07LogArgument / pow2z (0 : Int)) = N3.frac (4462299744070940996825951950814898256986089) (2934796947088447474371622757535498562890625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (2934796947088447474371622757535498562890625 : Int) := by decide +kernel
  have hInt41 : (4 : Int) * 2934796947088447474371622757535498562890625 < (4462299744070940996825951950814898256986089 : Int) * 3 := by decide +kernel
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS005G027082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 141 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G027082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G027082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4462299744070940996825951950814898256986089 : Int) - (Nat.log2 2934796947088447474371622757535498562890625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS005G027082P07LogArgument (0) he hBridge42
theorem q11EdgeS005G027082P07LogDown_exact : rdn (q11EdgeS005G027082P07LogArgument / pow2z q11EdgeS005G027082P07LogK) = q11EdgeS005G027082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G027082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G027082P07LogK]
  have hBridge8 : pow2z q11EdgeS005G027082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082P07LogArgument = N3.frac (4462299744070940996825951950814898256986089) (2934796947088447474371622757535498562890625) := by simp only [q11EdgeS005G027082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (2934796947088447474371622757535498562890625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5869593894176894948743245515070997125781250 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4462299744070940996825951950814898256986089 : Int) * 1 * (5869593894176894948743245515070997125781250 : Int) = (4462299744070940996825951950814898256986089 : Int) * 2934796947088447474371622757535498562890625 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082P07LogArgument / pow2z q11EdgeS005G027082P07LogK) = N3.frac (4462299744070940996825951950814898256986089) (5869593894176894948743245515070997125781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (5869593894176894948743245515070997125781250 : Nat) := by decide +kernel
  have hInt17 : (835892660324 : Int) * 5869593894176894948743245515070997125781250 ≤ (4462299744070940996825951950814898256986089 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (4462299744070940996825951950814898256986089 : Int) * 1099511627776 < ((835892660324 : Int)+1) * 5869593894176894948743245515070997125781250 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G027082P07LogArgument / pow2z q11EdgeS005G027082P07LogK)) = N3.frac (835892660324) 1099511627776 := root129_rdn_cert (835892660324 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G027082P07LogDown = N3.frac (208973165081) (274877906944) := by simp only [q11EdgeS005G027082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (835892660324 : Int) * 274877906944 = (208973165081 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G027082P07LogArgument / pow2z q11EdgeS005G027082P07LogK)) = q11EdgeS005G027082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G027082P07LogUp_exact : rup (q11EdgeS005G027082P07LogArgument / pow2z q11EdgeS005G027082P07LogK) = q11EdgeS005G027082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G027082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G027082P07LogK]
  have hBridge8 : pow2z q11EdgeS005G027082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082P07LogArgument = N3.frac (4462299744070940996825951950814898256986089) (2934796947088447474371622757535498562890625) := by simp only [q11EdgeS005G027082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (2934796947088447474371622757535498562890625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5869593894176894948743245515070997125781250 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4462299744070940996825951950814898256986089 : Int) * 1 * (5869593894176894948743245515070997125781250 : Int) = (4462299744070940996825951950814898256986089 : Int) * 2934796947088447474371622757535498562890625 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082P07LogArgument / pow2z q11EdgeS005G027082P07LogK) = N3.frac (4462299744070940996825951950814898256986089) (5869593894176894948743245515070997125781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (5869593894176894948743245515070997125781250 : Nat) := by decide +kernel
  have hInt17 : ((835892660325 : Int)-1) * 5869593894176894948743245515070997125781250 < (4462299744070940996825951950814898256986089 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (4462299744070940996825951950814898256986089 : Int) * 1099511627776 ≤ (835892660325 : Int) * 5869593894176894948743245515070997125781250 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G027082P07LogArgument / pow2z q11EdgeS005G027082P07LogK)) = N3.frac (835892660325) 1099511627776 := root129_rup_cert (835892660325 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G027082P07LogUp = N3.frac (835892660325) (1099511627776) := by simp only [q11EdgeS005G027082P07LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (835892660325 : Int) * 1099511627776 = (835892660325 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G027082P07LogArgument / pow2z q11EdgeS005G027082P07LogK)) = q11EdgeS005G027082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G027082P07LogY_exact : logCoordinate q11EdgeS005G027082P07LogDown = q11EdgeS005G027082P07LogY := by
  have hBridge1 : q11EdgeS005G027082P07LogDown = N3.frac (208973165081) (274877906944) := by simp only [q11EdgeS005G027082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((208973165081 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-65904741863 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G027082P07LogDown - (1 : Rat)) = N3.frac (-65904741863) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((208973165081 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (483851072025 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G027082P07LogDown + (1 : Rat)) = N3.frac (483851072025) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (483851072025 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (483851072025 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-65904741863 : Int) * 274877906944 * (483851072025 : Int) = (-65904741863 : Int) * 274877906944 * (483851072025 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G027082P07LogDown - (1 : Rat)) / (q11EdgeS005G027082P07LogDown + (1 : Rat))) = N3.frac (-65904741863) (483851072025) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G027082P07LogDown = ((q11EdgeS005G027082P07LogDown - (1 : Rat)) / (q11EdgeS005G027082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G027082P07LogDown = N3.frac (-65904741863) (483851072025) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G027082P07LogY = N3.frac (-65904741863) (483851072025) := by simp only [q11EdgeS005G027082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (483851072025 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (483851072025 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-65904741863 : Int) * 483851072025 = (-65904741863 : Int) * 483851072025 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G027082P07LogDown = q11EdgeS005G027082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G027082P07LogH0 : Rat := ((54489828170483662447002621078084741706634995696880598733792568506736435978557618848730418482274356036903463404629167068 : Rat) / 54151164614183113062359955609317540286670369810965526555956532849854352508633367935433705577454214553229999542236328125)
def q11EdgeS005G027082P07LogH1 : Rat := ((77971365128824158301662999870937260445158402281941939512904795765170921450559124929804039791247 : Rat) / 231304661956781329040834027554141128114533624964079640288863778557952250868330628136749267578125)
def q11EdgeS005G027082P07LogH2 : Rat := ((200258814331201363374052394085204158723365932807391269169247646990001888 : Rat) / 988009159620693332747309249748767270640733877298728795471953768798828125)
def q11EdgeS005G027082P07LogH3 : Rat := ((611723764035875278396921276928444766143833469527 : Rat) / 4220243946820155364008377787334328681764030078125)
def q11EdgeS005G027082P07LogH4 : Rat := ((290480152655268566222644 : Rat) / 2575230458897159113606875)
def q11EdgeS005G027082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G027082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G027082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G027082P07LogP1 : Rat := ((4343435000028664710769 : Rat) / 234111859899741737600625)
def q11EdgeS005G027082P07LogP2 : Rat := ((18865427599474006616038724695643470424571361 : Rat) / 54808362945716303428680231004341930932000390625)
def q11EdgeS005G027082P07LogP3 : Rat := ((81940758526062153952006590574604539443452346999098743693865686609 : Rat) / 12831287787281731594120899347386587930399141263619854486648750244140625)
def q11EdgeS005G027082P07LogP4 : Rat := ((355904358510995579793875788123958887003574285427731465573528899108217837586180581392321 : Rat) / 3003956648789367909621221137066767897591345778754281042712516604648730530757540625152587890625)
def q11EdgeS005G027082P07LogP5 : Rat := ((1545847447419407981620157055591216278476454883042003428134352267810567829991732299885210246112015144782604849 : Rat) / 703261878106274195615064358562565458268446361181370474752682244803303279332900882278359812694210578613376617431640625)
def q11EdgeS005G027082P07LogP6 : Rat := ((6714287907826427576621621125982186346523257683844996299077607093483571367690088937680287135359025223984389513217256027379001918881 : Rat) / 164641946280045315694790446286281495325584397618249897685204244246248029812134794582691444440021004899566780518887950121460020542144775390625)
theorem q11EdgeS005G027082P07LogH6_exact : hsum (q11EdgeS005G027082P07LogY ^ 2) 6 0 = q11EdgeS005G027082P07LogH6 := by
  have hBridge1 : q11EdgeS005G027082P07LogY = N3.frac (-65904741863) (483851072025) := by simp only [q11EdgeS005G027082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (483851072025 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (483851072025 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (234111859899741737600625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-65904741863 : Int) * (-65904741863 : Int) * (234111859899741737600625 : Int) = (4343435000028664710769 : Int) * 483851072025 * 483851072025 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082P07LogY * q11EdgeS005G027082P07LogY) = N3.frac (4343435000028664710769) (234111859899741737600625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P07LogY ^ 2) = (q11EdgeS005G027082P07LogY * q11EdgeS005G027082P07LogY) := pow_two q11EdgeS005G027082P07LogY
  have hBridge8 : (q11EdgeS005G027082P07LogY ^ 2) = N3.frac (4343435000028664710769) (234111859899741737600625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082P07LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G027082P07LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G027082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G027082P07LogH5_exact : hsum (q11EdgeS005G027082P07LogY ^ 2) 5 1 = q11EdgeS005G027082P07LogH5 := by
  have hBridge1 : q11EdgeS005G027082P07LogY = N3.frac (-65904741863) (483851072025) := by simp only [q11EdgeS005G027082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (483851072025 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (483851072025 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (234111859899741737600625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-65904741863 : Int) * (-65904741863 : Int) * (234111859899741737600625 : Int) = (4343435000028664710769 : Int) * 483851072025 * 483851072025 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082P07LogY * q11EdgeS005G027082P07LogY) = N3.frac (4343435000028664710769) (234111859899741737600625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P07LogY ^ 2) = (q11EdgeS005G027082P07LogY * q11EdgeS005G027082P07LogY) := pow_two q11EdgeS005G027082P07LogY
  have hBridge8 : (q11EdgeS005G027082P07LogY ^ 2) = N3.frac (4343435000028664710769) (234111859899741737600625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082P07LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G027082P07LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G027082P07LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G027082P07LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (234111859899741737600625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4343435000028664710769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 234111859899741737600625 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G027082P07LogY ^ 2) * q11EdgeS005G027082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G027082P07LogY ^ 2) * q11EdgeS005G027082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G027082P07LogY ^ 2) * q11EdgeS005G027082P07LogH6)) = q11EdgeS005G027082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G027082P07LogY ^ 2) 5 0 q11EdgeS005G027082P07LogH6 q11EdgeS005G027082P07LogH5 q11EdgeS005G027082P07LogH6_exact hBridge32
theorem q11EdgeS005G027082P07LogH4_exact : hsum (q11EdgeS005G027082P07LogY ^ 2) 4 2 = q11EdgeS005G027082P07LogH4 := by
  have hBridge1 : q11EdgeS005G027082P07LogY = N3.frac (-65904741863) (483851072025) := by simp only [q11EdgeS005G027082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (483851072025 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (483851072025 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (234111859899741737600625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-65904741863 : Int) * (-65904741863 : Int) * (234111859899741737600625 : Int) = (4343435000028664710769 : Int) * 483851072025 * 483851072025 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082P07LogY * q11EdgeS005G027082P07LogY) = N3.frac (4343435000028664710769) (234111859899741737600625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P07LogY ^ 2) = (q11EdgeS005G027082P07LogY * q11EdgeS005G027082P07LogY) := pow_two q11EdgeS005G027082P07LogY
  have hBridge8 : (q11EdgeS005G027082P07LogY ^ 2) = N3.frac (4343435000028664710769) (234111859899741737600625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082P07LogH4 = N3.frac (290480152655268566222644) (2575230458897159113606875) := by simp only [q11EdgeS005G027082P07LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G027082P07LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G027082P07LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (234111859899741737600625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2575230458897159113606875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4343435000028664710769 : Int) * (1 : Int) * (2575230458897159113606875 : Int) = (4343435000028664710769 : Int) * 234111859899741737600625 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G027082P07LogY ^ 2) * q11EdgeS005G027082P07LogH5) = N3.frac (4343435000028664710769) (2575230458897159113606875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2575230458897159113606875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2575230458897159113606875 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2575230458897159113606875 + (4343435000028664710769 : Int) * 9) * (2575230458897159113606875 : Int) = (290480152655268566222644 : Int) * 9 * 2575230458897159113606875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G027082P07LogY ^ 2) * q11EdgeS005G027082P07LogH5)) = N3.frac (290480152655268566222644) (2575230458897159113606875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2575230458897159113606875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2575230458897159113606875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (290480152655268566222644 : Int) * 2575230458897159113606875 = (290480152655268566222644 : Int) * 2575230458897159113606875 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G027082P07LogY ^ 2) * q11EdgeS005G027082P07LogH5)) = q11EdgeS005G027082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G027082P07LogY ^ 2) 4 1 q11EdgeS005G027082P07LogH5 q11EdgeS005G027082P07LogH4 q11EdgeS005G027082P07LogH5_exact hBridge32
theorem q11EdgeS005G027082P07LogH3_exact : hsum (q11EdgeS005G027082P07LogY ^ 2) 3 3 = q11EdgeS005G027082P07LogH3 := by
  have hBridge1 : q11EdgeS005G027082P07LogY = N3.frac (-65904741863) (483851072025) := by simp only [q11EdgeS005G027082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (483851072025 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (483851072025 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (234111859899741737600625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-65904741863 : Int) * (-65904741863 : Int) * (234111859899741737600625 : Int) = (4343435000028664710769 : Int) * 483851072025 * 483851072025 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082P07LogY * q11EdgeS005G027082P07LogY) = N3.frac (4343435000028664710769) (234111859899741737600625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P07LogY ^ 2) = (q11EdgeS005G027082P07LogY * q11EdgeS005G027082P07LogY) := pow_two q11EdgeS005G027082P07LogY
  have hBridge8 : (q11EdgeS005G027082P07LogY ^ 2) = N3.frac (4343435000028664710769) (234111859899741737600625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082P07LogH3 = N3.frac (611723764035875278396921276928444766143833469527) (4220243946820155364008377787334328681764030078125) := by simp only [q11EdgeS005G027082P07LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G027082P07LogH4 = N3.frac (290480152655268566222644) (2575230458897159113606875) := by simp only [q11EdgeS005G027082P07LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (234111859899741737600625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2575230458897159113606875 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (602891992402879337715482541047761240252004296875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4343435000028664710769 : Int) * (290480152655268566222644 : Int) * (602891992402879337715482541047761240252004296875 : Int) = (1261681661856562954491247982954789413118453236 : Int) * 234111859899741737600625 * 2575230458897159113606875 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G027082P07LogY ^ 2) * q11EdgeS005G027082P07LogH4) = N3.frac (1261681661856562954491247982954789413118453236) (602891992402879337715482541047761240252004296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (602891992402879337715482541047761240252004296875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (4220243946820155364008377787334328681764030078125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 602891992402879337715482541047761240252004296875 + (1261681661856562954491247982954789413118453236 : Int) * 7) * (4220243946820155364008377787334328681764030078125 : Int) = (611723764035875278396921276928444766143833469527 : Int) * 7 * 602891992402879337715482541047761240252004296875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G027082P07LogY ^ 2) * q11EdgeS005G027082P07LogH4)) = N3.frac (611723764035875278396921276928444766143833469527) (4220243946820155364008377787334328681764030078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4220243946820155364008377787334328681764030078125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4220243946820155364008377787334328681764030078125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (611723764035875278396921276928444766143833469527 : Int) * 4220243946820155364008377787334328681764030078125 = (611723764035875278396921276928444766143833469527 : Int) * 4220243946820155364008377787334328681764030078125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G027082P07LogY ^ 2) * q11EdgeS005G027082P07LogH4)) = q11EdgeS005G027082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G027082P07LogY ^ 2) 3 2 q11EdgeS005G027082P07LogH4 q11EdgeS005G027082P07LogH3 q11EdgeS005G027082P07LogH4_exact hBridge32
theorem q11EdgeS005G027082P07LogH2_exact : hsum (q11EdgeS005G027082P07LogY ^ 2) 2 4 = q11EdgeS005G027082P07LogH2 := by
  have hBridge1 : q11EdgeS005G027082P07LogY = N3.frac (-65904741863) (483851072025) := by simp only [q11EdgeS005G027082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (483851072025 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (483851072025 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (234111859899741737600625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-65904741863 : Int) * (-65904741863 : Int) * (234111859899741737600625 : Int) = (4343435000028664710769 : Int) * 483851072025 * 483851072025 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082P07LogY * q11EdgeS005G027082P07LogY) = N3.frac (4343435000028664710769) (234111859899741737600625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P07LogY ^ 2) = (q11EdgeS005G027082P07LogY * q11EdgeS005G027082P07LogY) := pow_two q11EdgeS005G027082P07LogY
  have hBridge8 : (q11EdgeS005G027082P07LogY ^ 2) = N3.frac (4343435000028664710769) (234111859899741737600625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082P07LogH2 = N3.frac (200258814331201363374052394085204158723365932807391269169247646990001888) (988009159620693332747309249748767270640733877298728795471953768798828125) := by simp only [q11EdgeS005G027082P07LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G027082P07LogH3 = N3.frac (611723764035875278396921276928444766143833469527) (4220243946820155364008377787334328681764030078125) := by simp only [q11EdgeS005G027082P07LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (234111859899741737600625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4220243946820155364008377787334328681764030078125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (988009159620693332747309249748767270640733877298728795471953768798828125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4343435000028664710769 : Int) * (611723764035875278396921276928444766143833469527 : Int) * (988009159620693332747309249748767270640733877298728795471953768798828125 : Int) = (2656982407062696824590544135450704595219157347645510074856893230236263 : Int) * 234111859899741737600625 * 4220243946820155364008377787334328681764030078125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G027082P07LogY ^ 2) * q11EdgeS005G027082P07LogH3) = N3.frac (2656982407062696824590544135450704595219157347645510074856893230236263) (988009159620693332747309249748767270640733877298728795471953768798828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (988009159620693332747309249748767270640733877298728795471953768798828125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (988009159620693332747309249748767270640733877298728795471953768798828125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 988009159620693332747309249748767270640733877298728795471953768798828125 + (2656982407062696824590544135450704595219157347645510074856893230236263 : Int) * 5) * (988009159620693332747309249748767270640733877298728795471953768798828125 : Int) = (200258814331201363374052394085204158723365932807391269169247646990001888 : Int) * 5 * 988009159620693332747309249748767270640733877298728795471953768798828125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G027082P07LogY ^ 2) * q11EdgeS005G027082P07LogH3)) = N3.frac (200258814331201363374052394085204158723365932807391269169247646990001888) (988009159620693332747309249748767270640733877298728795471953768798828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (988009159620693332747309249748767270640733877298728795471953768798828125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (988009159620693332747309249748767270640733877298728795471953768798828125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (200258814331201363374052394085204158723365932807391269169247646990001888 : Int) * 988009159620693332747309249748767270640733877298728795471953768798828125 = (200258814331201363374052394085204158723365932807391269169247646990001888 : Int) * 988009159620693332747309249748767270640733877298728795471953768798828125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G027082P07LogY ^ 2) * q11EdgeS005G027082P07LogH3)) = q11EdgeS005G027082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G027082P07LogY ^ 2) 2 3 q11EdgeS005G027082P07LogH3 q11EdgeS005G027082P07LogH2 q11EdgeS005G027082P07LogH3_exact hBridge32
theorem q11EdgeS005G027082P07LogH1_exact : hsum (q11EdgeS005G027082P07LogY ^ 2) 1 5 = q11EdgeS005G027082P07LogH1 := by
  have hBridge1 : q11EdgeS005G027082P07LogY = N3.frac (-65904741863) (483851072025) := by simp only [q11EdgeS005G027082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (483851072025 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (483851072025 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (234111859899741737600625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-65904741863 : Int) * (-65904741863 : Int) * (234111859899741737600625 : Int) = (4343435000028664710769 : Int) * 483851072025 * 483851072025 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082P07LogY * q11EdgeS005G027082P07LogY) = N3.frac (4343435000028664710769) (234111859899741737600625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P07LogY ^ 2) = (q11EdgeS005G027082P07LogY * q11EdgeS005G027082P07LogY) := pow_two q11EdgeS005G027082P07LogY
  have hBridge8 : (q11EdgeS005G027082P07LogY ^ 2) = N3.frac (4343435000028664710769) (234111859899741737600625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082P07LogH1 = N3.frac (77971365128824158301662999870937260445158402281941939512904795765170921450559124929804039791247) (231304661956781329040834027554141128114533624964079640288863778557952250868330628136749267578125) := by simp only [q11EdgeS005G027082P07LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G027082P07LogH2 = N3.frac (200258814331201363374052394085204158723365932807391269169247646990001888) (988009159620693332747309249748767270640733877298728795471953768798828125) := by simp only [q11EdgeS005G027082P07LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (234111859899741737600625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (988009159620693332747309249748767270640733877298728795471953768798828125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (231304661956781329040834027554141128114533624964079640288863778557952250868330628136749267578125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4343435000028664710769 : Int) * (200258814331201363374052394085204158723365932807391269169247646990001888 : Int) * (231304661956781329040834027554141128114533624964079640288863778557952250868330628136749267578125 : Int) = (869811143230381954718324019556884406980527293915392749950202912520171161115582217554283931872 : Int) * 234111859899741737600625 * 988009159620693332747309249748767270640733877298728795471953768798828125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G027082P07LogY ^ 2) * q11EdgeS005G027082P07LogH2) = N3.frac (869811143230381954718324019556884406980527293915392749950202912520171161115582217554283931872) (231304661956781329040834027554141128114533624964079640288863778557952250868330628136749267578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (231304661956781329040834027554141128114533624964079640288863778557952250868330628136749267578125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (231304661956781329040834027554141128114533624964079640288863778557952250868330628136749267578125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 231304661956781329040834027554141128114533624964079640288863778557952250868330628136749267578125 + (869811143230381954718324019556884406980527293915392749950202912520171161115582217554283931872 : Int) * 3) * (231304661956781329040834027554141128114533624964079640288863778557952250868330628136749267578125 : Int) = (77971365128824158301662999870937260445158402281941939512904795765170921450559124929804039791247 : Int) * 3 * 231304661956781329040834027554141128114533624964079640288863778557952250868330628136749267578125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G027082P07LogY ^ 2) * q11EdgeS005G027082P07LogH2)) = N3.frac (77971365128824158301662999870937260445158402281941939512904795765170921450559124929804039791247) (231304661956781329040834027554141128114533624964079640288863778557952250868330628136749267578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (231304661956781329040834027554141128114533624964079640288863778557952250868330628136749267578125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (231304661956781329040834027554141128114533624964079640288863778557952250868330628136749267578125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (77971365128824158301662999870937260445158402281941939512904795765170921450559124929804039791247 : Int) * 231304661956781329040834027554141128114533624964079640288863778557952250868330628136749267578125 = (77971365128824158301662999870937260445158402281941939512904795765170921450559124929804039791247 : Int) * 231304661956781329040834027554141128114533624964079640288863778557952250868330628136749267578125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G027082P07LogY ^ 2) * q11EdgeS005G027082P07LogH2)) = q11EdgeS005G027082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G027082P07LogY ^ 2) 1 4 q11EdgeS005G027082P07LogH2 q11EdgeS005G027082P07LogH1 q11EdgeS005G027082P07LogH2_exact hBridge32
theorem q11EdgeS005G027082P07LogH0_exact : hsum (q11EdgeS005G027082P07LogY ^ 2) 0 6 = q11EdgeS005G027082P07LogH0 := by
  have hBridge1 : q11EdgeS005G027082P07LogY = N3.frac (-65904741863) (483851072025) := by simp only [q11EdgeS005G027082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (483851072025 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (483851072025 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (234111859899741737600625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-65904741863 : Int) * (-65904741863 : Int) * (234111859899741737600625 : Int) = (4343435000028664710769 : Int) * 483851072025 * 483851072025 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082P07LogY * q11EdgeS005G027082P07LogY) = N3.frac (4343435000028664710769) (234111859899741737600625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P07LogY ^ 2) = (q11EdgeS005G027082P07LogY * q11EdgeS005G027082P07LogY) := pow_two q11EdgeS005G027082P07LogY
  have hBridge8 : (q11EdgeS005G027082P07LogY ^ 2) = N3.frac (4343435000028664710769) (234111859899741737600625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082P07LogH0 = N3.frac (54489828170483662447002621078084741706634995696880598733792568506736435978557618848730418482274356036903463404629167068) (54151164614183113062359955609317540286670369810965526555956532849854352508633367935433705577454214553229999542236328125) := by simp only [q11EdgeS005G027082P07LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G027082P07LogH1 = N3.frac (77971365128824158301662999870937260445158402281941939512904795765170921450559124929804039791247) (231304661956781329040834027554141128114533624964079640288863778557952250868330628136749267578125) := by simp only [q11EdgeS005G027082P07LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (234111859899741737600625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (231304661956781329040834027554141128114533624964079640288863778557952250868330628136749267578125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (54151164614183113062359955609317540286670369810965526555956532849854352508633367935433705577454214553229999542236328125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4343435000028664710769 : Int) * (77971365128824158301662999870937260445158402281941939512904795765170921450559124929804039791247 : Int) * (54151164614183113062359955609317540286670369810965526555956532849854352508633367935433705577454214553229999542236328125 : Int) = (338663556300549384642665468767201419964625885915072177836035656882083469924250913296712904820141483673463862392838943 : Int) * 234111859899741737600625 * 231304661956781329040834027554141128114533624964079640288863778557952250868330628136749267578125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G027082P07LogY ^ 2) * q11EdgeS005G027082P07LogH1) = N3.frac (338663556300549384642665468767201419964625885915072177836035656882083469924250913296712904820141483673463862392838943) (54151164614183113062359955609317540286670369810965526555956532849854352508633367935433705577454214553229999542236328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (54151164614183113062359955609317540286670369810965526555956532849854352508633367935433705577454214553229999542236328125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (54151164614183113062359955609317540286670369810965526555956532849854352508633367935433705577454214553229999542236328125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 54151164614183113062359955609317540286670369810965526555956532849854352508633367935433705577454214553229999542236328125 + (338663556300549384642665468767201419964625885915072177836035656882083469924250913296712904820141483673463862392838943 : Int) * 1) * (54151164614183113062359955609317540286670369810965526555956532849854352508633367935433705577454214553229999542236328125 : Int) = (54489828170483662447002621078084741706634995696880598733792568506736435978557618848730418482274356036903463404629167068 : Int) * 1 * 54151164614183113062359955609317540286670369810965526555956532849854352508633367935433705577454214553229999542236328125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G027082P07LogY ^ 2) * q11EdgeS005G027082P07LogH1)) = N3.frac (54489828170483662447002621078084741706634995696880598733792568506736435978557618848730418482274356036903463404629167068) (54151164614183113062359955609317540286670369810965526555956532849854352508633367935433705577454214553229999542236328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (54151164614183113062359955609317540286670369810965526555956532849854352508633367935433705577454214553229999542236328125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (54151164614183113062359955609317540286670369810965526555956532849854352508633367935433705577454214553229999542236328125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (54489828170483662447002621078084741706634995696880598733792568506736435978557618848730418482274356036903463404629167068 : Int) * 54151164614183113062359955609317540286670369810965526555956532849854352508633367935433705577454214553229999542236328125 = (54489828170483662447002621078084741706634995696880598733792568506736435978557618848730418482274356036903463404629167068 : Int) * 54151164614183113062359955609317540286670369810965526555956532849854352508633367935433705577454214553229999542236328125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G027082P07LogY ^ 2) * q11EdgeS005G027082P07LogH1)) = q11EdgeS005G027082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G027082P07LogY ^ 2) 0 5 q11EdgeS005G027082P07LogH1 q11EdgeS005G027082P07LogH0 q11EdgeS005G027082P07LogH1_exact hBridge32
theorem q11EdgeS005G027082P07LogP0_exact : (q11EdgeS005G027082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G027082P07LogP0 := by
  have hBridge1 : q11EdgeS005G027082P07LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G027082P07LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G027082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G027082P07LogP1_exact : (q11EdgeS005G027082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G027082P07LogP1 := by
  have hBridge1 : q11EdgeS005G027082P07LogP1 = N3.frac (4343435000028664710769) (234111859899741737600625) := by simp only [q11EdgeS005G027082P07LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082P07LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G027082P07LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082P07LogY = N3.frac (-65904741863) (483851072025) := by simp only [q11EdgeS005G027082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (483851072025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (483851072025 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (234111859899741737600625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-65904741863 : Int) * (-65904741863 : Int) * (234111859899741737600625 : Int) = (4343435000028664710769 : Int) * 483851072025 * 483851072025 := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082P07LogY * q11EdgeS005G027082P07LogY) = N3.frac (4343435000028664710769) (234111859899741737600625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P07LogY ^ 2) = (q11EdgeS005G027082P07LogY * q11EdgeS005G027082P07LogY) := pow_two q11EdgeS005G027082P07LogY
  have hBridge10 : (q11EdgeS005G027082P07LogY ^ 2) = N3.frac (4343435000028664710769) (234111859899741737600625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (234111859899741737600625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (234111859899741737600625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (4343435000028664710769 : Int) * (234111859899741737600625 : Int) = (4343435000028664710769 : Int) * 1 * 234111859899741737600625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082P07LogP0 * (q11EdgeS005G027082P07LogY ^ 2)) = N3.frac (4343435000028664710769) (234111859899741737600625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (234111859899741737600625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (234111859899741737600625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4343435000028664710769 : Int) * 234111859899741737600625 = (4343435000028664710769 : Int) * 234111859899741737600625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G027082P07LogP0 * (q11EdgeS005G027082P07LogY ^ 2)) = q11EdgeS005G027082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P07LogY ^ 2) 0 q11EdgeS005G027082P07LogP0 q11EdgeS005G027082P07LogP1 q11EdgeS005G027082P07LogP0_exact hBridge19
theorem q11EdgeS005G027082P07LogP2_exact : (q11EdgeS005G027082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G027082P07LogP2 := by
  have hBridge1 : q11EdgeS005G027082P07LogP2 = N3.frac (18865427599474006616038724695643470424571361) (54808362945716303428680231004341930932000390625) := by simp only [q11EdgeS005G027082P07LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082P07LogP1 = N3.frac (4343435000028664710769) (234111859899741737600625) := by simp only [q11EdgeS005G027082P07LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082P07LogY = N3.frac (-65904741863) (483851072025) := by simp only [q11EdgeS005G027082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (483851072025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (483851072025 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (234111859899741737600625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-65904741863 : Int) * (-65904741863 : Int) * (234111859899741737600625 : Int) = (4343435000028664710769 : Int) * 483851072025 * 483851072025 := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082P07LogY * q11EdgeS005G027082P07LogY) = N3.frac (4343435000028664710769) (234111859899741737600625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P07LogY ^ 2) = (q11EdgeS005G027082P07LogY * q11EdgeS005G027082P07LogY) := pow_two q11EdgeS005G027082P07LogY
  have hBridge10 : (q11EdgeS005G027082P07LogY ^ 2) = N3.frac (4343435000028664710769) (234111859899741737600625) := hBridge9.trans hBridge8
  have hInt11 : (234111859899741737600625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (234111859899741737600625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (54808362945716303428680231004341930932000390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4343435000028664710769 : Int) * (4343435000028664710769 : Int) * (54808362945716303428680231004341930932000390625 : Int) = (18865427599474006616038724695643470424571361 : Int) * 234111859899741737600625 * 234111859899741737600625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082P07LogP1 * (q11EdgeS005G027082P07LogY ^ 2)) = N3.frac (18865427599474006616038724695643470424571361) (54808362945716303428680231004341930932000390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (54808362945716303428680231004341930932000390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (54808362945716303428680231004341930932000390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (18865427599474006616038724695643470424571361 : Int) * 54808362945716303428680231004341930932000390625 = (18865427599474006616038724695643470424571361 : Int) * 54808362945716303428680231004341930932000390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G027082P07LogP1 * (q11EdgeS005G027082P07LogY ^ 2)) = q11EdgeS005G027082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P07LogY ^ 2) 1 q11EdgeS005G027082P07LogP1 q11EdgeS005G027082P07LogP2 q11EdgeS005G027082P07LogP1_exact hBridge19
theorem q11EdgeS005G027082P07LogP3_exact : (q11EdgeS005G027082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G027082P07LogP3 := by
  have hBridge1 : q11EdgeS005G027082P07LogP3 = N3.frac (81940758526062153952006590574604539443452346999098743693865686609) (12831287787281731594120899347386587930399141263619854486648750244140625) := by simp only [q11EdgeS005G027082P07LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082P07LogP2 = N3.frac (18865427599474006616038724695643470424571361) (54808362945716303428680231004341930932000390625) := by simp only [q11EdgeS005G027082P07LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082P07LogY = N3.frac (-65904741863) (483851072025) := by simp only [q11EdgeS005G027082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (483851072025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (483851072025 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (234111859899741737600625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-65904741863 : Int) * (-65904741863 : Int) * (234111859899741737600625 : Int) = (4343435000028664710769 : Int) * 483851072025 * 483851072025 := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082P07LogY * q11EdgeS005G027082P07LogY) = N3.frac (4343435000028664710769) (234111859899741737600625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P07LogY ^ 2) = (q11EdgeS005G027082P07LogY * q11EdgeS005G027082P07LogY) := pow_two q11EdgeS005G027082P07LogY
  have hBridge10 : (q11EdgeS005G027082P07LogY ^ 2) = N3.frac (4343435000028664710769) (234111859899741737600625) := hBridge9.trans hBridge8
  have hInt11 : (54808362945716303428680231004341930932000390625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (234111859899741737600625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (12831287787281731594120899347386587930399141263619854486648750244140625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (18865427599474006616038724695643470424571361 : Int) * (4343435000028664710769 : Int) * (12831287787281731594120899347386587930399141263619854486648750244140625 : Int) = (81940758526062153952006590574604539443452346999098743693865686609 : Int) * 54808362945716303428680231004341930932000390625 * 234111859899741737600625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082P07LogP2 * (q11EdgeS005G027082P07LogY ^ 2)) = N3.frac (81940758526062153952006590574604539443452346999098743693865686609) (12831287787281731594120899347386587930399141263619854486648750244140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12831287787281731594120899347386587930399141263619854486648750244140625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (12831287787281731594120899347386587930399141263619854486648750244140625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (81940758526062153952006590574604539443452346999098743693865686609 : Int) * 12831287787281731594120899347386587930399141263619854486648750244140625 = (81940758526062153952006590574604539443452346999098743693865686609 : Int) * 12831287787281731594120899347386587930399141263619854486648750244140625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G027082P07LogP2 * (q11EdgeS005G027082P07LogY ^ 2)) = q11EdgeS005G027082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P07LogY ^ 2) 2 q11EdgeS005G027082P07LogP2 q11EdgeS005G027082P07LogP3 q11EdgeS005G027082P07LogP2_exact hBridge19
theorem q11EdgeS005G027082P07LogP4_exact : (q11EdgeS005G027082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G027082P07LogP4 := by
  have hBridge1 : q11EdgeS005G027082P07LogP4 = N3.frac (355904358510995579793875788123958887003574285427731465573528899108217837586180581392321) (3003956648789367909621221137066767897591345778754281042712516604648730530757540625152587890625) := by simp only [q11EdgeS005G027082P07LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082P07LogP3 = N3.frac (81940758526062153952006590574604539443452346999098743693865686609) (12831287787281731594120899347386587930399141263619854486648750244140625) := by simp only [q11EdgeS005G027082P07LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082P07LogY = N3.frac (-65904741863) (483851072025) := by simp only [q11EdgeS005G027082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (483851072025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (483851072025 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (234111859899741737600625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-65904741863 : Int) * (-65904741863 : Int) * (234111859899741737600625 : Int) = (4343435000028664710769 : Int) * 483851072025 * 483851072025 := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082P07LogY * q11EdgeS005G027082P07LogY) = N3.frac (4343435000028664710769) (234111859899741737600625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P07LogY ^ 2) = (q11EdgeS005G027082P07LogY * q11EdgeS005G027082P07LogY) := pow_two q11EdgeS005G027082P07LogY
  have hBridge10 : (q11EdgeS005G027082P07LogY ^ 2) = N3.frac (4343435000028664710769) (234111859899741737600625) := hBridge9.trans hBridge8
  have hInt11 : (12831287787281731594120899347386587930399141263619854486648750244140625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (234111859899741737600625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3003956648789367909621221137066767897591345778754281042712516604648730530757540625152587890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (81940758526062153952006590574604539443452346999098743693865686609 : Int) * (4343435000028664710769 : Int) * (3003956648789367909621221137066767897591345778754281042712516604648730530757540625152587890625 : Int) = (355904358510995579793875788123958887003574285427731465573528899108217837586180581392321 : Int) * 12831287787281731594120899347386587930399141263619854486648750244140625 * 234111859899741737600625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082P07LogP3 * (q11EdgeS005G027082P07LogY ^ 2)) = N3.frac (355904358510995579793875788123958887003574285427731465573528899108217837586180581392321) (3003956648789367909621221137066767897591345778754281042712516604648730530757540625152587890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3003956648789367909621221137066767897591345778754281042712516604648730530757540625152587890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3003956648789367909621221137066767897591345778754281042712516604648730530757540625152587890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (355904358510995579793875788123958887003574285427731465573528899108217837586180581392321 : Int) * 3003956648789367909621221137066767897591345778754281042712516604648730530757540625152587890625 = (355904358510995579793875788123958887003574285427731465573528899108217837586180581392321 : Int) * 3003956648789367909621221137066767897591345778754281042712516604648730530757540625152587890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G027082P07LogP3 * (q11EdgeS005G027082P07LogY ^ 2)) = q11EdgeS005G027082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P07LogY ^ 2) 3 q11EdgeS005G027082P07LogP3 q11EdgeS005G027082P07LogP4 q11EdgeS005G027082P07LogP3_exact hBridge19
theorem q11EdgeS005G027082P07LogP5_exact : (q11EdgeS005G027082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G027082P07LogP5 := by
  have hBridge1 : q11EdgeS005G027082P07LogP5 = N3.frac (1545847447419407981620157055591216278476454883042003428134352267810567829991732299885210246112015144782604849) (703261878106274195615064358562565458268446361181370474752682244803303279332900882278359812694210578613376617431640625) := by simp only [q11EdgeS005G027082P07LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082P07LogP4 = N3.frac (355904358510995579793875788123958887003574285427731465573528899108217837586180581392321) (3003956648789367909621221137066767897591345778754281042712516604648730530757540625152587890625) := by simp only [q11EdgeS005G027082P07LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082P07LogY = N3.frac (-65904741863) (483851072025) := by simp only [q11EdgeS005G027082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (483851072025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (483851072025 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (234111859899741737600625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-65904741863 : Int) * (-65904741863 : Int) * (234111859899741737600625 : Int) = (4343435000028664710769 : Int) * 483851072025 * 483851072025 := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082P07LogY * q11EdgeS005G027082P07LogY) = N3.frac (4343435000028664710769) (234111859899741737600625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P07LogY ^ 2) = (q11EdgeS005G027082P07LogY * q11EdgeS005G027082P07LogY) := pow_two q11EdgeS005G027082P07LogY
  have hBridge10 : (q11EdgeS005G027082P07LogY ^ 2) = N3.frac (4343435000028664710769) (234111859899741737600625) := hBridge9.trans hBridge8
  have hInt11 : (3003956648789367909621221137066767897591345778754281042712516604648730530757540625152587890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (234111859899741737600625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (703261878106274195615064358562565458268446361181370474752682244803303279332900882278359812694210578613376617431640625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (355904358510995579793875788123958887003574285427731465573528899108217837586180581392321 : Int) * (4343435000028664710769 : Int) * (703261878106274195615064358562565458268446361181370474752682244803303279332900882278359812694210578613376617431640625 : Int) = (1545847447419407981620157055591216278476454883042003428134352267810567829991732299885210246112015144782604849 : Int) * 3003956648789367909621221137066767897591345778754281042712516604648730530757540625152587890625 * 234111859899741737600625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082P07LogP4 * (q11EdgeS005G027082P07LogY ^ 2)) = N3.frac (1545847447419407981620157055591216278476454883042003428134352267810567829991732299885210246112015144782604849) (703261878106274195615064358562565458268446361181370474752682244803303279332900882278359812694210578613376617431640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (703261878106274195615064358562565458268446361181370474752682244803303279332900882278359812694210578613376617431640625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (703261878106274195615064358562565458268446361181370474752682244803303279332900882278359812694210578613376617431640625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1545847447419407981620157055591216278476454883042003428134352267810567829991732299885210246112015144782604849 : Int) * 703261878106274195615064358562565458268446361181370474752682244803303279332900882278359812694210578613376617431640625 = (1545847447419407981620157055591216278476454883042003428134352267810567829991732299885210246112015144782604849 : Int) * 703261878106274195615064358562565458268446361181370474752682244803303279332900882278359812694210578613376617431640625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G027082P07LogP4 * (q11EdgeS005G027082P07LogY ^ 2)) = q11EdgeS005G027082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P07LogY ^ 2) 4 q11EdgeS005G027082P07LogP4 q11EdgeS005G027082P07LogP5 q11EdgeS005G027082P07LogP4_exact hBridge19
theorem q11EdgeS005G027082P07LogP6_exact : (q11EdgeS005G027082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G027082P07LogP6 := by
  have hBridge1 : q11EdgeS005G027082P07LogP6 = N3.frac (6714287907826427576621621125982186346523257683844996299077607093483571367690088937680287135359025223984389513217256027379001918881) (164641946280045315694790446286281495325584397618249897685204244246248029812134794582691444440021004899566780518887950121460020542144775390625) := by simp only [q11EdgeS005G027082P07LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082P07LogP5 = N3.frac (1545847447419407981620157055591216278476454883042003428134352267810567829991732299885210246112015144782604849) (703261878106274195615064358562565458268446361181370474752682244803303279332900882278359812694210578613376617431640625) := by simp only [q11EdgeS005G027082P07LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082P07LogY = N3.frac (-65904741863) (483851072025) := by simp only [q11EdgeS005G027082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (483851072025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (483851072025 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (234111859899741737600625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-65904741863 : Int) * (-65904741863 : Int) * (234111859899741737600625 : Int) = (4343435000028664710769 : Int) * 483851072025 * 483851072025 := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082P07LogY * q11EdgeS005G027082P07LogY) = N3.frac (4343435000028664710769) (234111859899741737600625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P07LogY ^ 2) = (q11EdgeS005G027082P07LogY * q11EdgeS005G027082P07LogY) := pow_two q11EdgeS005G027082P07LogY
  have hBridge10 : (q11EdgeS005G027082P07LogY ^ 2) = N3.frac (4343435000028664710769) (234111859899741737600625) := hBridge9.trans hBridge8
  have hInt11 : (703261878106274195615064358562565458268446361181370474752682244803303279332900882278359812694210578613376617431640625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (234111859899741737600625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (164641946280045315694790446286281495325584397618249897685204244246248029812134794582691444440021004899566780518887950121460020542144775390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1545847447419407981620157055591216278476454883042003428134352267810567829991732299885210246112015144782604849 : Int) * (4343435000028664710769 : Int) * (164641946280045315694790446286281495325584397618249897685204244246248029812134794582691444440021004899566780518887950121460020542144775390625 : Int) = (6714287907826427576621621125982186346523257683844996299077607093483571367690088937680287135359025223984389513217256027379001918881 : Int) * 703261878106274195615064358562565458268446361181370474752682244803303279332900882278359812694210578613376617431640625 * 234111859899741737600625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082P07LogP5 * (q11EdgeS005G027082P07LogY ^ 2)) = N3.frac (6714287907826427576621621125982186346523257683844996299077607093483571367690088937680287135359025223984389513217256027379001918881) (164641946280045315694790446286281495325584397618249897685204244246248029812134794582691444440021004899566780518887950121460020542144775390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (164641946280045315694790446286281495325584397618249897685204244246248029812134794582691444440021004899566780518887950121460020542144775390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (164641946280045315694790446286281495325584397618249897685204244246248029812134794582691444440021004899566780518887950121460020542144775390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6714287907826427576621621125982186346523257683844996299077607093483571367690088937680287135359025223984389513217256027379001918881 : Int) * 164641946280045315694790446286281495325584397618249897685204244246248029812134794582691444440021004899566780518887950121460020542144775390625 = (6714287907826427576621621125982186346523257683844996299077607093483571367690088937680287135359025223984389513217256027379001918881 : Int) * 164641946280045315694790446286281495325584397618249897685204244246248029812134794582691444440021004899566780518887950121460020542144775390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G027082P07LogP5 * (q11EdgeS005G027082P07LogY ^ 2)) = q11EdgeS005G027082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P07LogY ^ 2) 5 q11EdgeS005G027082P07LogP5 q11EdgeS005G027082P07LogP6 q11EdgeS005G027082P07LogP5_exact hBridge19
def q11EdgeS005G027082P07LogPositive : QI := ⟨((57590495357 : Rat) / 137438953472), ((460723962883 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G027082P07LogPositive_exact : logPos q11EdgeS005G027082P07LogArgument q11EdgeS005G027082P07LogK = q11EdgeS005G027082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G027082P07LogArgument q11EdgeS005G027082P07LogK q11EdgeS005G027082P07LogDown q11EdgeS005G027082P07LogUp q11EdgeS005G027082P07LogY q11EdgeS005G027082P07LogH0 q11EdgeS005G027082P07LogP6 q11EdgeS005G027082P07LogPositive
    q11EdgeS005G027082P07LogDown_exact q11EdgeS005G027082P07LogUp_exact q11EdgeS005G027082P07LogY_exact q11EdgeS005G027082P07LogH0_exact q11EdgeS005G027082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G027082P07LogDown = N3.frac (208973165081) (274877906944) := by simp only [q11EdgeS005G027082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G027082P07LogUp = N3.frac (835892660325) (1099511627776) := by simp only [q11EdgeS005G027082P07LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G027082P07LogY = N3.frac (-65904741863) (483851072025) := by simp only [q11EdgeS005G027082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G027082P07LogH0 = N3.frac (54489828170483662447002621078084741706634995696880598733792568506736435978557618848730418482274356036903463404629167068) (54151164614183113062359955609317540286670369810965526555956532849854352508633367935433705577454214553229999542236328125) := by simp only [q11EdgeS005G027082P07LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G027082P07LogP6 = N3.frac (6714287907826427576621621125982186346523257683844996299077607093483571367690088937680287135359025223984389513217256027379001918881) (164641946280045315694790446286281495325584397618249897685204244246248029812134794582691444440021004899566780518887950121460020542144775390625) := by simp only [q11EdgeS005G027082P07LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 274877906944 < (208973165081 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G027082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (483851072025 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-65904741863 : Int) * 1 < (0 : Int) * 483851072025 := by decide +kernel
  have hBridge16 : q11EdgeS005G027082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G027082P07LogY) = N3.frac (65904741863) (483851072025) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-65904741863) (483851072025))
  have hInt18 : (483851072025 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (54151164614183113062359955609317540286670369810965526555956532849854352508633367935433705577454214553229999542236328125 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (26201099049974744774874645197999703946341584250838866624418174568704156826414503143245859426969443381934691704901306629180908203125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-65904741863 : Int) * (54489828170483662447002621078084741706634995696880598733792568506736435978557618848730418482274356036903463404629167068 : Int) * (26201099049974744774874645197999703946341584250838866624418174568704156826414503143245859426969443381934691704901306629180908203125 : Int) = (-3591138059734951329428534660235577668614809465765031653883483882424208189743465673297521475350255675756678457532752374857240567684 : Int) * 483851072025 * 54151164614183113062359955609317540286670369810965526555956532849854352508633367935433705577454214553229999542236328125 := by decide +kernel
  have hBridge22 : (q11EdgeS005G027082P07LogY * q11EdgeS005G027082P07LogH0) = N3.frac (-3591138059734951329428534660235577668614809465765031653883483882424208189743465673297521475350255675756678457532752374857240567684) (26201099049974744774874645197999703946341584250838866624418174568704156826414503143245859426969443381934691704901306629180908203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (26201099049974744774874645197999703946341584250838866624418174568704156826414503143245859426969443381934691704901306629180908203125 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (26201099049974744774874645197999703946341584250838866624418174568704156826414503143245859426969443381934691704901306629180908203125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-3591138059734951329428534660235577668614809465765031653883483882424208189743465673297521475350255675756678457532752374857240567684 : Int) * (26201099049974744774874645197999703946341584250838866624418174568704156826414503143245859426969443381934691704901306629180908203125 : Int) = (-7182276119469902658857069320471155337229618931530063307766967764848416379486931346595042950700511351513356915065504749714481135368 : Int) * 1 * 26201099049974744774874645197999703946341584250838866624418174568704156826414503143245859426969443381934691704901306629180908203125 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G027082P07LogY * q11EdgeS005G027082P07LogH0)) = N3.frac (-7182276119469902658857069320471155337229618931530063307766967764848416379486931346595042950700511351513356915065504749714481135368) (26201099049974744774874645197999703946341584250838866624418174568704156826414503143245859426969443381934691704901306629180908203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (483851072025 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (164641946280045315694790446286281495325584397618249897685204244246248029812134794582691444440021004899566780518887950121460020542144775390625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (79662182207882386864503915143345481564204037197204069699332639559627047308645579712638417902099889034173164212141820427123159897495271265506744384765625 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (65904741863 : Int) * (6714287907826427576621621125982186346523257683844996299077607093483571367690088937680287135359025223984389513217256027379001918881 : Int) * (79662182207882386864503915143345481564204037197204069699332639559627047308645579712638417902099889034173164212141820427123159897495271265506744384765625 : Int) = (442503411359163046846712593932443393503978365179635746394900040499772480418953170021331217679556297213996947210227485121593981930433970815303 : Int) * 483851072025 * 164641946280045315694790446286281495325584397618249897685204244246248029812134794582691444440021004899566780518887950121460020542144775390625 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G027082P07LogY) * q11EdgeS005G027082P07LogP6) = N3.frac (442503411359163046846712593932443393503978365179635746394900040499772480418953170021331217679556297213996947210227485121593981930433970815303) (79662182207882386864503915143345481564204037197204069699332639559627047308645579712638417902099889034173164212141820427123159897495271265506744384765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (483851072025 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (483851072025 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (234111859899741737600625 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-65904741863 : Int) * (-65904741863 : Int) * (234111859899741737600625 : Int) = (4343435000028664710769 : Int) * 483851072025 * 483851072025 := by decide +kernel
  have hBridge37 : (q11EdgeS005G027082P07LogY * q11EdgeS005G027082P07LogY) = N3.frac (4343435000028664710769) (234111859899741737600625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G027082P07LogY ^ 2) = (q11EdgeS005G027082P07LogY * q11EdgeS005G027082P07LogY) := pow_two q11EdgeS005G027082P07LogY
  have hBridge39 : (q11EdgeS005G027082P07LogY ^ 2) = N3.frac (4343435000028664710769) (234111859899741737600625) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (234111859899741737600625 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (234111859899741737600625 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 234111859899741737600625 - (4343435000028664710769 : Int) * 1) * (234111859899741737600625 : Int) = (229768424899713072889856 : Int) * 1 * 234111859899741737600625 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G027082P07LogY ^ 2)) = N3.frac (229768424899713072889856) (234111859899741737600625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (79662182207882386864503915143345481564204037197204069699332639559627047308645579712638417902099889034173164212141820427123159897495271265506744384765625 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (234111859899741737600625 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (78184224147455398520382420321250673514424682453807812269916311043844810247187702655046972861683174641290769162297377753145438371840000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (229768424899713072889856 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (442503411359163046846712593932443393503978365179635746394900040499772480418953170021331217679556297213996947210227485121593981930433970815303 : Int) * 234111859899741737600625 * (78184224147455398520382420321250673514424682453807812269916311043844810247187702655046972861683174641290769162297377753145438371840000000000000000000000 : Int) = (442503411359163046846712593932443393503978365179635746394900040499772480418953170021331217679556297213996947210227485121593981930433970815303 : Int) * 79662182207882386864503915143345481564204037197204069699332639559627047308645579712638417902099889034173164212141820427123159897495271265506744384765625 * (229768424899713072889856 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G027082P07LogY) * q11EdgeS005G027082P07LogP6) / ((1 : Rat) - (q11EdgeS005G027082P07LogY ^ 2))) = N3.frac (442503411359163046846712593932443393503978365179635746394900040499772480418953170021331217679556297213996947210227485121593981930433970815303) (78184224147455398520382420321250673514424682453807812269916311043844810247187702655046972861683174641290769162297377753145438371840000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (78184224147455398520382420321250673514424682453807812269916311043844810247187702655046972861683174641290769162297377753145438371840000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (39092112073727699260191210160625336757212341226903906134958155521922405123593851327523486430841587320645384581148688876572719185920000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (442503411359163046846712593932443393503978365179635746394900040499772480418953170021331217679556297213996947210227485121593981930433970815303 : Int) * (39092112073727699260191210160625336757212341226903906134958155521922405123593851327523486430841587320645384581148688876572719185920000000000000000000000 : Int) = (442503411359163046846712593932443393503978365179635746394900040499772480418953170021331217679556297213996947210227485121593981930433970815303 : Int) * 1 * 78184224147455398520382420321250673514424682453807812269916311043844810247187702655046972861683174641290769162297377753145438371840000000000000000000000 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G027082P07LogY) * q11EdgeS005G027082P07LogP6) / ((1 : Rat) - (q11EdgeS005G027082P07LogY ^ 2)))) = N3.frac (442503411359163046846712593932443393503978365179635746394900040499772480418953170021331217679556297213996947210227485121593981930433970815303) (39092112073727699260191210160625336757212341226903906134958155521922405123593851327523486430841587320645384581148688876572719185920000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G027082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G027082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G027082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G027082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((835892660325 : Int) * 274877906944 - (208973165081 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge71 : (q11EdgeS005G027082P07LogUp - q11EdgeS005G027082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (835892660324 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (208973165081 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 274877906944 * (835892660324 : Int) = (1 : Int) * 1099511627776 * (208973165081 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G027082P07LogUp - q11EdgeS005G027082P07LogDown) / q11EdgeS005G027082P07LogDown) = N3.frac (1) (835892660324) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (26201099049974744774874645197999703946341584250838866624418174568704156826414503143245859426969443381934691704901306629180908203125 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (39092112073727699260191210160625336757212341226903906134958155521922405123593851327523486430841587320645384581148688876572719185920000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (602018525935406568606944636473630186061070054894320154478355595037605038903345310443861691034960444737938922549689808699219875463168000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-7182276119469902658857069320471155337229618931530063307766967764848416379486931346595042950700511351513356915065504749714481135368 : Int) * 39092112073727699260191210160625336757212341226903906134958155521922405123593851327523486430841587320645384581148688876572719185920000000000000000000000 - (442503411359163046846712593932443393503978365179635746394900040499772480418953170021331217679556297213996947210227485121593981930433970815303 : Int) * 26201099049974744774874645197999703946341584250838866624418174568704156826414503143245859426969443381934691704901306629180908203125) * (602018525935406568606944636473630186061070054894320154478355595037605038903345310443861691034960444737938922549689808699219875463168000000000000000000000 : Int) = (-165026027123356849250000619954607358639800628370307604512557775045395387928048828856811676466089681025636586307456684127508390376869823299920728719558367 : Int) * 26201099049974744774874645197999703946341584250838866624418174568704156826414503143245859426969443381934691704901306629180908203125 * 39092112073727699260191210160625336757212341226903906134958155521922405123593851327523486430841587320645384581148688876572719185920000000000000000000000 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G027082P07LogY * q11EdgeS005G027082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G027082P07LogY) * q11EdgeS005G027082P07LogP6) / ((1 : Rat) - (q11EdgeS005G027082P07LogY ^ 2))))) = N3.frac (-165026027123356849250000619954607358639800628370307604512557775045395387928048828856811676466089681025636586307456684127508390376869823299920728719558367) (602018525935406568606944636473630186061070054894320154478355595037605038903345310443861691034960444737938922549689808699219875463168000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G027082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (602018525935406568606944636473630186061070054894320154478355595037605038903345310443861691034960444737938922549689808699219875463168000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (602018525935406568606944636473630186061070054894320154478355595037605038903345310443861691034960444737938922549689808699219875463168000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-165026027123356849250000619954607358639800628370307604512557775045395387928048828856811676466089681025636586307456684127508390376869823299920728719558367 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 602018525935406568606944636473630186061070054894320154478355595037605038903345310443861691034960444737938922549689808699219875463168000000000000000000000) * (602018525935406568606944636473630186061070054894320154478355595037605038903345310443861691034960444737938922549689808699219875463168000000000000000000000 : Int) = (252261416773624525713047053647524402316520826257332760927192050827384600634280168902947615197708488850935398063240356113028992989832481219059083227494689 : Int) * 602018525935406568606944636473630186061070054894320154478355595037605038903345310443861691034960444737938922549689808699219875463168000000000000000000000 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G027082P07LogY * q11EdgeS005G027082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G027082P07LogY) * q11EdgeS005G027082P07LogP6) / ((1 : Rat) - (q11EdgeS005G027082P07LogY ^ 2))))) + ((q11EdgeS005G027082P07LogK : Rat) * L2.lo)) = N3.frac (252261416773624525713047053647524402316520826257332760927192050827384600634280168902947615197708488850935398063240356113028992989832481219059083227494689) (602018525935406568606944636473630186061070054894320154478355595037605038903345310443861691034960444737938922549689808699219875463168000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (26201099049974744774874645197999703946341584250838866624418174568704156826414503143245859426969443381934691704901306629180908203125 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (39092112073727699260191210160625336757212341226903906134958155521922405123593851327523486430841587320645384581148688876572719185920000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (1003364209892344281011574394122716976768450091490533590797259325062675064838908850739769485058267407896564870916149681165366459105280000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-7182276119469902658857069320471155337229618931530063307766967764848416379486931346595042950700511351513356915065504749714481135368 : Int) * 39092112073727699260191210160625336757212341226903906134958155521922405123593851327523486430841587320645384581148688876572719185920000000000000000000000 + (442503411359163046846712593932443393503978365179635746394900040499772480418953170021331217679556297213996947210227485121593981930433970815303 : Int) * 26201099049974744774874645197999703946341584250838866624418174568704156826414503143245859426969443381934691704901306629180908203125) * (1003364209892344281011574394122716976768450091490533590797259325062675064838908850739769485058267407896564870916149681165366459105280000000000000000000000 : Int) = (-275043378516212906966897330186214351244468953083975118108374990094054111134426394099846531382387799201843753922109296922388973058541214427438937364078391 : Int) * 26201099049974744774874645197999703946341584250838866624418174568704156826414503143245859426969443381934691704901306629180908203125 * 39092112073727699260191210160625336757212341226903906134958155521922405123593851327523486430841587320645384581148688876572719185920000000000000000000000 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G027082P07LogY * q11EdgeS005G027082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G027082P07LogY) * q11EdgeS005G027082P07LogP6) / ((1 : Rat) - (q11EdgeS005G027082P07LogY ^ 2))))) = N3.frac (-275043378516212906966897330186214351244468953083975118108374990094054111134426394099846531382387799201843753922109296922388973058541214427438937364078391) (1003364209892344281011574394122716976768450091490533590797259325062675064838908850739769485058267407896564870916149681165366459105280000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1003364209892344281011574394122716976768450091490533590797259325062675064838908850739769485058267407896564870916149681165366459105280000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (835892660324 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (1003364209892344281011574394122716976768450091490533590797259325062675064838908850739769485058267407896564870916149681165366459105280000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-275043378516212906966897330186214351244468953083975118108374990094054111134426394099846531382387799201843753922109296922388973058541214427438937364078391 : Int) * 835892660324 + (1 : Int) * 1003364209892344281011574394122716976768450091490533590797259325062675064838908850739769485058267407896564870916149681165366459105280000000000000000000000) * (1003364209892344281011574394122716976768450091490533590797259325062675064838908850739769485058267407896564870916149681165366459105280000000000000000000000 : Int) = (-275043378515012556422482416069584660752468823237924779514218386438399903403219959340713673356357610726897118618464143449531441379821214427438937364078391 : Int) * 1003364209892344281011574394122716976768450091490533590797259325062675064838908850739769485058267407896564870916149681165366459105280000000000000000000000 * 835892660324 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G027082P07LogY * q11EdgeS005G027082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G027082P07LogY) * q11EdgeS005G027082P07LogP6) / ((1 : Rat) - (q11EdgeS005G027082P07LogY ^ 2))))) + ((q11EdgeS005G027082P07LogUp - q11EdgeS005G027082P07LogDown) / q11EdgeS005G027082P07LogDown)) = N3.frac (-275043378515012556422482416069584660752468823237924779514218386438399903403219959340713673356357610726897118618464143449531441379821214427438937364078391) (1003364209892344281011574394122716976768450091490533590797259325062675064838908850739769485058267407896564870916149681165366459105280000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G027082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1003364209892344281011574394122716976768450091490533590797259325062675064838908850739769485058267407896564870916149681165366459105280000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (1003364209892344281011574394122716976768450091490533590797259325062675064838908850739769485058267407896564870916149681165366459105280000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-275043378515012556422482416069584660752468823237924779514218386438399903403219959340713673356357610726897118618464143449531441379821214427438937364078391 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 1003364209892344281011574394122716976768450091490533590797259325062675064838908850739769485058267407896564870916149681165366459105280000000000000000000000) * (1003364209892344281011574394122716976768450091490533590797259325062675064838908850739769485058267407896564870916149681165366459105280000000000000000000000 : Int) = (420435694646623068516933737477193951789078508868931879862133106774390611124792296250614487814811581251462624817755857692594095768932109452026115673448649 : Int) * 1003364209892344281011574394122716976768450091490533590797259325062675064838908850739769485058267407896564870916149681165366459105280000000000000000000000 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G027082P07LogY * q11EdgeS005G027082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G027082P07LogY) * q11EdgeS005G027082P07LogP6) / ((1 : Rat) - (q11EdgeS005G027082P07LogY ^ 2))))) + ((q11EdgeS005G027082P07LogUp - q11EdgeS005G027082P07LogDown) / q11EdgeS005G027082P07LogDown)) + ((q11EdgeS005G027082P07LogK : Rat) * L2.hi)) = N3.frac (420435694646623068516933737477193951789078508868931879862133106774390611124792296250614487814811581251462624817755857692594095768932109452026115673448649) (1003364209892344281011574394122716976768450091490533590797259325062675064838908850739769485058267407896564870916149681165366459105280000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (602018525935406568606944636473630186061070054894320154478355595037605038903345310443861691034960444737938922549689808699219875463168000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (460723962856 : Int) * 602018525935406568606944636473630186061070054894320154478355595037605038903345310443861691034960444737938922549689808699219875463168000000000000000000000 ≤ (252261416773624525713047053647524402316520826257332760927192050827384600634280168902947615197708488850935398063240356113028992989832481219059083227494689 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (252261416773624525713047053647524402316520826257332760927192050827384600634280168902947615197708488850935398063240356113028992989832481219059083227494689 : Int) * 1099511627776 < ((460723962856 : Int)+1) * 602018525935406568606944636473630186061070054894320154478355595037605038903345310443861691034960444737938922549689808699219875463168000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G027082P07LogY * q11EdgeS005G027082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G027082P07LogY) * q11EdgeS005G027082P07LogP6) / ((1 : Rat) - (q11EdgeS005G027082P07LogY ^ 2))))) + ((q11EdgeS005G027082P07LogK : Rat) * L2.lo))) = N3.frac (460723962856) 1099511627776 := root129_rdn_cert (460723962856 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1003364209892344281011574394122716976768450091490533590797259325062675064838908850739769485058267407896564870916149681165366459105280000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((460723962883 : Int)-1) * 1003364209892344281011574394122716976768450091490533590797259325062675064838908850739769485058267407896564870916149681165366459105280000000000000000000000 < (420435694646623068516933737477193951789078508868931879862133106774390611124792296250614487814811581251462624817755857692594095768932109452026115673448649 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (420435694646623068516933737477193951789078508868931879862133106774390611124792296250614487814811581251462624817755857692594095768932109452026115673448649 : Int) * 1099511627776 ≤ (460723962883 : Int) * 1003364209892344281011574394122716976768450091490533590797259325062675064838908850739769485058267407896564870916149681165366459105280000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G027082P07LogY * q11EdgeS005G027082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G027082P07LogY) * q11EdgeS005G027082P07LogP6) / ((1 : Rat) - (q11EdgeS005G027082P07LogY ^ 2))))) + ((q11EdgeS005G027082P07LogUp - q11EdgeS005G027082P07LogDown) / q11EdgeS005G027082P07LogDown)) + ((q11EdgeS005G027082P07LogK : Rat) * L2.hi))) = N3.frac (460723962883) 1099511627776 := root129_rup_cert (460723962883 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G027082P07LogPositive.lo = N3.frac (57590495357) (137438953472) := by simp only [q11EdgeS005G027082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G027082P07LogPositive.hi = N3.frac (460723962883) (1099511627776) := by simp only [q11EdgeS005G027082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (460723962856 : Int) * 137438953472 = (57590495357 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G027082P07LogY * q11EdgeS005G027082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G027082P07LogY) * q11EdgeS005G027082P07LogP6) / ((1 : Rat) - (q11EdgeS005G027082P07LogY ^ 2))))) + ((q11EdgeS005G027082P07LogK : Rat) * L2.lo))) = q11EdgeS005G027082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (460723962883 : Int) * 1099511627776 = (460723962883 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G027082P07LogY * q11EdgeS005G027082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G027082P07LogY) * q11EdgeS005G027082P07LogP6) / ((1 : Rat) - (q11EdgeS005G027082P07LogY ^ 2))))) + ((q11EdgeS005G027082P07LogUp - q11EdgeS005G027082P07LogDown) / q11EdgeS005G027082P07LogDown)) + ((q11EdgeS005G027082P07LogK : Rat) * L2.hi))) = q11EdgeS005G027082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G027082P07LogValue : QI := ⟨((57590495357 : Rat) / 137438953472), ((460723962883 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G027082P07LogValue_exact : logI q11EdgeS005G027082P07LogArgument = q11EdgeS005G027082P07LogValue := by
  refine q11LogI082_exact q11EdgeS005G027082P07LogArgument q11EdgeS005G027082P07LogK q11EdgeS005G027082P07LogPositive q11EdgeS005G027082P07LogValue q11EdgeS005G027082P07LogK_exact q11EdgeS005G027082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G027082P07LogArgument = N3.frac (4462299744070940996825951950814898256986089) (2934796947088447474371622757535498562890625) := by simp only [q11EdgeS005G027082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (2934796947088447474371622757535498562890625 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 2934796947088447474371622757535498562890625 < (4462299744070940996825951950814898256986089 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G027082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G027082P07LogPositive.lo = N3.frac (57590495357) (137438953472) := by simp only [q11EdgeS005G027082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G027082P07LogPositive.hi = N3.frac (460723962883) (1099511627776) := by simp only [q11EdgeS005G027082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G027082P07LogValue.lo = N3.frac (57590495357) (137438953472) := by simp only [q11EdgeS005G027082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G027082P07LogValue.hi = N3.frac (460723962883) (1099511627776) := by simp only [q11EdgeS005G027082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (57590495357 : Int) * 137438953472 = (57590495357 : Int) * 137438953472 := by decide +kernel
  have hBridge16 : q11EdgeS005G027082P07LogPositive.lo = q11EdgeS005G027082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (460723962883 : Int) * 1099511627776 = (460723962883 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G027082P07LogPositive.hi = q11EdgeS005G027082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G027082P07AtanMagnitude : Rat := ((1785108131445363647533 : Rat) / 1129463900759375000000)
def q11EdgeS005G027082P07AtanReduced : Rat := ((1129463900759375000000 : Rat) / 1785108131445363647533)
def q11EdgeS005G027082P07AtanRatio : Rat := ((-837468791298590942599 : Rat) / 10528824228059579590132)
def q11EdgeS005G027082P07AtanDown : Rat := ((-87455793163 : Rat) / 1099511627776)
def q11EdgeS005G027082P07AtanUp : Rat := ((-43727896581 : Rat) / 549755813888)
def q11EdgeS005G027082P07AtanIndex : Nat := 3
theorem q11EdgeS005G027082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G027082P07AtanArgument = q11EdgeS005G027082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS005G027082P07AtanArgument = N3.frac (-1785108131445363647533) (1129463900759375000000) := by simp only [q11EdgeS005G027082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1129463900759375000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-1785108131445363647533 : Int) * 1 < (0 : Int) * 1129463900759375000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G027082P07AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G027082P07AtanArgument) = N3.frac (1785108131445363647533) (1129463900759375000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-1785108131445363647533) (1129463900759375000000))
  have hBridge8 : q11EdgeS005G027082P07AtanMagnitude = N3.frac (1785108131445363647533) (1129463900759375000000) := by simp only [q11EdgeS005G027082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (1129463900759375000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1129463900759375000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1785108131445363647533 : Int) * 1129463900759375000000 = (1785108131445363647533 : Int) * 1129463900759375000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G027082P07AtanArgument) = q11EdgeS005G027082P07AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G027082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS005G027082P07AtanMagnitude = q11EdgeS005G027082P07AtanReduced := by
  have hBridge1 : q11EdgeS005G027082P07AtanMagnitude = N3.frac (1785108131445363647533) (1129463900759375000000) := by simp only [q11EdgeS005G027082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1129463900759375000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 1129463900759375000000 < (1785108131445363647533 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G027082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1129463900759375000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1785108131445363647533 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1785108131445363647533 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 1129463900759375000000 * (1785108131445363647533 : Int) = (1129463900759375000000 : Int) * 1 * (1785108131445363647533 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G027082P07AtanMagnitude) = N3.frac (1129463900759375000000) (1785108131445363647533) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G027082P07AtanReduced = N3.frac (1129463900759375000000) (1785108131445363647533) := by simp only [q11EdgeS005G027082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (1785108131445363647533 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1785108131445363647533 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1129463900759375000000 : Int) * 1785108131445363647533 = (1129463900759375000000 : Int) * 1785108131445363647533 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G027082P07AtanMagnitude) = q11EdgeS005G027082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G027082P07AtanIndex_exact : atIdx q11EdgeS005G027082P07AtanReduced = q11EdgeS005G027082P07AtanIndex := by
  have hBridge1 : q11EdgeS005G027082P07AtanReduced = N3.frac (1129463900759375000000) (1785108131445363647533) := by simp only [q11EdgeS005G027082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (1785108131445363647533 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 1785108131445363647533 ≤ (1129463900759375000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G027082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (1785108131445363647533 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 1785108131445363647533 ≤ (1129463900759375000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G027082P07AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (1785108131445363647533 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 1785108131445363647533 ≤ (1129463900759375000000 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G027082P07AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G027082P07AtanIndex]
theorem q11EdgeS005G027082P07AtanRatio_exact : (q11EdgeS005G027082P07AtanReduced - (q11EdgeS005G027082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS005G027082P07AtanReduced * ((q11EdgeS005G027082P07AtanIndex : Rat) / 4)) = q11EdgeS005G027082P07AtanRatio := by
  have hBridge1 : q11EdgeS005G027082P07AtanReduced = N3.frac (1129463900759375000000) (1785108131445363647533) := by simp only [q11EdgeS005G027082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G027082P07AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G027082P07AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G027082P07AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G027082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1785108131445363647533 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7140432525781454590132 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((1129463900759375000000 : Int) * 4 - (3 : Int) * 1785108131445363647533) * (7140432525781454590132 : Int) = (-837468791298590942599 : Int) * 1785108131445363647533 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G027082P07AtanReduced - ((q11EdgeS005G027082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (-837468791298590942599) (7140432525781454590132) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1785108131445363647533 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1785108131445363647533 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1129463900759375000000 : Int) * (3 : Int) * (1785108131445363647533 : Int) = (847097925569531250000 : Int) * 1785108131445363647533 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G027082P07AtanReduced * ((q11EdgeS005G027082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (847097925569531250000) (1785108131445363647533) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1785108131445363647533 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1785108131445363647533 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1785108131445363647533 + (847097925569531250000 : Int) * 1) * (1785108131445363647533 : Int) = (2632206057014894897533 : Int) * 1 * 1785108131445363647533 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G027082P07AtanReduced * ((q11EdgeS005G027082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2632206057014894897533) (1785108131445363647533) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (7140432525781454590132 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1785108131445363647533 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (10528824228059579590132 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2632206057014894897533 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-837468791298590942599 : Int) * 1785108131445363647533 * (10528824228059579590132 : Int) = (-837468791298590942599 : Int) * 7140432525781454590132 * (2632206057014894897533 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G027082P07AtanReduced - ((q11EdgeS005G027082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G027082P07AtanReduced * ((q11EdgeS005G027082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-837468791298590942599) (10528824228059579590132) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G027082P07AtanRatio = N3.frac (-837468791298590942599) (10528824228059579590132) := by simp only [q11EdgeS005G027082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (10528824228059579590132 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (10528824228059579590132 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-837468791298590942599 : Int) * 10528824228059579590132 = (-837468791298590942599 : Int) * 10528824228059579590132 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G027082P07AtanReduced - ((q11EdgeS005G027082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G027082P07AtanReduced * ((q11EdgeS005G027082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G027082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G027082P07AtanDown_exact : rdn q11EdgeS005G027082P07AtanRatio = q11EdgeS005G027082P07AtanDown := by
  have hBridge1 : q11EdgeS005G027082P07AtanRatio = N3.frac (-837468791298590942599) (10528824228059579590132) := by simp only [q11EdgeS005G027082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (10528824228059579590132 : Nat) := by decide +kernel
  have hInt3 : (-87455793163 : Int) * 10528824228059579590132 ≤ (-837468791298590942599 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-837468791298590942599 : Int) * 1099511627776 < ((-87455793163 : Int)+1) * 10528824228059579590132 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G027082P07AtanRatio) = N3.frac (-87455793163) 1099511627776 := root129_rdn_cert (-87455793163 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G027082P07AtanDown = N3.frac (-87455793163) (1099511627776) := by simp only [q11EdgeS005G027082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-87455793163 : Int) * 1099511627776 = (-87455793163 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G027082P07AtanRatio) = q11EdgeS005G027082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G027082P07AtanUp_exact : rup q11EdgeS005G027082P07AtanRatio = q11EdgeS005G027082P07AtanUp := by
  have hBridge1 : q11EdgeS005G027082P07AtanRatio = N3.frac (-837468791298590942599) (10528824228059579590132) := by simp only [q11EdgeS005G027082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (10528824228059579590132 : Nat) := by decide +kernel
  have hInt3 : ((-87455793162 : Int)-1) * 10528824228059579590132 < (-837468791298590942599 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-837468791298590942599 : Int) * 1099511627776 ≤ (-87455793162 : Int) * 10528824228059579590132 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G027082P07AtanRatio) = N3.frac (-87455793162) 1099511627776 := root129_rup_cert (-87455793162 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G027082P07AtanUp = N3.frac (-43727896581) (549755813888) := by simp only [q11EdgeS005G027082P07AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-87455793162 : Int) * 549755813888 = (-43727896581 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G027082P07AtanRatio) = q11EdgeS005G027082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G027082P07AtanH0 : Rat := ((8928697748340510051949599558649846333422853757300618971189872544847481928498144645162057751524446090871735425024519435740413 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G027082P07AtanH1 : Rat := ((2457742106569230430167224162756469110549662745696932588718732123043885859079670627398151108959137883 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G027082P07AtanH2 : Rat := ((1218918835324409345182315100283353464242082379138100893330942761743411312013 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G027082P07AtanH3 : Rat := ((143980367992777234853451056515248101853636663710479 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G027082P07AtanH4 : Rat := ((13229347373940995983866815 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G027082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G027082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G027082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G027082P07AtanP1 : Rat := ((7648515757769437544569 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G027082P07AtanP2 : Rat := ((58499793296847393416918806682458371861395761 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G027082P07AtanP3 : Rat := ((447436590857192204285801867019841694193839256551095953344985172009 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G027082P07AtanP4 : Rat := ((3422225815773871223077000755880633856556137820839819536265811662869869418733319068769121 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G027082P07AtanP5 : Rat := ((26174948078591822227242992728085914773439049779604886343538438625300010462894617031713016878040935115408453849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G027082P07AtanP6 : Rat := ((200199502837906414455223620678334740657617206264964494834947607323951085692633290089077221506791910431731244005352328060079317096081 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G027082P07AtanH6_exact : hsum (-q11EdgeS005G027082P07AtanDown ^ 2) 6 0 = q11EdgeS005G027082P07AtanH6 := by
  have hBridge1 : q11EdgeS005G027082P07AtanDown = N3.frac (-87455793163) (1099511627776) := by simp only [q11EdgeS005G027082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-87455793163 : Int) * (-87455793163 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7648515757769437544569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G027082P07AtanDown * q11EdgeS005G027082P07AtanDown) = N3.frac (7648515757769437544569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P07AtanDown ^ 2) = (q11EdgeS005G027082P07AtanDown * q11EdgeS005G027082P07AtanDown) := pow_two q11EdgeS005G027082P07AtanDown
  have hBridge8 : (q11EdgeS005G027082P07AtanDown ^ 2) = N3.frac (7648515757769437544569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082P07AtanDown ^ 2)) = N3.frac (-7648515757769437544569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7648515757769437544569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082P07AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G027082P07AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G027082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G027082P07AtanH5_exact : hsum (-q11EdgeS005G027082P07AtanDown ^ 2) 5 1 = q11EdgeS005G027082P07AtanH5 := by
  have hBridge1 : q11EdgeS005G027082P07AtanDown = N3.frac (-87455793163) (1099511627776) := by simp only [q11EdgeS005G027082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-87455793163 : Int) * (-87455793163 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7648515757769437544569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G027082P07AtanDown * q11EdgeS005G027082P07AtanDown) = N3.frac (7648515757769437544569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P07AtanDown ^ 2) = (q11EdgeS005G027082P07AtanDown * q11EdgeS005G027082P07AtanDown) := pow_two q11EdgeS005G027082P07AtanDown
  have hBridge8 : (q11EdgeS005G027082P07AtanDown ^ 2) = N3.frac (7648515757769437544569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082P07AtanDown ^ 2)) = N3.frac (-7648515757769437544569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7648515757769437544569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082P07AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G027082P07AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G027082P07AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G027082P07AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-7648515757769437544569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G027082P07AtanDown ^ 2)) * q11EdgeS005G027082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G027082P07AtanDown ^ 2)) * q11EdgeS005G027082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G027082P07AtanDown ^ 2)) * q11EdgeS005G027082P07AtanH6)) = q11EdgeS005G027082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G027082P07AtanDown ^ 2) 5 0 q11EdgeS005G027082P07AtanH6 q11EdgeS005G027082P07AtanH5 q11EdgeS005G027082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b8e127af14683e92 : q11EdgeS005G027082P07AtanH4 = N3.frac (13229347373940995983866815) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G027082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P07AtanH4_exact : hsum (-q11EdgeS005G027082P07AtanDown ^ 2) 4 2 = q11EdgeS005G027082P07AtanH4 := by
  have hBridge1 : q11EdgeS005G027082P07AtanDown = N3.frac (-87455793163) (1099511627776) := by simp only [q11EdgeS005G027082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-87455793163 : Int) * (-87455793163 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7648515757769437544569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G027082P07AtanDown * q11EdgeS005G027082P07AtanDown) = N3.frac (7648515757769437544569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P07AtanDown ^ 2) = (q11EdgeS005G027082P07AtanDown * q11EdgeS005G027082P07AtanDown) := pow_two q11EdgeS005G027082P07AtanDown
  have hBridge8 : (q11EdgeS005G027082P07AtanDown ^ 2) = N3.frac (7648515757769437544569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082P07AtanDown ^ 2)) = N3.frac (-7648515757769437544569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7648515757769437544569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082P07AtanH4 = N3.frac (13229347373940995983866815) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b8e127af14683e92
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G027082P07AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G027082P07AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7648515757769437544569 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-7648515757769437544569 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G027082P07AtanDown ^ 2)) * q11EdgeS005G027082P07AtanH5) = N3.frac (-7648515757769437544569) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-7648515757769437544569 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13229347373940995983866815 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G027082P07AtanDown ^ 2)) * q11EdgeS005G027082P07AtanH5)) = N3.frac (13229347373940995983866815) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13229347373940995983866815 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13229347373940995983866815 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G027082P07AtanDown ^ 2)) * q11EdgeS005G027082P07AtanH5)) = q11EdgeS005G027082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G027082P07AtanDown ^ 2) 4 1 q11EdgeS005G027082P07AtanH5 q11EdgeS005G027082P07AtanH4 q11EdgeS005G027082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9beb3c89b0759c8e : q11EdgeS005G027082P07AtanH3 = N3.frac (143980367992777234853451056515248101853636663710479) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G027082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P07AtanH3_exact : hsum (-q11EdgeS005G027082P07AtanDown ^ 2) 3 3 = q11EdgeS005G027082P07AtanH3 := by
  have hBridge1 : q11EdgeS005G027082P07AtanDown = N3.frac (-87455793163) (1099511627776) := by simp only [q11EdgeS005G027082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-87455793163 : Int) * (-87455793163 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7648515757769437544569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G027082P07AtanDown * q11EdgeS005G027082P07AtanDown) = N3.frac (7648515757769437544569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P07AtanDown ^ 2) = (q11EdgeS005G027082P07AtanDown * q11EdgeS005G027082P07AtanDown) := pow_two q11EdgeS005G027082P07AtanDown
  have hBridge8 : (q11EdgeS005G027082P07AtanDown ^ 2) = N3.frac (7648515757769437544569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082P07AtanDown ^ 2)) = N3.frac (-7648515757769437544569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7648515757769437544569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082P07AtanH3 = N3.frac (143980367992777234853451056515248101853636663710479) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9beb3c89b0759c8e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G027082P07AtanH4 = N3.frac (13229347373940995983866815) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b8e127af14683e92
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-7648515757769437544569 : Int) * (13229347373940995983866815 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-101184871854593435530534560523416727471522577735 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G027082P07AtanDown ^ 2)) * q11EdgeS005G027082P07AtanH4) = N3.frac (-101184871854593435530534560523416727471522577735) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-101184871854593435530534560523416727471522577735 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143980367992777234853451056515248101853636663710479 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G027082P07AtanDown ^ 2)) * q11EdgeS005G027082P07AtanH4)) = N3.frac (143980367992777234853451056515248101853636663710479) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143980367992777234853451056515248101853636663710479 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143980367992777234853451056515248101853636663710479 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G027082P07AtanDown ^ 2)) * q11EdgeS005G027082P07AtanH4)) = q11EdgeS005G027082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G027082P07AtanDown ^ 2) 3 2 q11EdgeS005G027082P07AtanH4 q11EdgeS005G027082P07AtanH3 q11EdgeS005G027082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_65b64c23c7d4506e : q11EdgeS005G027082P07AtanH2 = N3.frac (1218918835324409345182315100283353464242082379138100893330942761743411312013) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G027082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P07AtanH2_exact : hsum (-q11EdgeS005G027082P07AtanDown ^ 2) 2 4 = q11EdgeS005G027082P07AtanH2 := by
  have hBridge1 : q11EdgeS005G027082P07AtanDown = N3.frac (-87455793163) (1099511627776) := by simp only [q11EdgeS005G027082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-87455793163 : Int) * (-87455793163 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7648515757769437544569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G027082P07AtanDown * q11EdgeS005G027082P07AtanDown) = N3.frac (7648515757769437544569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P07AtanDown ^ 2) = (q11EdgeS005G027082P07AtanDown * q11EdgeS005G027082P07AtanDown) := pow_two q11EdgeS005G027082P07AtanDown
  have hBridge8 : (q11EdgeS005G027082P07AtanDown ^ 2) = N3.frac (7648515757769437544569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082P07AtanDown ^ 2)) = N3.frac (-7648515757769437544569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7648515757769437544569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082P07AtanH2 = N3.frac (1218918835324409345182315100283353464242082379138100893330942761743411312013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_65b64c23c7d4506e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G027082P07AtanH3 = N3.frac (143980367992777234853451056515248101853636663710479) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9beb3c89b0759c8e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-7648515757769437544569 : Int) * (143980367992777234853451056515248101853636663710479 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1101236113402199043782013546297813445272792279340608929466067150474838551 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G027082P07AtanDown ^ 2)) * q11EdgeS005G027082P07AtanH3) = N3.frac (-1101236113402199043782013546297813445272792279340608929466067150474838551) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1101236113402199043782013546297813445272792279340608929466067150474838551 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1218918835324409345182315100283353464242082379138100893330942761743411312013 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G027082P07AtanDown ^ 2)) * q11EdgeS005G027082P07AtanH3)) = N3.frac (1218918835324409345182315100283353464242082379138100893330942761743411312013) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1218918835324409345182315100283353464242082379138100893330942761743411312013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1218918835324409345182315100283353464242082379138100893330942761743411312013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G027082P07AtanDown ^ 2)) * q11EdgeS005G027082P07AtanH3)) = q11EdgeS005G027082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G027082P07AtanDown ^ 2) 2 3 q11EdgeS005G027082P07AtanH3 q11EdgeS005G027082P07AtanH2 q11EdgeS005G027082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_727903ad4e5cc1ad : q11EdgeS005G027082P07AtanH1 = N3.frac (2457742106569230430167224162756469110549662745696932588718732123043885859079670627398151108959137883) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G027082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P07AtanH1_exact : hsum (-q11EdgeS005G027082P07AtanDown ^ 2) 1 5 = q11EdgeS005G027082P07AtanH1 := by
  have hBridge1 : q11EdgeS005G027082P07AtanDown = N3.frac (-87455793163) (1099511627776) := by simp only [q11EdgeS005G027082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-87455793163 : Int) * (-87455793163 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7648515757769437544569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G027082P07AtanDown * q11EdgeS005G027082P07AtanDown) = N3.frac (7648515757769437544569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P07AtanDown ^ 2) = (q11EdgeS005G027082P07AtanDown * q11EdgeS005G027082P07AtanDown) := pow_two q11EdgeS005G027082P07AtanDown
  have hBridge8 : (q11EdgeS005G027082P07AtanDown ^ 2) = N3.frac (7648515757769437544569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082P07AtanDown ^ 2)) = N3.frac (-7648515757769437544569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7648515757769437544569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082P07AtanH1 = N3.frac (2457742106569230430167224162756469110549662745696932588718732123043885859079670627398151108959137883) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_727903ad4e5cc1ad
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G027082P07AtanH2 = N3.frac (1218918835324409345182315100283353464242082379138100893330942761743411312013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_65b64c23c7d4506e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-7648515757769437544569 : Int) * (1218918835324409345182315100283353464242082379138100893330942761743411312013 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-9322919919420714999025907869363581816460977625001360570100933990777924196969207878370101452607397 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G027082P07AtanDown ^ 2)) * q11EdgeS005G027082P07AtanH2) = N3.frac (-9322919919420714999025907869363581816460977625001360570100933990777924196969207878370101452607397) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-9322919919420714999025907869363581816460977625001360570100933990777924196969207878370101452607397 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2457742106569230430167224162756469110549662745696932588718732123043885859079670627398151108959137883 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G027082P07AtanDown ^ 2)) * q11EdgeS005G027082P07AtanH2)) = N3.frac (2457742106569230430167224162756469110549662745696932588718732123043885859079670627398151108959137883) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2457742106569230430167224162756469110549662745696932588718732123043885859079670627398151108959137883 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2457742106569230430167224162756469110549662745696932588718732123043885859079670627398151108959137883 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G027082P07AtanDown ^ 2)) * q11EdgeS005G027082P07AtanH2)) = q11EdgeS005G027082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G027082P07AtanDown ^ 2) 1 4 q11EdgeS005G027082P07AtanH2 q11EdgeS005G027082P07AtanH1 q11EdgeS005G027082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_83dff46e92f24d13 : q11EdgeS005G027082P07AtanH0 = N3.frac (8928697748340510051949599558649846333422853757300618971189872544847481928498144645162057751524446090871735425024519435740413) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G027082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P07AtanH0_exact : hsum (-q11EdgeS005G027082P07AtanDown ^ 2) 0 6 = q11EdgeS005G027082P07AtanH0 := by
  have hBridge1 : q11EdgeS005G027082P07AtanDown = N3.frac (-87455793163) (1099511627776) := by simp only [q11EdgeS005G027082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-87455793163 : Int) * (-87455793163 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7648515757769437544569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G027082P07AtanDown * q11EdgeS005G027082P07AtanDown) = N3.frac (7648515757769437544569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P07AtanDown ^ 2) = (q11EdgeS005G027082P07AtanDown * q11EdgeS005G027082P07AtanDown) := pow_two q11EdgeS005G027082P07AtanDown
  have hBridge8 : (q11EdgeS005G027082P07AtanDown ^ 2) = N3.frac (7648515757769437544569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082P07AtanDown ^ 2)) = N3.frac (-7648515757769437544569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7648515757769437544569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082P07AtanH0 = N3.frac (8928697748340510051949599558649846333422853757300618971189872544847481928498144645162057751524446090871735425024519435740413) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_83dff46e92f24d13
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G027082P07AtanH1 = N3.frac (2457742106569230430167224162756469110549662745696932588718732123043885859079670627398151108959137883) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_727903ad4e5cc1ad
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-7648515757769437544569 : Int) * (2457742106569230430167224162756469110549662745696932588718732123043885859079670627398151108959137883 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-18798079230628211208160372340589811129576814852640500768362125565862081790210094229663397591231495053669065861050628807427 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G027082P07AtanDown ^ 2)) * q11EdgeS005G027082P07AtanH1) = N3.frac (-18798079230628211208160372340589811129576814852640500768362125565862081790210094229663397591231495053669065861050628807427) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-18798079230628211208160372340589811129576814852640500768362125565862081790210094229663397591231495053669065861050628807427 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8928697748340510051949599558649846333422853757300618971189872544847481928498144645162057751524446090871735425024519435740413 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G027082P07AtanDown ^ 2)) * q11EdgeS005G027082P07AtanH1)) = N3.frac (8928697748340510051949599558649846333422853757300618971189872544847481928498144645162057751524446090871735425024519435740413) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8928697748340510051949599558649846333422853757300618971189872544847481928498144645162057751524446090871735425024519435740413 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8928697748340510051949599558649846333422853757300618971189872544847481928498144645162057751524446090871735425024519435740413 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G027082P07AtanDown ^ 2)) * q11EdgeS005G027082P07AtanH1)) = q11EdgeS005G027082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G027082P07AtanDown ^ 2) 0 5 q11EdgeS005G027082P07AtanH1 q11EdgeS005G027082P07AtanH0 q11EdgeS005G027082P07AtanH1_exact hBridge33
theorem q11EdgeS005G027082P07AtanP0_exact : (q11EdgeS005G027082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G027082P07AtanP0 := by
  have hBridge1 : q11EdgeS005G027082P07AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G027082P07AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G027082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_cee9000f654348fe : q11EdgeS005G027082P07AtanP1 = N3.frac (7648515757769437544569) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G027082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P07AtanP1_exact : (q11EdgeS005G027082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G027082P07AtanP1 := by
  have hBridge1 : q11EdgeS005G027082P07AtanP1 = N3.frac (7648515757769437544569) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cee9000f654348fe
  have hBridge2 : q11EdgeS005G027082P07AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G027082P07AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082P07AtanDown = N3.frac (-87455793163) (1099511627776) := by simp only [q11EdgeS005G027082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-87455793163 : Int) * (-87455793163 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7648515757769437544569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G027082P07AtanDown * q11EdgeS005G027082P07AtanDown) = N3.frac (7648515757769437544569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P07AtanDown ^ 2) = (q11EdgeS005G027082P07AtanDown * q11EdgeS005G027082P07AtanDown) := pow_two q11EdgeS005G027082P07AtanDown
  have hBridge10 : (q11EdgeS005G027082P07AtanDown ^ 2) = N3.frac (7648515757769437544569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (7648515757769437544569 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7648515757769437544569 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G027082P07AtanP0 * (q11EdgeS005G027082P07AtanDown ^ 2)) = N3.frac (7648515757769437544569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7648515757769437544569 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (7648515757769437544569 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G027082P07AtanP0 * (q11EdgeS005G027082P07AtanDown ^ 2)) = q11EdgeS005G027082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P07AtanDown ^ 2) 0 q11EdgeS005G027082P07AtanP0 q11EdgeS005G027082P07AtanP1 q11EdgeS005G027082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_8894c35d9251081f : q11EdgeS005G027082P07AtanP2 = N3.frac (58499793296847393416918806682458371861395761) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G027082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P07AtanP2_exact : (q11EdgeS005G027082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G027082P07AtanP2 := by
  have hBridge1 : q11EdgeS005G027082P07AtanP2 = N3.frac (58499793296847393416918806682458371861395761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8894c35d9251081f
  have hBridge2 : q11EdgeS005G027082P07AtanP1 = N3.frac (7648515757769437544569) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cee9000f654348fe
  have hBridge3 : q11EdgeS005G027082P07AtanDown = N3.frac (-87455793163) (1099511627776) := by simp only [q11EdgeS005G027082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-87455793163 : Int) * (-87455793163 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7648515757769437544569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G027082P07AtanDown * q11EdgeS005G027082P07AtanDown) = N3.frac (7648515757769437544569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P07AtanDown ^ 2) = (q11EdgeS005G027082P07AtanDown * q11EdgeS005G027082P07AtanDown) := pow_two q11EdgeS005G027082P07AtanDown
  have hBridge10 : (q11EdgeS005G027082P07AtanDown ^ 2) = N3.frac (7648515757769437544569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7648515757769437544569 : Int) * (7648515757769437544569 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (58499793296847393416918806682458371861395761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G027082P07AtanP1 * (q11EdgeS005G027082P07AtanDown ^ 2)) = N3.frac (58499793296847393416918806682458371861395761) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (58499793296847393416918806682458371861395761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (58499793296847393416918806682458371861395761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G027082P07AtanP1 * (q11EdgeS005G027082P07AtanDown ^ 2)) = q11EdgeS005G027082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P07AtanDown ^ 2) 1 q11EdgeS005G027082P07AtanP1 q11EdgeS005G027082P07AtanP2 q11EdgeS005G027082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a24ba6d9f75f85ec : q11EdgeS005G027082P07AtanP3 = N3.frac (447436590857192204285801867019841694193839256551095953344985172009) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G027082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P07AtanP3_exact : (q11EdgeS005G027082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G027082P07AtanP3 := by
  have hBridge1 : q11EdgeS005G027082P07AtanP3 = N3.frac (447436590857192204285801867019841694193839256551095953344985172009) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a24ba6d9f75f85ec
  have hBridge2 : q11EdgeS005G027082P07AtanP2 = N3.frac (58499793296847393416918806682458371861395761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8894c35d9251081f
  have hBridge3 : q11EdgeS005G027082P07AtanDown = N3.frac (-87455793163) (1099511627776) := by simp only [q11EdgeS005G027082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-87455793163 : Int) * (-87455793163 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7648515757769437544569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G027082P07AtanDown * q11EdgeS005G027082P07AtanDown) = N3.frac (7648515757769437544569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P07AtanDown ^ 2) = (q11EdgeS005G027082P07AtanDown * q11EdgeS005G027082P07AtanDown) := pow_two q11EdgeS005G027082P07AtanDown
  have hBridge10 : (q11EdgeS005G027082P07AtanDown ^ 2) = N3.frac (7648515757769437544569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (58499793296847393416918806682458371861395761 : Int) * (7648515757769437544569 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (447436590857192204285801867019841694193839256551095953344985172009 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G027082P07AtanP2 * (q11EdgeS005G027082P07AtanDown ^ 2)) = N3.frac (447436590857192204285801867019841694193839256551095953344985172009) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (447436590857192204285801867019841694193839256551095953344985172009 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (447436590857192204285801867019841694193839256551095953344985172009 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G027082P07AtanP2 * (q11EdgeS005G027082P07AtanDown ^ 2)) = q11EdgeS005G027082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P07AtanDown ^ 2) 2 q11EdgeS005G027082P07AtanP2 q11EdgeS005G027082P07AtanP3 q11EdgeS005G027082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_19f1a761f3414267 : q11EdgeS005G027082P07AtanP4 = N3.frac (3422225815773871223077000755880633856556137820839819536265811662869869418733319068769121) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G027082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P07AtanP4_exact : (q11EdgeS005G027082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G027082P07AtanP4 := by
  have hBridge1 : q11EdgeS005G027082P07AtanP4 = N3.frac (3422225815773871223077000755880633856556137820839819536265811662869869418733319068769121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_19f1a761f3414267
  have hBridge2 : q11EdgeS005G027082P07AtanP3 = N3.frac (447436590857192204285801867019841694193839256551095953344985172009) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a24ba6d9f75f85ec
  have hBridge3 : q11EdgeS005G027082P07AtanDown = N3.frac (-87455793163) (1099511627776) := by simp only [q11EdgeS005G027082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-87455793163 : Int) * (-87455793163 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7648515757769437544569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G027082P07AtanDown * q11EdgeS005G027082P07AtanDown) = N3.frac (7648515757769437544569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P07AtanDown ^ 2) = (q11EdgeS005G027082P07AtanDown * q11EdgeS005G027082P07AtanDown) := pow_two q11EdgeS005G027082P07AtanDown
  have hBridge10 : (q11EdgeS005G027082P07AtanDown ^ 2) = N3.frac (7648515757769437544569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (447436590857192204285801867019841694193839256551095953344985172009 : Int) * (7648515757769437544569 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (3422225815773871223077000755880633856556137820839819536265811662869869418733319068769121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G027082P07AtanP3 * (q11EdgeS005G027082P07AtanDown ^ 2)) = N3.frac (3422225815773871223077000755880633856556137820839819536265811662869869418733319068769121) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3422225815773871223077000755880633856556137820839819536265811662869869418733319068769121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (3422225815773871223077000755880633856556137820839819536265811662869869418733319068769121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G027082P07AtanP3 * (q11EdgeS005G027082P07AtanDown ^ 2)) = q11EdgeS005G027082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P07AtanDown ^ 2) 3 q11EdgeS005G027082P07AtanP3 q11EdgeS005G027082P07AtanP4 q11EdgeS005G027082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_960f4a9e757a09fc : q11EdgeS005G027082P07AtanP5 = N3.frac (26174948078591822227242992728085914773439049779604886343538438625300010462894617031713016878040935115408453849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G027082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P07AtanP5_exact : (q11EdgeS005G027082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G027082P07AtanP5 := by
  have hBridge1 : q11EdgeS005G027082P07AtanP5 = N3.frac (26174948078591822227242992728085914773439049779604886343538438625300010462894617031713016878040935115408453849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_960f4a9e757a09fc
  have hBridge2 : q11EdgeS005G027082P07AtanP4 = N3.frac (3422225815773871223077000755880633856556137820839819536265811662869869418733319068769121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_19f1a761f3414267
  have hBridge3 : q11EdgeS005G027082P07AtanDown = N3.frac (-87455793163) (1099511627776) := by simp only [q11EdgeS005G027082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-87455793163 : Int) * (-87455793163 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7648515757769437544569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G027082P07AtanDown * q11EdgeS005G027082P07AtanDown) = N3.frac (7648515757769437544569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P07AtanDown ^ 2) = (q11EdgeS005G027082P07AtanDown * q11EdgeS005G027082P07AtanDown) := pow_two q11EdgeS005G027082P07AtanDown
  have hBridge10 : (q11EdgeS005G027082P07AtanDown ^ 2) = N3.frac (7648515757769437544569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3422225815773871223077000755880633856556137820839819536265811662869869418733319068769121 : Int) * (7648515757769437544569 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (26174948078591822227242992728085914773439049779604886343538438625300010462894617031713016878040935115408453849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G027082P07AtanP4 * (q11EdgeS005G027082P07AtanDown ^ 2)) = N3.frac (26174948078591822227242992728085914773439049779604886343538438625300010462894617031713016878040935115408453849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26174948078591822227242992728085914773439049779604886343538438625300010462894617031713016878040935115408453849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (26174948078591822227242992728085914773439049779604886343538438625300010462894617031713016878040935115408453849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G027082P07AtanP4 * (q11EdgeS005G027082P07AtanDown ^ 2)) = q11EdgeS005G027082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P07AtanDown ^ 2) 4 q11EdgeS005G027082P07AtanP4 q11EdgeS005G027082P07AtanP5 q11EdgeS005G027082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0a7498399244118d : q11EdgeS005G027082P07AtanP6 = N3.frac (200199502837906414455223620678334740657617206264964494834947607323951085692633290089077221506791910431731244005352328060079317096081) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G027082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P07AtanP6_exact : (q11EdgeS005G027082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G027082P07AtanP6 := by
  have hBridge1 : q11EdgeS005G027082P07AtanP6 = N3.frac (200199502837906414455223620678334740657617206264964494834947607323951085692633290089077221506791910431731244005352328060079317096081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0a7498399244118d
  have hBridge2 : q11EdgeS005G027082P07AtanP5 = N3.frac (26174948078591822227242992728085914773439049779604886343538438625300010462894617031713016878040935115408453849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_960f4a9e757a09fc
  have hBridge3 : q11EdgeS005G027082P07AtanDown = N3.frac (-87455793163) (1099511627776) := by simp only [q11EdgeS005G027082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-87455793163 : Int) * (-87455793163 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7648515757769437544569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G027082P07AtanDown * q11EdgeS005G027082P07AtanDown) = N3.frac (7648515757769437544569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P07AtanDown ^ 2) = (q11EdgeS005G027082P07AtanDown * q11EdgeS005G027082P07AtanDown) := pow_two q11EdgeS005G027082P07AtanDown
  have hBridge10 : (q11EdgeS005G027082P07AtanDown ^ 2) = N3.frac (7648515757769437544569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (26174948078591822227242992728085914773439049779604886343538438625300010462894617031713016878040935115408453849 : Int) * (7648515757769437544569 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (200199502837906414455223620678334740657617206264964494834947607323951085692633290089077221506791910431731244005352328060079317096081 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G027082P07AtanP5 * (q11EdgeS005G027082P07AtanDown ^ 2)) = N3.frac (200199502837906414455223620678334740657617206264964494834947607323951085692633290089077221506791910431731244005352328060079317096081) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (200199502837906414455223620678334740657617206264964494834947607323951085692633290089077221506791910431731244005352328060079317096081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (200199502837906414455223620678334740657617206264964494834947607323951085692633290089077221506791910431731244005352328060079317096081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G027082P07AtanP5 * (q11EdgeS005G027082P07AtanDown ^ 2)) = q11EdgeS005G027082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P07AtanDown ^ 2) 5 q11EdgeS005G027082P07AtanP5 q11EdgeS005G027082P07AtanP6 q11EdgeS005G027082P07AtanP5_exact hBridge19
def q11EdgeS005G027082P07AtanSeries : QI := ⟨((-12272123296130610381619080425426839629189530582648827277092770524610821172039602724921264306827118884504633672735215102470898118837116709883024171656384130373267 : Rat) / (45045 * 2 ^ 520)), ((-12272123295989869883528357670656208651330753358465440461124675536326918046752071303040230153385316585180904322085688192528259741645097659491242859837106402568557 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G027082P07AtanShifted : QI := ⟨((8318055243282675833546291989922128864505575779994702922460792450109873597916500932899502214864060388521230298431731897403018637909045666154138238565925632354910727514062982109 : Rat) / (4295825958251953125 * 2 ^ 520)), ((8318055243296097893391771493560484370941395127846522675602581490182446374841646866540987481529507242898753692077621610705355763054512821421560189077285929168396702641491670051 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G027082P07AtanPositive : QI := ⟨((14843317735164399036581197134304914085988037686085403882285200836490170779343054786067618466170380108587923133920231483704873452405219273985543582901329014975088217090654342109 : Rat) / (4295825958251953125 * 2 ^ 520)), ((14843317735177821096500401577909610447691229098884023237332789197044748482989338149547048906265351245627804978220531373386641422893949400952270629073244015553617783980714751011 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G027082P07AtanValue : QI := ⟨((-1106843929073 : Rat) / 1099511627776), ((-1106843929071 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_44a1b5848ad86d9b : q11EdgeS005G027082P07AtanSeries.lo = N3.frac (-12272123296130610381619080425426839629189530582648827277092770524610821172039602724921264306827118884504633672735215102470898118837116709883024171656384130373267) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G027082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0098affe3c627072 : q11EdgeS005G027082P07AtanSeries.hi = N3.frac (-12272123295989869883528357670656208651330753358465440461124675536326918046752071303040230153385316585180904322085688192528259741645097659491242859837106402568557) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G027082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P07AtanSeries_exact : atser q11EdgeS005G027082P07AtanRatio = q11EdgeS005G027082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G027082P07AtanRatio q11EdgeS005G027082P07AtanDown q11EdgeS005G027082P07AtanUp q11EdgeS005G027082P07AtanH0 q11EdgeS005G027082P07AtanP6 q11EdgeS005G027082P07AtanSeries
    q11EdgeS005G027082P07AtanDown_exact q11EdgeS005G027082P07AtanUp_exact q11EdgeS005G027082P07AtanH0_exact q11EdgeS005G027082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G027082P07AtanDown = N3.frac (-87455793163) (1099511627776) := by simp only [q11EdgeS005G027082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G027082P07AtanUp = N3.frac (-43727896581) (549755813888) := by simp only [q11EdgeS005G027082P07AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G027082P07AtanH0 = N3.frac (8928697748340510051949599558649846333422853757300618971189872544847481928498144645162057751524446090871735425024519435740413) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_83dff46e92f24d13
  have hBridge7 : q11EdgeS005G027082P07AtanP6 = N3.frac (200199502837906414455223620678334740657617206264964494834947607323951085692633290089077221506791910431731244005352328060079317096081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0a7498399244118d
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-87455793163 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G027082P07AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-87455793163 : Int) * (8928697748340510051949599558649846333422853757300618971189872544847481928498144645162057751524446090871735425024519435740413 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-780866343493811473597226563901957048477563032015680333956255349282513820920114093316548951332782805261422395693804265975587029088196319 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G027082P07AtanDown * q11EdgeS005G027082P07AtanH0) = N3.frac (-780866343493811473597226563901957048477563032015680333956255349282513820920114093316548951332782805261422395693804265975587029088196319) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G027082P07AtanDown) = N3.frac (87455793163) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-87455793163) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (87455793163 : Int) * (200199502837906414455223620678334740657617206264964494834947607323951085692633290089077221506791910431731244005352328060079317096081 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (17508606311527374898546990294956412834229816991538642633823959770065210086264225610838515329632728518399109707736776867762817793329149733894203 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G027082P07AtanDown) * q11EdgeS005G027082P07AtanP6) = N3.frac (17508606311527374898546990294956412834229816991538642633823959770065210086264225610838515329632728518399109707736776867762817793329149733894203) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (17508606311527374898546990294956412834229816991538642633823959770065210086264225610838515329632728518399109707736776867762817793329149733894203 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (17508606311527374898546990294956412834229816991538642633823959770065210086264225610838515329632728518399109707736776867762817793329149733894203 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G027082P07AtanDown) * q11EdgeS005G027082P07AtanP6) / (13 : Rat)) = N3.frac (17508606311527374898546990294956412834229816991538642633823959770065210086264225610838515329632728518399109707736776867762817793329149733894203) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-780866343493811473597226563901957048477563032015680333956255349282513820920114093316548951332782805261422395693804265975587029088196319 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (17508606311527374898546990294956412834229816991538642633823959770065210086264225610838515329632728518399109707736776867762817793329149733894203 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-12272123296130610381619080425426839629189530582648827277092770524610821172039602724921264306827118884504633672735215102470898118837116709883024171656384130373267 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G027082P07AtanDown * q11EdgeS005G027082P07AtanH0) - (((-q11EdgeS005G027082P07AtanDown) * q11EdgeS005G027082P07AtanP6) / (13 : Rat))) = N3.frac (-12272123296130610381619080425426839629189530582648827277092770524610821172039602724921264306827118884504633672735215102470898118837116709883024171656384130373267) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-780866343493811473597226563901957048477563032015680333956255349282513820920114093316548951332782805261422395693804265975587029088196319 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (17508606311527374898546990294956412834229816991538642633823959770065210086264225610838515329632728518399109707736776867762817793329149733894203 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-12272123296130489046977341540718792698546786534707886064461019161817368771998396173015366495743635773593399317926582596640623502973423113555716400648728243546477 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G027082P07AtanDown * q11EdgeS005G027082P07AtanH0) + (((-q11EdgeS005G027082P07AtanDown) * q11EdgeS005G027082P07AtanP6) / (13 : Rat))) = N3.frac (-12272123296130489046977341540718792698546786534707886064461019161817368771998396173015366495743635773593399317926582596640623502973423113555716400648728243546477) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-43727896581 : Int) * 1099511627776 - (-87455793163 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G027082P07AtanUp - q11EdgeS005G027082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-12272123296130489046977341540718792698546786534707886064461019161817368771998396173015366495743635773593399317926582596640623502973423113555716400648728243546477 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-12272123295989869883528357670656208651330753358465440461124675536326918046752071303040230153385316585180904322085688192528259741645097659491242859837106402568557 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G027082P07AtanDown * q11EdgeS005G027082P07AtanH0) + (((-q11EdgeS005G027082P07AtanDown) * q11EdgeS005G027082P07AtanP6) / (13 : Rat))) + (q11EdgeS005G027082P07AtanUp - q11EdgeS005G027082P07AtanDown)) = N3.frac (-12272123295989869883528357670656208651330753358465440461124675536326918046752071303040230153385316585180904322085688192528259741645097659491242859837106402568557) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G027082P07AtanSeries.lo = N3.frac (-12272123296130610381619080425426839629189530582648827277092770524610821172039602724921264306827118884504633672735215102470898118837116709883024171656384130373267) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_44a1b5848ad86d9b
  have hBridge53 : q11EdgeS005G027082P07AtanSeries.hi = N3.frac (-12272123295989869883528357670656208651330753358465440461124675536326918046752071303040230153385316585180904322085688192528259741645097659491242859837106402568557) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0098affe3c627072
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-12272123296130610381619080425426839629189530582648827277092770524610821172039602724921264306827118884504633672735215102470898118837116709883024171656384130373267 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-12272123296130610381619080425426839629189530582648827277092770524610821172039602724921264306827118884504633672735215102470898118837116709883024171656384130373267 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G027082P07AtanDown * q11EdgeS005G027082P07AtanH0) - (((-q11EdgeS005G027082P07AtanDown) * q11EdgeS005G027082P07AtanP6) / (13 : Rat))) = q11EdgeS005G027082P07AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-12272123295989869883528357670656208651330753358465440461124675536326918046752071303040230153385316585180904322085688192528259741645097659491242859837106402568557 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-12272123295989869883528357670656208651330753358465440461124675536326918046752071303040230153385316585180904322085688192528259741645097659491242859837106402568557 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G027082P07AtanDown * q11EdgeS005G027082P07AtanH0) + (((-q11EdgeS005G027082P07AtanDown) * q11EdgeS005G027082P07AtanP6) / (13 : Rat))) + (q11EdgeS005G027082P07AtanUp - q11EdgeS005G027082P07AtanDown)) = q11EdgeS005G027082P07AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_86627f2a0289d3df : q11EdgeS005G027082P07AtanShifted.lo = N3.frac (8318055243282675833546291989922128864505575779994702922460792450109873597916500932899502214864060388521230298431731897403018637909045666154138238565925632354910727514062982109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G027082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_21b7b937387d4378 : q11EdgeS005G027082P07AtanShifted.hi = N3.frac (8318055243296097893391771493560484370941395127846522675602581490182446374841646866540987481529507242898753692077621610705355763054512821421560189077285929168396702641491670051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G027082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P07AtanShifted_exact : atanS q11EdgeS005G027082P07AtanReduced = q11EdgeS005G027082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G027082P07AtanReduced q11EdgeS005G027082P07AtanRatio q11EdgeS005G027082P07AtanIndex q11EdgeS005G027082P07AtanSeries q11EdgeS005G027082P07AtanShifted
    q11EdgeS005G027082P07AtanIndex_exact q11EdgeS005G027082P07AtanRatio_exact q11EdgeS005G027082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G027082P07AtanSeries.lo = N3.frac (-12272123296130610381619080425426839629189530582648827277092770524610821172039602724921264306827118884504633672735215102470898118837116709883024171656384130373267) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_44a1b5848ad86d9b
  have hBridge9 : q11EdgeS005G027082P07AtanSeries.hi = N3.frac (-12272123295989869883528357670656208651330753358465440461124675536326918046752071303040230153385316585180904322085688192528259741645097659491242859837106402568557) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0098affe3c627072
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-12272123296130610381619080425426839629189530582648827277092770524610821172039602724921264306827118884504633672735215102470898118837116709883024171656384130373267 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (8318055243282675833546291989922128864505575779994702922460792450109873597916500932899502214864060388521230298431731897403018637909045666154138238565925632354910727514062982109 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G027082P07AtanSeries.lo) = N3.frac (8318055243282675833546291989922128864505575779994702922460792450109873597916500932899502214864060388521230298431731897403018637909045666154138238565925632354910727514062982109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-12272123295989869883528357670656208651330753358465440461124675536326918046752071303040230153385316585180904322085688192528259741645097659491242859837106402568557 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (8318055243296097893391771493560484370941395127846522675602581490182446374841646866540987481529507242898753692077621610705355763054512821421560189077285929168396702641491670051 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G027082P07AtanSeries.hi) = N3.frac (8318055243296097893391771493560484370941395127846522675602581490182446374841646866540987481529507242898753692077621610705355763054512821421560189077285929168396702641491670051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G027082P07AtanShifted.lo = N3.frac (8318055243282675833546291989922128864505575779994702922460792450109873597916500932899502214864060388521230298431731897403018637909045666154138238565925632354910727514062982109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_86627f2a0289d3df
  have hBridge21 : q11EdgeS005G027082P07AtanShifted.hi = N3.frac (8318055243296097893391771493560484370941395127846522675602581490182446374841646866540987481529507242898753692077621610705355763054512821421560189077285929168396702641491670051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_21b7b937387d4378
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (8318055243282675833546291989922128864505575779994702922460792450109873597916500932899502214864060388521230298431731897403018637909045666154138238565925632354910727514062982109 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (8318055243282675833546291989922128864505575779994702922460792450109873597916500932899502214864060388521230298431731897403018637909045666154138238565925632354910727514062982109 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G027082P07AtanSeries.lo) = q11EdgeS005G027082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (8318055243296097893391771493560484370941395127846522675602581490182446374841646866540987481529507242898753692077621610705355763054512821421560189077285929168396702641491670051 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (8318055243296097893391771493560484370941395127846522675602581490182446374841646866540987481529507242898753692077621610705355763054512821421560189077285929168396702641491670051 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G027082P07AtanSeries.hi) = q11EdgeS005G027082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G027082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_543f40190d91a642 : q11EdgeS005G027082P07AtanPositive.lo = N3.frac (14843317735164399036581197134304914085988037686085403882285200836490170779343054786067618466170380108587923133920231483704873452405219273985543582901329014975088217090654342109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G027082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fc530443ddc349d7 : q11EdgeS005G027082P07AtanPositive.hi = N3.frac (14843317735177821096500401577909610447691229098884023237332789197044748482989338149547048906265351245627804978220531373386641422893949400952270629073244015553617783980714751011) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G027082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P07AtanPositive_exact : atanP q11EdgeS005G027082P07AtanMagnitude = q11EdgeS005G027082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G027082P07AtanMagnitude q11EdgeS005G027082P07AtanReduced q11EdgeS005G027082P07AtanShifted q11EdgeS005G027082P07AtanPositive
    q11EdgeS005G027082P07AtanReduced_exact q11EdgeS005G027082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G027082P07AtanMagnitude = N3.frac (1785108131445363647533) (1129463900759375000000) := by simp only [q11EdgeS005G027082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1129463900759375000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 1129463900759375000000 < (1785108131445363647533 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G027082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G027082P07AtanShifted.lo = N3.frac (8318055243282675833546291989922128864505575779994702922460792450109873597916500932899502214864060388521230298431731897403018637909045666154138238565925632354910727514062982109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_86627f2a0289d3df
  have hBridge24 : q11EdgeS005G027082P07AtanShifted.hi = N3.frac (8318055243296097893391771493560484370941395127846522675602581490182446374841646866540987481529507242898753692077621610705355763054512821421560189077285929168396702641491670051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_21b7b937387d4378
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (8318055243296097893391771493560484370941395127846522675602581490182446374841646866540987481529507242898753692077621610705355763054512821421560189077285929168396702641491670051 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (14843317735164399036581197134304914085988037686085403882285200836490170779343054786067618466170380108587923133920231483704873452405219273985543582901329014975088217090654342109 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G027082P07AtanShifted.hi) = N3.frac (14843317735164399036581197134304914085988037686085403882285200836490170779343054786067618466170380108587923133920231483704873452405219273985543582901329014975088217090654342109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (8318055243282675833546291989922128864505575779994702922460792450109873597916500932899502214864060388521230298431731897403018637909045666154138238565925632354910727514062982109 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (14843317735177821096500401577909610447691229098884023237332789197044748482989338149547048906265351245627804978220531373386641422893949400952270629073244015553617783980714751011 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G027082P07AtanShifted.lo) = N3.frac (14843317735177821096500401577909610447691229098884023237332789197044748482989338149547048906265351245627804978220531373386641422893949400952270629073244015553617783980714751011) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G027082P07AtanPositive.lo = N3.frac (14843317735164399036581197134304914085988037686085403882285200836490170779343054786067618466170380108587923133920231483704873452405219273985543582901329014975088217090654342109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_543f40190d91a642
  have hBridge46 : q11EdgeS005G027082P07AtanPositive.hi = N3.frac (14843317735177821096500401577909610447691229098884023237332789197044748482989338149547048906265351245627804978220531373386641422893949400952270629073244015553617783980714751011) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fc530443ddc349d7
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (14843317735164399036581197134304914085988037686085403882285200836490170779343054786067618466170380108587923133920231483704873452405219273985543582901329014975088217090654342109 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (14843317735164399036581197134304914085988037686085403882285200836490170779343054786067618466170380108587923133920231483704873452405219273985543582901329014975088217090654342109 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G027082P07AtanShifted.hi) = q11EdgeS005G027082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (14843317735177821096500401577909610447691229098884023237332789197044748482989338149547048906265351245627804978220531373386641422893949400952270629073244015553617783980714751011 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (14843317735177821096500401577909610447691229098884023237332789197044748482989338149547048906265351245627804978220531373386641422893949400952270629073244015553617783980714751011 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G027082P07AtanShifted.lo) = q11EdgeS005G027082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G027082P07AtanValue_exact : atanI q11EdgeS005G027082P07AtanArgument = q11EdgeS005G027082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G027082P07AtanArgument q11EdgeS005G027082P07AtanMagnitude q11EdgeS005G027082P07AtanPositive q11EdgeS005G027082P07AtanValue
    q11EdgeS005G027082P07AtanMagnitude_exact q11EdgeS005G027082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G027082P07AtanArgument = N3.frac (-1785108131445363647533) (1129463900759375000000) := by simp only [q11EdgeS005G027082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1129463900759375000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-1785108131445363647533 : Int) * 1 < (0 : Int) * 1129463900759375000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G027082P07AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G027082P07AtanPositive.lo = N3.frac (14843317735164399036581197134304914085988037686085403882285200836490170779343054786067618466170380108587923133920231483704873452405219273985543582901329014975088217090654342109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_543f40190d91a642
  have hBridge10 : q11EdgeS005G027082P07AtanPositive.hi = N3.frac (14843317735177821096500401577909610447691229098884023237332789197044748482989338149547048906265351245627804978220531373386641422893949400952270629073244015553617783980714751011) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fc530443ddc349d7
  have hBridge11 : (-q11EdgeS005G027082P07AtanPositive.hi) = N3.frac (-14843317735177821096500401577909610447691229098884023237332789197044748482989338149547048906265351245627804978220531373386641422893949400952270629073244015553617783980714751011) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (14843317735177821096500401577909610447691229098884023237332789197044748482989338149547048906265351245627804978220531373386641422893949400952270629073244015553617783980714751011) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-1106843929073 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (-14843317735177821096500401577909610447691229098884023237332789197044748482989338149547048906265351245627804978220531373386641422893949400952270629073244015553617783980714751011 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1416352354195145050326951298396333839061402193855745626280871454098021391964652581532746764217849196265918930548160239943025128075903678704283343824542545622387123960848318464 rfl
  have hInt14 : (-14843317735177821096500401577909610447691229098884023237332789197044748482989338149547048906265351245627804978220531373386641422893949400952270629073244015553617783980714751011 : Int) * 1099511627776 < ((-1106843929073 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13328635639073026003147461690963586542098461902545239717946614513491013293940203950938943366664186079620250138104434099917994004035037074304435008701801646377612876039151681535 rfl
  have hBridge15 : (rdn (-q11EdgeS005G027082P07AtanPositive.hi)) = N3.frac (-1106843929073) 1099511627776 := root129_rdn_cert (-1106843929073 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G027082P07AtanPositive.lo) = N3.frac (-14843317735164399036581197134304914085988037686085403882285200836490170779343054786067618466170380108587923133920231483704873452405219273985543582901329014975088217090654342109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (14843317735164399036581197134304914085988037686085403882285200836490170779343054786067618466170380108587923133920231483704873452405219273985543582901329014975088217090654342109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-1106843929071 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (-14843317735164399036581197134304914085988037686085403882285200836490170779343054786067618466170380108587923133920231483704873452405219273985543582901329014975088217090654342109 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1429075310798458827584628043537271518216664851247920538608306510910138217876630331246827551793866777711469330849493761685598160322170853262136812509224161456981350771029180415 rfl
  have hInt19 : (-14843317735164399036581197134304914085988037686085403882285200836490170779343054786067618466170380108587923133920231483704873452405219273985543582901329014975088217090654342109 : Int) * 1099511627776 ≤ (-1106843929071 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13315912682469712225889784945822648862943199245153064805619179456678896468028226201224862579088168498174699737803100578175420971788769899746581540017120030543018649228970819584 rfl
  have hBridge20 : (rup (-q11EdgeS005G027082P07AtanPositive.lo)) = N3.frac (-1106843929071) 1099511627776 := root129_rup_cert (-1106843929071 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G027082P07AtanValue.lo = N3.frac (-1106843929073) (1099511627776) := by simp only [q11EdgeS005G027082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G027082P07AtanValue.hi = N3.frac (-1106843929071) (1099511627776) := by simp only [q11EdgeS005G027082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1106843929073 : Int) * 1099511627776 = (-1106843929073 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G027082P07AtanPositive.hi)) = q11EdgeS005G027082P07AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1106843929071 : Int) * 1099511627776 = (-1106843929071 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G027082P07AtanPositive.lo)) = q11EdgeS005G027082P07AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G027082P07 : EV := ⟨⟨((10995470843 : Rat) / 68719476736), ((175927533505 : Rat) / 1099511627776)⟩, ⟨((57590495357 : Rat) / 274877906944), ((460723962883 : Rat) / 2199023255552)⟩, ⟨((-1106843929073 : Rat) / 1099511627776), ((-1106843929071 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G027082P07AtU_exact : edge q11EdgeS005G027082P07U q11EdgeS005G027082Y = q11EdgeS005G027082P07 := by
  refine q11Edge082_exact q11EdgeS005G027082P07U q11EdgeS005G027082Y q11EdgeS005G027082P07LogArgument q11EdgeS005G027082P07AtanArgument q11EdgeS005G027082P07LogValue q11EdgeS005G027082P07AtanValue q11EdgeS005G027082P07
    q11EdgeS005G027082P07LogArgument_exact q11EdgeS005G027082P07AtanArgument_exact q11EdgeS005G027082P07LogValue_exact q11EdgeS005G027082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G027082P07U = N3.frac (-1785108131445363647533) (1713124907030554930625) := by simp only [q11EdgeS005G027082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G027082Y = N3.frac (1807142241215000000) (2740999851248887889) := by simp only [q11EdgeS005G027082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (1713124907030554930625 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-1785108131445363647533 : Int) * 1 < (0 : Int) * 1713124907030554930625 := by decide +kernel
  have hBridge19 : q11EdgeS005G027082P07U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (2740999851248887889 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 2740999851248887889 ≤ (1807142241215000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G027082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G027082P07LogValue.lo = N3.frac (57590495357) (137438953472) := by simp only [q11EdgeS005G027082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G027082P07LogValue.hi = N3.frac (460723962883) (1099511627776) := by simp only [q11EdgeS005G027082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (57590495357 : Int) * (274877906944 : Int) = (57590495357 : Int) * 2 * 137438953472 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P07LogValue.lo) = N3.frac (57590495357) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (460723962883 : Int) * (2199023255552 : Int) = (460723962883 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P07LogValue.hi) = N3.frac (460723962883) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G027082P07AtanValue.lo = N3.frac (-1106843929073) (1099511627776) := by simp only [q11EdgeS005G027082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G027082P07AtanValue.hi = N3.frac (-1106843929071) (1099511627776) := by simp only [q11EdgeS005G027082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((460723962883 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1738299292669 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1738299292669) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1713124907030554930625 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (3767201510225548236680153006080000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-1785108131445363647533 : Int) * (-1738299292669 : Int) * (3767201510225548236680153006080000 : Int) = (3103052202229155905126099726835577 : Int) * 1713124907030554930625 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G027082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P07LogValue.hi) - (1 : Rat))) = N3.frac (3103052202229155905126099726835577) (3767201510225548236680153006080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (47090018877819352958501912576 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (1807142241215000000 : Int) * (-1106843929073 : Int) * (47090018877819352958501912576 : Int) = (-31253506541565589333495234375 : Int) * 2740999851248887889 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G027082Y * q11EdgeS005G027082P07AtanValue.lo) = N3.frac (-31253506541565589333495234375) (47090018877819352958501912576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (3767201510225548236680153006080000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (47090018877819352958501912576 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (3767201510225548236680153006080000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((3103052202229155905126099726835577 : Int) * 47090018877819352958501912576 + (-31253506541565589333495234375 : Int) * 3767201510225548236680153006080000) * (3767201510225548236680153006080000 : Int) = (602771678903908758446480976835577 : Int) * 3767201510225548236680153006080000 * 47090018877819352958501912576 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G027082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G027082Y * q11EdgeS005G027082P07AtanValue.lo)) = N3.frac (602771678903908758446480976835577) (3767201510225548236680153006080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((57590495357 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-217287411587 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P07LogValue.lo) - (1 : Rat)) = N3.frac (-217287411587) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1713124907030554930625 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (470900188778193529585019125760000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-1785108131445363647533 : Int) * (-217287411587 : Int) * (470900188778193529585019125760000 : Int) = (387881525284669228084390568164871 : Int) * 1713124907030554930625 * 274877906944 := by decide +kernel
  have hBridge67 : (q11EdgeS005G027082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P07LogValue.lo) - (1 : Rat))) = N3.frac (387881525284669228084390568164871) (470900188778193529585019125760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (47090018877819352958501912576 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (1807142241215000000 : Int) * (-1106843929071 : Int) * (47090018877819352958501912576 : Int) = (-31253506541509116138457265625 : Int) * 2740999851248887889 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G027082Y * q11EdgeS005G027082P07AtanValue.hi) = N3.frac (-31253506541509116138457265625) (47090018877819352958501912576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (470900188778193529585019125760000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (47090018877819352958501912576 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (470900188778193529585019125760000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((387881525284669228084390568164871 : Int) * 47090018877819352958501912576 + (-31253506541509116138457265625 : Int) * 470900188778193529585019125760000) * (470900188778193529585019125760000 : Int) = (75346459869578066699817911914871 : Int) * 470900188778193529585019125760000 * 47090018877819352958501912576 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G027082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G027082Y * q11EdgeS005G027082P07AtanValue.hi)) = N3.frac (75346459869578066699817911914871) (470900188778193529585019125760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (3767201510225548236680153006080000 : Nat) := by decide +kernel
  have hInt79 : (175927533488 : Int) * 3767201510225548236680153006080000 ≤ (602771678903908758446480976835577 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (602771678903908758446480976835577 : Int) * 1099511627776 < ((175927533488 : Int)+1) * 3767201510225548236680153006080000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G027082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G027082Y * q11EdgeS005G027082P07AtanValue.lo))) = N3.frac (175927533488) 1099511627776 := root129_rdn_cert (175927533488 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (470900188778193529585019125760000 : Nat) := by decide +kernel
  have hInt83 : ((175927533505 : Int)-1) * 470900188778193529585019125760000 < (75346459869578066699817911914871 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (75346459869578066699817911914871 : Int) * 1099511627776 ≤ (175927533505 : Int) * 470900188778193529585019125760000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G027082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G027082Y * q11EdgeS005G027082P07AtanValue.hi))) = N3.frac (175927533505) 1099511627776 := root129_rup_cert (175927533505 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G027082P07.g.lo = N3.frac (10995470843) (68719476736) := by simp only [q11EdgeS005G027082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (175927533488 : Int) * 68719476736 = (10995470843 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G027082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G027082Y * q11EdgeS005G027082P07AtanValue.lo))) = q11EdgeS005G027082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G027082P07.g.hi = N3.frac (175927533505) (1099511627776) := by simp only [q11EdgeS005G027082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (175927533505 : Int) * 1099511627776 = (175927533505 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G027082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G027082Y * q11EdgeS005G027082P07AtanValue.hi))) = q11EdgeS005G027082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G027082P07.l.lo = N3.frac (57590495357) (274877906944) := by simp only [q11EdgeS005G027082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (57590495357 : Int) * 274877906944 = (57590495357 : Int) * 274877906944 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P07LogValue.lo) = q11EdgeS005G027082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G027082P07.l.hi = N3.frac (460723962883) (2199023255552) := by simp only [q11EdgeS005G027082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (460723962883 : Int) * 2199023255552 = (460723962883 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P07LogValue.hi) = q11EdgeS005G027082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G027082P07.a.lo = N3.frac (-1106843929073) (1099511627776) := by simp only [q11EdgeS005G027082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-1106843929073 : Int) * 1099511627776 = (-1106843929073 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G027082P07AtanValue.lo = q11EdgeS005G027082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G027082P07.a.hi = N3.frac (-1106843929071) (1099511627776) := by simp only [q11EdgeS005G027082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-1106843929071 : Int) * 1099511627776 = (-1106843929071 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G027082P07AtanValue.hi = q11EdgeS005G027082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G027082P07_exact : edge (q11EdgeS005G027082X - pinnedEdge 7) q11EdgeS005G027082Y = q11EdgeS005G027082P07 := by
  rw [q11EdgeS005G027082P07U_exact]
  exact q11EdgeS005G027082P07AtU_exact

end Li2Lean.P0.Q11Data
end
