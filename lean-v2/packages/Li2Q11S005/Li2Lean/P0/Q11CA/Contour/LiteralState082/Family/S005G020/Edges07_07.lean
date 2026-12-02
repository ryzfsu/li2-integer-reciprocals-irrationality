/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G020.Coordinates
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

def q11EdgeS005G020082P07U : Rat := ((-2159859044440879297253 : Rat) / 2946780147773587905625)
def q11EdgeS005G020082P07LogArgument : Rat := ((12274770637440238421092926429510299133346009 : Rat) / 8683513239312528574108557501479273906640625)
def q11EdgeS005G020082P07AtanArgument : Rat := ((-2159859044440879297253 : Rat) / 2758582887206250000000)
theorem q11EdgeS005G020082P07U_exact : q11EdgeS005G020082X - pinnedEdge 7 = q11EdgeS005G020082P07U := by
  have hBridge1 : q11EdgeS005G020082X = N3.frac (9242148974435256772601) (23574241182188703245000) := by simp only [q11EdgeS005G020082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2946780147773587905625 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((9242148974435256772601 : Int) * 32 - (36 : Int) * 23574241182188703245000) * (2946780147773587905625 : Int) = (-2159859044440879297253 : Int) * 23574241182188703245000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G020082X - pinnedEdge 7) = N3.frac (-2159859044440879297253) (2946780147773587905625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G020082P07U = N3.frac (-2159859044440879297253) (2946780147773587905625) := by simp only [q11EdgeS005G020082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (2946780147773587905625 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2946780147773587905625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-2159859044440879297253 : Int) * 2946780147773587905625 = (-2159859044440879297253 : Int) * 2946780147773587905625 := by decide +kernel
  have hBridge12 : (q11EdgeS005G020082X - pinnedEdge 7) = q11EdgeS005G020082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G020082P07LogArgument_exact : q11EdgeS005G020082P07U ^ 2 + q11EdgeS005G020082Y ^ 2 = q11EdgeS005G020082P07LogArgument := by
  have hBridge1 : q11EdgeS005G020082P07U = N3.frac (-2159859044440879297253) (2946780147773587905625) := by simp only [q11EdgeS005G020082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2946780147773587905625 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2946780147773587905625 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (8683513239312528574108557501479273906640625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-2159859044440879297253 : Int) * (-2159859044440879297253 : Int) * (8683513239312528574108557501479273906640625 : Int) = (4664991091853068211162887367010299133346009 : Int) * 2946780147773587905625 * 2946780147773587905625 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082P07U * q11EdgeS005G020082P07U) = N3.frac (4664991091853068211162887367010299133346009) (8683513239312528574108557501479273906640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P07U ^ 2) = (q11EdgeS005G020082P07U * q11EdgeS005G020082P07U) := pow_two q11EdgeS005G020082P07U
  have hBridge8 : (q11EdgeS005G020082P07U ^ 2) = N3.frac (4664991091853068211162887367010299133346009) (8683513239312528574108557501479273906640625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082Y = N3.frac (4413732619530000000) (4714848236437740649) := by simp only [q11EdgeS005G020082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (22229793892640073149717907203786941201 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4413732619530000000 : Int) * (4413732619530000000 : Int) * (22229793892640073149717907203786941201 : Int) = (19481035636703155737420900000000000000 : Int) * 4714848236437740649 * 4714848236437740649 := by decide +kernel
  have hBridge14 : (q11EdgeS005G020082Y * q11EdgeS005G020082Y) = N3.frac (19481035636703155737420900000000000000) (22229793892640073149717907203786941201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G020082Y ^ 2) = (q11EdgeS005G020082Y * q11EdgeS005G020082Y) := pow_two q11EdgeS005G020082Y
  have hBridge16 : (q11EdgeS005G020082Y ^ 2) = N3.frac (19481035636703155737420900000000000000) (22229793892640073149717907203786941201) := hBridge15.trans hBridge14
  have hInt17 : (8683513239312528574108557501479273906640625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (22229793892640073149717907203786941201 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8683513239312528574108557501479273906640625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((4664991091853068211162887367010299133346009 : Int) * 22229793892640073149717907203786941201 + (19481035636703155737420900000000000000 : Int) * 8683513239312528574108557501479273906640625) * (8683513239312528574108557501479273906640625 : Int) = (12274770637440238421092926429510299133346009 : Int) * 8683513239312528574108557501479273906640625 * 22229793892640073149717907203786941201 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G020082P07U ^ 2) + (q11EdgeS005G020082Y ^ 2)) = N3.frac (12274770637440238421092926429510299133346009) (8683513239312528574108557501479273906640625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G020082P07LogArgument = N3.frac (12274770637440238421092926429510299133346009) (8683513239312528574108557501479273906640625) := by simp only [q11EdgeS005G020082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (8683513239312528574108557501479273906640625 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (8683513239312528574108557501479273906640625 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (12274770637440238421092926429510299133346009 : Int) * 8683513239312528574108557501479273906640625 = (12274770637440238421092926429510299133346009 : Int) * 8683513239312528574108557501479273906640625 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G020082P07U ^ 2) + (q11EdgeS005G020082Y ^ 2)) = q11EdgeS005G020082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G020082P07AtanArgument_exact : q11EdgeS005G020082P07U / q11EdgeS005G020082Y = q11EdgeS005G020082P07AtanArgument := by
  have hBridge1 : q11EdgeS005G020082P07U = N3.frac (-2159859044440879297253) (2946780147773587905625) := by simp only [q11EdgeS005G020082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082Y = N3.frac (4413732619530000000) (4714848236437740649) := by simp only [q11EdgeS005G020082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (2946780147773587905625 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2758582887206250000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4413732619530000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-2159859044440879297253 : Int) * 4714848236437740649 * (2758582887206250000000 : Int) = (-2159859044440879297253 : Int) * 2946780147773587905625 * (4413732619530000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082P07U / q11EdgeS005G020082Y) = N3.frac (-2159859044440879297253) (2758582887206250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G020082P07AtanArgument = N3.frac (-2159859044440879297253) (2758582887206250000000) := by simp only [q11EdgeS005G020082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (2758582887206250000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2758582887206250000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-2159859044440879297253 : Int) * 2758582887206250000000 = (-2159859044440879297253 : Int) * 2758582887206250000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G020082P07U / q11EdgeS005G020082Y) = q11EdgeS005G020082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G020082P07LogK : Int := 1
def q11EdgeS005G020082P07LogDown : Rat := ((777119391207 : Rat) / 1099511627776)
def q11EdgeS005G020082P07LogUp : Rat := ((97139923901 : Rat) / 137438953472)
def q11EdgeS005G020082P07LogY : Rat := ((-322392236569 : Rat) / 1876631018983)
theorem q11EdgeS005G020082P07LogK_exact : logRed q11EdgeS005G020082P07LogArgument = q11EdgeS005G020082P07LogK := by
  have hBridge1 : q11EdgeS005G020082P07LogArgument = N3.frac (12274770637440238421092926429510299133346009) (8683513239312528574108557501479273906640625) := by simp only [q11EdgeS005G020082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (8683513239312528574108557501479273906640625 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (629424675733344211931975346000446209119764 : Int) * 12274770637440238421092926429510299133346009 + (-889737058635919774822291216950552834839587 : Int) * 8683513239312528574108557501479273906640625 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G020082P07LogArgument.num = (12274770637440238421092926429510299133346009 : Int) ∧ q11EdgeS005G020082P07LogArgument.den = (8683513239312528574108557501479273906640625 : Nat) := N3.canonical hInt2 (629424675733344211931975346000446209119764) (-889737058635919774822291216950552834839587) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 12274770637440238421092926429510299133346009 := by decide +kernel
  have hInt6 : (12274770637440238421092926429510299133346009 : Nat) < 2 ^ (143 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 12274770637440238421092926429510299133346009 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 8683513239312528574108557501479273906640625 := by decide +kernel
  have hInt9 : (8683513239312528574108557501479273906640625 : Nat) < 2 ^ (142 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 8683513239312528574108557501479273906640625 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (8683513239312528574108557501479273906640625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (17367026478625057148217115002958547813281250 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (12274770637440238421092926429510299133346009 : Int) * 1 * (17367026478625057148217115002958547813281250 : Int) = (12274770637440238421092926429510299133346009 : Int) * 8683513239312528574108557501479273906640625 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G020082P07LogArgument / pow2z (1 : Int)) = N3.frac (12274770637440238421092926429510299133346009) (17367026478625057148217115002958547813281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (17367026478625057148217115002958547813281250 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (12274770637440238421092926429510299133346009 : Int) * 3 ≤ (4 : Int) * 17367026478625057148217115002958547813281250 := by decide +kernel
  have hBridge42 : (q11EdgeS005G020082P07LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (17367026478625057148217115002958547813281250 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 17367026478625057148217115002958547813281250 ≤ (12274770637440238421092926429510299133346009 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G020082P07LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 142 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G020082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G020082P07LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 12274770637440238421092926429510299133346009 : Int) - (Nat.log2 8683513239312528574108557501479273906640625 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G020082P07LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G020082P07LogDown_exact : rdn (q11EdgeS005G020082P07LogArgument / pow2z q11EdgeS005G020082P07LogK) = q11EdgeS005G020082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G020082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G020082P07LogK]
  have hBridge8 : pow2z q11EdgeS005G020082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082P07LogArgument = N3.frac (12274770637440238421092926429510299133346009) (8683513239312528574108557501479273906640625) := by simp only [q11EdgeS005G020082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (8683513239312528574108557501479273906640625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (17367026478625057148217115002958547813281250 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (12274770637440238421092926429510299133346009 : Int) * 1 * (17367026478625057148217115002958547813281250 : Int) = (12274770637440238421092926429510299133346009 : Int) * 8683513239312528574108557501479273906640625 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082P07LogArgument / pow2z q11EdgeS005G020082P07LogK) = N3.frac (12274770637440238421092926429510299133346009) (17367026478625057148217115002958547813281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (17367026478625057148217115002958547813281250 : Nat) := by decide +kernel
  have hInt17 : (777119391207 : Int) * 17367026478625057148217115002958547813281250 ≤ (12274770637440238421092926429510299133346009 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (12274770637440238421092926429510299133346009 : Int) * 1099511627776 < ((777119391207 : Int)+1) * 17367026478625057148217115002958547813281250 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G020082P07LogArgument / pow2z q11EdgeS005G020082P07LogK)) = N3.frac (777119391207) 1099511627776 := root129_rdn_cert (777119391207 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G020082P07LogDown = N3.frac (777119391207) (1099511627776) := by simp only [q11EdgeS005G020082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (777119391207 : Int) * 1099511627776 = (777119391207 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G020082P07LogArgument / pow2z q11EdgeS005G020082P07LogK)) = q11EdgeS005G020082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G020082P07LogUp_exact : rup (q11EdgeS005G020082P07LogArgument / pow2z q11EdgeS005G020082P07LogK) = q11EdgeS005G020082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G020082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G020082P07LogK]
  have hBridge8 : pow2z q11EdgeS005G020082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082P07LogArgument = N3.frac (12274770637440238421092926429510299133346009) (8683513239312528574108557501479273906640625) := by simp only [q11EdgeS005G020082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (8683513239312528574108557501479273906640625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (17367026478625057148217115002958547813281250 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (12274770637440238421092926429510299133346009 : Int) * 1 * (17367026478625057148217115002958547813281250 : Int) = (12274770637440238421092926429510299133346009 : Int) * 8683513239312528574108557501479273906640625 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082P07LogArgument / pow2z q11EdgeS005G020082P07LogK) = N3.frac (12274770637440238421092926429510299133346009) (17367026478625057148217115002958547813281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (17367026478625057148217115002958547813281250 : Nat) := by decide +kernel
  have hInt17 : ((777119391208 : Int)-1) * 17367026478625057148217115002958547813281250 < (12274770637440238421092926429510299133346009 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (12274770637440238421092926429510299133346009 : Int) * 1099511627776 ≤ (777119391208 : Int) * 17367026478625057148217115002958547813281250 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G020082P07LogArgument / pow2z q11EdgeS005G020082P07LogK)) = N3.frac (777119391208) 1099511627776 := root129_rup_cert (777119391208 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G020082P07LogUp = N3.frac (97139923901) (137438953472) := by simp only [q11EdgeS005G020082P07LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (777119391208 : Int) * 137438953472 = (97139923901 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G020082P07LogArgument / pow2z q11EdgeS005G020082P07LogK)) = q11EdgeS005G020082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G020082P07LogY_exact : logCoordinate q11EdgeS005G020082P07LogDown = q11EdgeS005G020082P07LogY := by
  have hBridge1 : q11EdgeS005G020082P07LogDown = N3.frac (777119391207) (1099511627776) := by simp only [q11EdgeS005G020082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((777119391207 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-322392236569 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G020082P07LogDown - (1 : Rat)) = N3.frac (-322392236569) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((777119391207 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1876631018983 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G020082P07LogDown + (1 : Rat)) = N3.frac (1876631018983) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1876631018983 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1876631018983 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-322392236569 : Int) * 1099511627776 * (1876631018983 : Int) = (-322392236569 : Int) * 1099511627776 * (1876631018983 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G020082P07LogDown - (1 : Rat)) / (q11EdgeS005G020082P07LogDown + (1 : Rat))) = N3.frac (-322392236569) (1876631018983) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G020082P07LogDown = ((q11EdgeS005G020082P07LogDown - (1 : Rat)) / (q11EdgeS005G020082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G020082P07LogDown = N3.frac (-322392236569) (1876631018983) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G020082P07LogY = N3.frac (-322392236569) (1876631018983) := by simp only [q11EdgeS005G020082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1876631018983 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1876631018983 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-322392236569 : Int) * 1876631018983 = (-322392236569 : Int) * 1876631018983 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G020082P07LogDown = q11EdgeS005G020082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G020082P07LogH0 : Rat := ((270845845438914967775161268051762232705374482677504736545676662940679528085507071206411700663714392195441210600527954681706996 : Rat) / 268160066286585814735301337831039826522328964176100230993241882196976131443718700057329681338430222769517632786945705062872255)
def q11EdgeS005G020082P07LogH1 : Rat := ((25840514002987149332373907683084576960129147855178908576718640796391144719208427944944450527149266181 : Rat) / 76144111469251548454243735952220953678732639378224409630621374607982512839576190729660670094503413295)
def q11EdgeS005G020082P07LogH2 : Rat := ((4417527916576028482801176549066613126978710762619565075888438300987149821856 : Rat) / 21621137672473178201227023883348603277961267934465500423236440987567852586655)
def q11EdgeS005G020082P07LogH3 : Rat := ((179532991576577247327146663185119779004884906066105 : Rat) / 1227865386388581547343590624240479941795805680856579)
def q11EdgeS005G020082P07LogH4 : Rat := ((39674614583300560517923028 : Rat) / 348652654159508117729074611)
def q11EdgeS005G020082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G020082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G020082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G020082P07LogP1 : Rat := ((103936754199962060891761 : Rat) / 3521743981409172906354289)
def q11EdgeS005G020082P07LogP2 : Rat := ((10802848873623331104464793163668333970557681121 : Rat) / 12402680670591732801450410345863433755513188695521)
def q11EdgeS005G020082P07LogP3 : Rat := ((1122813048037125177937265774815147973017362579430551669696757534144081 : Rat) / 43679066004996319598438432087572935915073268554475758430780688863773439569)
def q11EdgeS005G020082P07LogP4 : Rat := ((116701543786344873568135213858418431247151424651386117693344152428551346821494968972719816641 : Rat) / 153826487816669794857058052428729199350975029046917999253780554763601036039547860059920545645461441)
def q11EdgeS005G020082P07LogP5 : Rat := ((12129579671277436887979978139118385837264815124486501346325110156213124619855809342393176161445036678438236867594801 : Rat) / 541737507649668312596568359254625912166321139749697436349983600397931578674179192035009457249353985392964914721102434470449)
def q11EdgeS005G020082P07LogP6 : Rat := ((1260709140842419572395945753649429509759869423661880937190247829960374488848821527129078085170198291935135407403386183428918200533267334561 : Rat) / 1907860807068825147019534753708972070563769030682513328912794917082978119899782289901402005592582359323128510588558172524114497425041848860894905761)
theorem q11EdgeS005G020082P07LogH6_exact : hsum (q11EdgeS005G020082P07LogY ^ 2) 6 0 = q11EdgeS005G020082P07LogH6 := by
  have hBridge1 : q11EdgeS005G020082P07LogY = N3.frac (-322392236569) (1876631018983) := by simp only [q11EdgeS005G020082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1876631018983 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1876631018983 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3521743981409172906354289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-322392236569 : Int) * (-322392236569 : Int) * (3521743981409172906354289 : Int) = (103936754199962060891761 : Int) * 1876631018983 * 1876631018983 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082P07LogY * q11EdgeS005G020082P07LogY) = N3.frac (103936754199962060891761) (3521743981409172906354289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P07LogY ^ 2) = (q11EdgeS005G020082P07LogY * q11EdgeS005G020082P07LogY) := pow_two q11EdgeS005G020082P07LogY
  have hBridge8 : (q11EdgeS005G020082P07LogY ^ 2) = N3.frac (103936754199962060891761) (3521743981409172906354289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082P07LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G020082P07LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G020082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G020082P07LogH5_exact : hsum (q11EdgeS005G020082P07LogY ^ 2) 5 1 = q11EdgeS005G020082P07LogH5 := by
  have hBridge1 : q11EdgeS005G020082P07LogY = N3.frac (-322392236569) (1876631018983) := by simp only [q11EdgeS005G020082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1876631018983 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1876631018983 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3521743981409172906354289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-322392236569 : Int) * (-322392236569 : Int) * (3521743981409172906354289 : Int) = (103936754199962060891761 : Int) * 1876631018983 * 1876631018983 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082P07LogY * q11EdgeS005G020082P07LogY) = N3.frac (103936754199962060891761) (3521743981409172906354289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P07LogY ^ 2) = (q11EdgeS005G020082P07LogY * q11EdgeS005G020082P07LogY) := pow_two q11EdgeS005G020082P07LogY
  have hBridge8 : (q11EdgeS005G020082P07LogY ^ 2) = N3.frac (103936754199962060891761) (3521743981409172906354289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082P07LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G020082P07LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G020082P07LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G020082P07LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3521743981409172906354289 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (103936754199962060891761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3521743981409172906354289 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G020082P07LogY ^ 2) * q11EdgeS005G020082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G020082P07LogY ^ 2) * q11EdgeS005G020082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G020082P07LogY ^ 2) * q11EdgeS005G020082P07LogH6)) = q11EdgeS005G020082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G020082P07LogY ^ 2) 5 0 q11EdgeS005G020082P07LogH6 q11EdgeS005G020082P07LogH5 q11EdgeS005G020082P07LogH6_exact hBridge32
theorem q11EdgeS005G020082P07LogH4_exact : hsum (q11EdgeS005G020082P07LogY ^ 2) 4 2 = q11EdgeS005G020082P07LogH4 := by
  have hBridge1 : q11EdgeS005G020082P07LogY = N3.frac (-322392236569) (1876631018983) := by simp only [q11EdgeS005G020082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1876631018983 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1876631018983 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3521743981409172906354289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-322392236569 : Int) * (-322392236569 : Int) * (3521743981409172906354289 : Int) = (103936754199962060891761 : Int) * 1876631018983 * 1876631018983 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082P07LogY * q11EdgeS005G020082P07LogY) = N3.frac (103936754199962060891761) (3521743981409172906354289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P07LogY ^ 2) = (q11EdgeS005G020082P07LogY * q11EdgeS005G020082P07LogY) := pow_two q11EdgeS005G020082P07LogY
  have hBridge8 : (q11EdgeS005G020082P07LogY ^ 2) = N3.frac (103936754199962060891761) (3521743981409172906354289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082P07LogH4 = N3.frac (39674614583300560517923028) (348652654159508117729074611) := by simp only [q11EdgeS005G020082P07LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G020082P07LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G020082P07LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3521743981409172906354289 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (38739183795500901969897179 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (103936754199962060891761 : Int) * (1 : Int) * (38739183795500901969897179 : Int) = (103936754199962060891761 : Int) * 3521743981409172906354289 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G020082P07LogY ^ 2) * q11EdgeS005G020082P07LogH5) = N3.frac (103936754199962060891761) (38739183795500901969897179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (38739183795500901969897179 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (348652654159508117729074611 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 38739183795500901969897179 + (103936754199962060891761 : Int) * 9) * (348652654159508117729074611 : Int) = (39674614583300560517923028 : Int) * 9 * 38739183795500901969897179 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G020082P07LogY ^ 2) * q11EdgeS005G020082P07LogH5)) = N3.frac (39674614583300560517923028) (348652654159508117729074611) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (348652654159508117729074611 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (348652654159508117729074611 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (39674614583300560517923028 : Int) * 348652654159508117729074611 = (39674614583300560517923028 : Int) * 348652654159508117729074611 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G020082P07LogY ^ 2) * q11EdgeS005G020082P07LogH5)) = q11EdgeS005G020082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G020082P07LogY ^ 2) 4 1 q11EdgeS005G020082P07LogH5 q11EdgeS005G020082P07LogH4 q11EdgeS005G020082P07LogH5_exact hBridge32
theorem q11EdgeS005G020082P07LogH3_exact : hsum (q11EdgeS005G020082P07LogY ^ 2) 3 3 = q11EdgeS005G020082P07LogH3 := by
  have hBridge1 : q11EdgeS005G020082P07LogY = N3.frac (-322392236569) (1876631018983) := by simp only [q11EdgeS005G020082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1876631018983 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1876631018983 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3521743981409172906354289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-322392236569 : Int) * (-322392236569 : Int) * (3521743981409172906354289 : Int) = (103936754199962060891761 : Int) * 1876631018983 * 1876631018983 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082P07LogY * q11EdgeS005G020082P07LogY) = N3.frac (103936754199962060891761) (3521743981409172906354289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P07LogY ^ 2) = (q11EdgeS005G020082P07LogY * q11EdgeS005G020082P07LogY) := pow_two q11EdgeS005G020082P07LogY
  have hBridge8 : (q11EdgeS005G020082P07LogY ^ 2) = N3.frac (103936754199962060891761) (3521743981409172906354289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082P07LogH3 = N3.frac (179532991576577247327146663185119779004884906066105) (1227865386388581547343590624240479941795805680856579) := by simp only [q11EdgeS005G020082P07LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G020082P07LogH4 = N3.frac (39674614583300560517923028) (348652654159508117729074611) := by simp only [q11EdgeS005G020082P07LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3521743981409172906354289 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (348652654159508117729074611 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1227865386388581547343590624240479941795805680856579 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (103936754199962060891761 : Int) * (39674614583300560517923028 : Int) * (1227865386388581547343590624240479941795805680856579 : Int) = (4123650663922740563776574007908358748341237372308 : Int) * 3521743981409172906354289 * 348652654159508117729074611 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G020082P07LogY ^ 2) * q11EdgeS005G020082P07LogH4) = N3.frac (4123650663922740563776574007908358748341237372308) (1227865386388581547343590624240479941795805680856579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1227865386388581547343590624240479941795805680856579 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1227865386388581547343590624240479941795805680856579 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1227865386388581547343590624240479941795805680856579 + (4123650663922740563776574007908358748341237372308 : Int) * 7) * (1227865386388581547343590624240479941795805680856579 : Int) = (179532991576577247327146663185119779004884906066105 : Int) * 7 * 1227865386388581547343590624240479941795805680856579 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G020082P07LogY ^ 2) * q11EdgeS005G020082P07LogH4)) = N3.frac (179532991576577247327146663185119779004884906066105) (1227865386388581547343590624240479941795805680856579) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1227865386388581547343590624240479941795805680856579 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1227865386388581547343590624240479941795805680856579 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (179532991576577247327146663185119779004884906066105 : Int) * 1227865386388581547343590624240479941795805680856579 = (179532991576577247327146663185119779004884906066105 : Int) * 1227865386388581547343590624240479941795805680856579 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G020082P07LogY ^ 2) * q11EdgeS005G020082P07LogH4)) = q11EdgeS005G020082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G020082P07LogY ^ 2) 3 2 q11EdgeS005G020082P07LogH4 q11EdgeS005G020082P07LogH3 q11EdgeS005G020082P07LogH4_exact hBridge32
theorem q11EdgeS005G020082P07LogH2_exact : hsum (q11EdgeS005G020082P07LogY ^ 2) 2 4 = q11EdgeS005G020082P07LogH2 := by
  have hBridge1 : q11EdgeS005G020082P07LogY = N3.frac (-322392236569) (1876631018983) := by simp only [q11EdgeS005G020082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1876631018983 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1876631018983 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3521743981409172906354289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-322392236569 : Int) * (-322392236569 : Int) * (3521743981409172906354289 : Int) = (103936754199962060891761 : Int) * 1876631018983 * 1876631018983 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082P07LogY * q11EdgeS005G020082P07LogY) = N3.frac (103936754199962060891761) (3521743981409172906354289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P07LogY ^ 2) = (q11EdgeS005G020082P07LogY * q11EdgeS005G020082P07LogY) := pow_two q11EdgeS005G020082P07LogY
  have hBridge8 : (q11EdgeS005G020082P07LogY ^ 2) = N3.frac (103936754199962060891761) (3521743981409172906354289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082P07LogH2 = N3.frac (4417527916576028482801176549066613126978710762619565075888438300987149821856) (21621137672473178201227023883348603277961267934465500423236440987567852586655) := by simp only [q11EdgeS005G020082P07LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G020082P07LogH3 = N3.frac (179532991576577247327146663185119779004884906066105) (1227865386388581547343590624240479941795805680856579) := by simp only [q11EdgeS005G020082P07LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3521743981409172906354289 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1227865386388581547343590624240479941795805680856579 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4324227534494635640245404776669720655592253586893100084647288197513570517331 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (103936754199962060891761 : Int) * (179532991576577247327146663185119779004884906066105 : Int) * (4324227534494635640245404776669720655592253586893100084647288197513570517331 : Int) = (18660076416278568511154354479378494277291435145292998248230020694715860905 : Int) * 3521743981409172906354289 * 1227865386388581547343590624240479941795805680856579 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G020082P07LogY ^ 2) * q11EdgeS005G020082P07LogH3) = N3.frac (18660076416278568511154354479378494277291435145292998248230020694715860905) (4324227534494635640245404776669720655592253586893100084647288197513570517331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4324227534494635640245404776669720655592253586893100084647288197513570517331 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (21621137672473178201227023883348603277961267934465500423236440987567852586655 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4324227534494635640245404776669720655592253586893100084647288197513570517331 + (18660076416278568511154354479378494277291435145292998248230020694715860905 : Int) * 5) * (21621137672473178201227023883348603277961267934465500423236440987567852586655 : Int) = (4417527916576028482801176549066613126978710762619565075888438300987149821856 : Int) * 5 * 4324227534494635640245404776669720655592253586893100084647288197513570517331 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G020082P07LogY ^ 2) * q11EdgeS005G020082P07LogH3)) = N3.frac (4417527916576028482801176549066613126978710762619565075888438300987149821856) (21621137672473178201227023883348603277961267934465500423236440987567852586655) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21621137672473178201227023883348603277961267934465500423236440987567852586655 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (21621137672473178201227023883348603277961267934465500423236440987567852586655 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4417527916576028482801176549066613126978710762619565075888438300987149821856 : Int) * 21621137672473178201227023883348603277961267934465500423236440987567852586655 = (4417527916576028482801176549066613126978710762619565075888438300987149821856 : Int) * 21621137672473178201227023883348603277961267934465500423236440987567852586655 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G020082P07LogY ^ 2) * q11EdgeS005G020082P07LogH3)) = q11EdgeS005G020082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G020082P07LogY ^ 2) 2 3 q11EdgeS005G020082P07LogH3 q11EdgeS005G020082P07LogH2 q11EdgeS005G020082P07LogH3_exact hBridge32
theorem q11EdgeS005G020082P07LogH1_exact : hsum (q11EdgeS005G020082P07LogY ^ 2) 1 5 = q11EdgeS005G020082P07LogH1 := by
  have hBridge1 : q11EdgeS005G020082P07LogY = N3.frac (-322392236569) (1876631018983) := by simp only [q11EdgeS005G020082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1876631018983 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1876631018983 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3521743981409172906354289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-322392236569 : Int) * (-322392236569 : Int) * (3521743981409172906354289 : Int) = (103936754199962060891761 : Int) * 1876631018983 * 1876631018983 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082P07LogY * q11EdgeS005G020082P07LogY) = N3.frac (103936754199962060891761) (3521743981409172906354289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P07LogY ^ 2) = (q11EdgeS005G020082P07LogY * q11EdgeS005G020082P07LogY) := pow_two q11EdgeS005G020082P07LogY
  have hBridge8 : (q11EdgeS005G020082P07LogY ^ 2) = N3.frac (103936754199962060891761) (3521743981409172906354289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082P07LogH1 = N3.frac (25840514002987149332373907683084576960129147855178908576718640796391144719208427944944450527149266181) (76144111469251548454243735952220953678732639378224409630621374607982512839576190729660670094503413295) := by simp only [q11EdgeS005G020082P07LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G020082P07LogH2 = N3.frac (4417527916576028482801176549066613126978710762619565075888438300987149821856) (21621137672473178201227023883348603277961267934465500423236440987567852586655) := by simp only [q11EdgeS005G020082P07LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3521743981409172906354289 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (21621137672473178201227023883348603277961267934465500423236440987567852586655 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (76144111469251548454243735952220953678732639378224409630621374607982512839576190729660670094503413295 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (103936754199962060891761 : Int) * (4417527916576028482801176549066613126978710762619565075888438300987149821856 : Int) * (76144111469251548454243735952220953678732639378224409630621374607982512839576190729660670094503413295 : Int) = (459143513236633180959329032344259067218268062437438699844849260396973772683031035057560495648128416 : Int) * 3521743981409172906354289 * 21621137672473178201227023883348603277961267934465500423236440987567852586655 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G020082P07LogY ^ 2) * q11EdgeS005G020082P07LogH2) = N3.frac (459143513236633180959329032344259067218268062437438699844849260396973772683031035057560495648128416) (76144111469251548454243735952220953678732639378224409630621374607982512839576190729660670094503413295) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (76144111469251548454243735952220953678732639378224409630621374607982512839576190729660670094503413295 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (76144111469251548454243735952220953678732639378224409630621374607982512839576190729660670094503413295 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 76144111469251548454243735952220953678732639378224409630621374607982512839576190729660670094503413295 + (459143513236633180959329032344259067218268062437438699844849260396973772683031035057560495648128416 : Int) * 3) * (76144111469251548454243735952220953678732639378224409630621374607982512839576190729660670094503413295 : Int) = (25840514002987149332373907683084576960129147855178908576718640796391144719208427944944450527149266181 : Int) * 3 * 76144111469251548454243735952220953678732639378224409630621374607982512839576190729660670094503413295 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G020082P07LogY ^ 2) * q11EdgeS005G020082P07LogH2)) = N3.frac (25840514002987149332373907683084576960129147855178908576718640796391144719208427944944450527149266181) (76144111469251548454243735952220953678732639378224409630621374607982512839576190729660670094503413295) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (76144111469251548454243735952220953678732639378224409630621374607982512839576190729660670094503413295 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (76144111469251548454243735952220953678732639378224409630621374607982512839576190729660670094503413295 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (25840514002987149332373907683084576960129147855178908576718640796391144719208427944944450527149266181 : Int) * 76144111469251548454243735952220953678732639378224409630621374607982512839576190729660670094503413295 = (25840514002987149332373907683084576960129147855178908576718640796391144719208427944944450527149266181 : Int) * 76144111469251548454243735952220953678732639378224409630621374607982512839576190729660670094503413295 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G020082P07LogY ^ 2) * q11EdgeS005G020082P07LogH2)) = q11EdgeS005G020082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G020082P07LogY ^ 2) 1 4 q11EdgeS005G020082P07LogH2 q11EdgeS005G020082P07LogH1 q11EdgeS005G020082P07LogH2_exact hBridge32
theorem q11EdgeS005G020082P07LogH0_exact : hsum (q11EdgeS005G020082P07LogY ^ 2) 0 6 = q11EdgeS005G020082P07LogH0 := by
  have hBridge1 : q11EdgeS005G020082P07LogY = N3.frac (-322392236569) (1876631018983) := by simp only [q11EdgeS005G020082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1876631018983 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1876631018983 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3521743981409172906354289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-322392236569 : Int) * (-322392236569 : Int) * (3521743981409172906354289 : Int) = (103936754199962060891761 : Int) * 1876631018983 * 1876631018983 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082P07LogY * q11EdgeS005G020082P07LogY) = N3.frac (103936754199962060891761) (3521743981409172906354289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P07LogY ^ 2) = (q11EdgeS005G020082P07LogY * q11EdgeS005G020082P07LogY) := pow_two q11EdgeS005G020082P07LogY
  have hBridge8 : (q11EdgeS005G020082P07LogY ^ 2) = N3.frac (103936754199962060891761) (3521743981409172906354289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082P07LogH0 = N3.frac (270845845438914967775161268051762232705374482677504736545676662940679528085507071206411700663714392195441210600527954681706996) (268160066286585814735301337831039826522328964176100230993241882196976131443718700057329681338430222769517632786945705062872255) := by simp only [q11EdgeS005G020082P07LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G020082P07LogH1 = N3.frac (25840514002987149332373907683084576960129147855178908576718640796391144719208427944944450527149266181) (76144111469251548454243735952220953678732639378224409630621374607982512839576190729660670094503413295) := by simp only [q11EdgeS005G020082P07LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3521743981409172906354289 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (76144111469251548454243735952220953678732639378224409630621374607982512839576190729660670094503413295 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (268160066286585814735301337831039826522328964176100230993241882196976131443718700057329681338430222769517632786945705062872255 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (103936754199962060891761 : Int) * (25840514002987149332373907683084576960129147855178908576718640796391144719208427944944450527149266181 : Int) * (268160066286585814735301337831039826522328964176100230993241882196976131443718700057329681338430222769517632786945705062872255 : Int) = (2685779152329153039859930220722406183045518501404505552434780743703396641788371149082019325284169425923577813582249618834741 : Int) * 3521743981409172906354289 * 76144111469251548454243735952220953678732639378224409630621374607982512839576190729660670094503413295 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G020082P07LogY ^ 2) * q11EdgeS005G020082P07LogH1) = N3.frac (2685779152329153039859930220722406183045518501404505552434780743703396641788371149082019325284169425923577813582249618834741) (268160066286585814735301337831039826522328964176100230993241882196976131443718700057329681338430222769517632786945705062872255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (268160066286585814735301337831039826522328964176100230993241882196976131443718700057329681338430222769517632786945705062872255 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (268160066286585814735301337831039826522328964176100230993241882196976131443718700057329681338430222769517632786945705062872255 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 268160066286585814735301337831039826522328964176100230993241882196976131443718700057329681338430222769517632786945705062872255 + (2685779152329153039859930220722406183045518501404505552434780743703396641788371149082019325284169425923577813582249618834741 : Int) * 1) * (268160066286585814735301337831039826522328964176100230993241882196976131443718700057329681338430222769517632786945705062872255 : Int) = (270845845438914967775161268051762232705374482677504736545676662940679528085507071206411700663714392195441210600527954681706996 : Int) * 1 * 268160066286585814735301337831039826522328964176100230993241882196976131443718700057329681338430222769517632786945705062872255 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G020082P07LogY ^ 2) * q11EdgeS005G020082P07LogH1)) = N3.frac (270845845438914967775161268051762232705374482677504736545676662940679528085507071206411700663714392195441210600527954681706996) (268160066286585814735301337831039826522328964176100230993241882196976131443718700057329681338430222769517632786945705062872255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (268160066286585814735301337831039826522328964176100230993241882196976131443718700057329681338430222769517632786945705062872255 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (268160066286585814735301337831039826522328964176100230993241882196976131443718700057329681338430222769517632786945705062872255 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (270845845438914967775161268051762232705374482677504736545676662940679528085507071206411700663714392195441210600527954681706996 : Int) * 268160066286585814735301337831039826522328964176100230993241882196976131443718700057329681338430222769517632786945705062872255 = (270845845438914967775161268051762232705374482677504736545676662940679528085507071206411700663714392195441210600527954681706996 : Int) * 268160066286585814735301337831039826522328964176100230993241882196976131443718700057329681338430222769517632786945705062872255 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G020082P07LogY ^ 2) * q11EdgeS005G020082P07LogH1)) = q11EdgeS005G020082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G020082P07LogY ^ 2) 0 5 q11EdgeS005G020082P07LogH1 q11EdgeS005G020082P07LogH0 q11EdgeS005G020082P07LogH1_exact hBridge32
theorem q11EdgeS005G020082P07LogP0_exact : (q11EdgeS005G020082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G020082P07LogP0 := by
  have hBridge1 : q11EdgeS005G020082P07LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G020082P07LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G020082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G020082P07LogP1_exact : (q11EdgeS005G020082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G020082P07LogP1 := by
  have hBridge1 : q11EdgeS005G020082P07LogP1 = N3.frac (103936754199962060891761) (3521743981409172906354289) := by simp only [q11EdgeS005G020082P07LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082P07LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G020082P07LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082P07LogY = N3.frac (-322392236569) (1876631018983) := by simp only [q11EdgeS005G020082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1876631018983 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1876631018983 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3521743981409172906354289 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-322392236569 : Int) * (-322392236569 : Int) * (3521743981409172906354289 : Int) = (103936754199962060891761 : Int) * 1876631018983 * 1876631018983 := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082P07LogY * q11EdgeS005G020082P07LogY) = N3.frac (103936754199962060891761) (3521743981409172906354289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P07LogY ^ 2) = (q11EdgeS005G020082P07LogY * q11EdgeS005G020082P07LogY) := pow_two q11EdgeS005G020082P07LogY
  have hBridge10 : (q11EdgeS005G020082P07LogY ^ 2) = N3.frac (103936754199962060891761) (3521743981409172906354289) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3521743981409172906354289 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3521743981409172906354289 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (103936754199962060891761 : Int) * (3521743981409172906354289 : Int) = (103936754199962060891761 : Int) * 1 * 3521743981409172906354289 := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082P07LogP0 * (q11EdgeS005G020082P07LogY ^ 2)) = N3.frac (103936754199962060891761) (3521743981409172906354289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3521743981409172906354289 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3521743981409172906354289 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (103936754199962060891761 : Int) * 3521743981409172906354289 = (103936754199962060891761 : Int) * 3521743981409172906354289 := by decide +kernel
  have hBridge19 : (q11EdgeS005G020082P07LogP0 * (q11EdgeS005G020082P07LogY ^ 2)) = q11EdgeS005G020082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P07LogY ^ 2) 0 q11EdgeS005G020082P07LogP0 q11EdgeS005G020082P07LogP1 q11EdgeS005G020082P07LogP0_exact hBridge19
theorem q11EdgeS005G020082P07LogP2_exact : (q11EdgeS005G020082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G020082P07LogP2 := by
  have hBridge1 : q11EdgeS005G020082P07LogP2 = N3.frac (10802848873623331104464793163668333970557681121) (12402680670591732801450410345863433755513188695521) := by simp only [q11EdgeS005G020082P07LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082P07LogP1 = N3.frac (103936754199962060891761) (3521743981409172906354289) := by simp only [q11EdgeS005G020082P07LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082P07LogY = N3.frac (-322392236569) (1876631018983) := by simp only [q11EdgeS005G020082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1876631018983 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1876631018983 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3521743981409172906354289 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-322392236569 : Int) * (-322392236569 : Int) * (3521743981409172906354289 : Int) = (103936754199962060891761 : Int) * 1876631018983 * 1876631018983 := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082P07LogY * q11EdgeS005G020082P07LogY) = N3.frac (103936754199962060891761) (3521743981409172906354289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P07LogY ^ 2) = (q11EdgeS005G020082P07LogY * q11EdgeS005G020082P07LogY) := pow_two q11EdgeS005G020082P07LogY
  have hBridge10 : (q11EdgeS005G020082P07LogY ^ 2) = N3.frac (103936754199962060891761) (3521743981409172906354289) := hBridge9.trans hBridge8
  have hInt11 : (3521743981409172906354289 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3521743981409172906354289 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (12402680670591732801450410345863433755513188695521 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (103936754199962060891761 : Int) * (103936754199962060891761 : Int) * (12402680670591732801450410345863433755513188695521 : Int) = (10802848873623331104464793163668333970557681121 : Int) * 3521743981409172906354289 * 3521743981409172906354289 := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082P07LogP1 * (q11EdgeS005G020082P07LogY ^ 2)) = N3.frac (10802848873623331104464793163668333970557681121) (12402680670591732801450410345863433755513188695521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12402680670591732801450410345863433755513188695521 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (12402680670591732801450410345863433755513188695521 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (10802848873623331104464793163668333970557681121 : Int) * 12402680670591732801450410345863433755513188695521 = (10802848873623331104464793163668333970557681121 : Int) * 12402680670591732801450410345863433755513188695521 := by decide +kernel
  have hBridge19 : (q11EdgeS005G020082P07LogP1 * (q11EdgeS005G020082P07LogY ^ 2)) = q11EdgeS005G020082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P07LogY ^ 2) 1 q11EdgeS005G020082P07LogP1 q11EdgeS005G020082P07LogP2 q11EdgeS005G020082P07LogP1_exact hBridge19
theorem q11EdgeS005G020082P07LogP3_exact : (q11EdgeS005G020082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G020082P07LogP3 := by
  have hBridge1 : q11EdgeS005G020082P07LogP3 = N3.frac (1122813048037125177937265774815147973017362579430551669696757534144081) (43679066004996319598438432087572935915073268554475758430780688863773439569) := by simp only [q11EdgeS005G020082P07LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082P07LogP2 = N3.frac (10802848873623331104464793163668333970557681121) (12402680670591732801450410345863433755513188695521) := by simp only [q11EdgeS005G020082P07LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082P07LogY = N3.frac (-322392236569) (1876631018983) := by simp only [q11EdgeS005G020082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1876631018983 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1876631018983 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3521743981409172906354289 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-322392236569 : Int) * (-322392236569 : Int) * (3521743981409172906354289 : Int) = (103936754199962060891761 : Int) * 1876631018983 * 1876631018983 := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082P07LogY * q11EdgeS005G020082P07LogY) = N3.frac (103936754199962060891761) (3521743981409172906354289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P07LogY ^ 2) = (q11EdgeS005G020082P07LogY * q11EdgeS005G020082P07LogY) := pow_two q11EdgeS005G020082P07LogY
  have hBridge10 : (q11EdgeS005G020082P07LogY ^ 2) = N3.frac (103936754199962060891761) (3521743981409172906354289) := hBridge9.trans hBridge8
  have hInt11 : (12402680670591732801450410345863433755513188695521 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3521743981409172906354289 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (43679066004996319598438432087572935915073268554475758430780688863773439569 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (10802848873623331104464793163668333970557681121 : Int) * (103936754199962060891761 : Int) * (43679066004996319598438432087572935915073268554475758430780688863773439569 : Int) = (1122813048037125177937265774815147973017362579430551669696757534144081 : Int) * 12402680670591732801450410345863433755513188695521 * 3521743981409172906354289 := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082P07LogP2 * (q11EdgeS005G020082P07LogY ^ 2)) = N3.frac (1122813048037125177937265774815147973017362579430551669696757534144081) (43679066004996319598438432087572935915073268554475758430780688863773439569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (43679066004996319598438432087572935915073268554475758430780688863773439569 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (43679066004996319598438432087572935915073268554475758430780688863773439569 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1122813048037125177937265774815147973017362579430551669696757534144081 : Int) * 43679066004996319598438432087572935915073268554475758430780688863773439569 = (1122813048037125177937265774815147973017362579430551669696757534144081 : Int) * 43679066004996319598438432087572935915073268554475758430780688863773439569 := by decide +kernel
  have hBridge19 : (q11EdgeS005G020082P07LogP2 * (q11EdgeS005G020082P07LogY ^ 2)) = q11EdgeS005G020082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P07LogY ^ 2) 2 q11EdgeS005G020082P07LogP2 q11EdgeS005G020082P07LogP3 q11EdgeS005G020082P07LogP2_exact hBridge19
theorem q11EdgeS005G020082P07LogP4_exact : (q11EdgeS005G020082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G020082P07LogP4 := by
  have hBridge1 : q11EdgeS005G020082P07LogP4 = N3.frac (116701543786344873568135213858418431247151424651386117693344152428551346821494968972719816641) (153826487816669794857058052428729199350975029046917999253780554763601036039547860059920545645461441) := by simp only [q11EdgeS005G020082P07LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082P07LogP3 = N3.frac (1122813048037125177937265774815147973017362579430551669696757534144081) (43679066004996319598438432087572935915073268554475758430780688863773439569) := by simp only [q11EdgeS005G020082P07LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082P07LogY = N3.frac (-322392236569) (1876631018983) := by simp only [q11EdgeS005G020082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1876631018983 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1876631018983 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3521743981409172906354289 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-322392236569 : Int) * (-322392236569 : Int) * (3521743981409172906354289 : Int) = (103936754199962060891761 : Int) * 1876631018983 * 1876631018983 := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082P07LogY * q11EdgeS005G020082P07LogY) = N3.frac (103936754199962060891761) (3521743981409172906354289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P07LogY ^ 2) = (q11EdgeS005G020082P07LogY * q11EdgeS005G020082P07LogY) := pow_two q11EdgeS005G020082P07LogY
  have hBridge10 : (q11EdgeS005G020082P07LogY ^ 2) = N3.frac (103936754199962060891761) (3521743981409172906354289) := hBridge9.trans hBridge8
  have hInt11 : (43679066004996319598438432087572935915073268554475758430780688863773439569 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3521743981409172906354289 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (153826487816669794857058052428729199350975029046917999253780554763601036039547860059920545645461441 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1122813048037125177937265774815147973017362579430551669696757534144081 : Int) * (103936754199962060891761 : Int) * (153826487816669794857058052428729199350975029046917999253780554763601036039547860059920545645461441 : Int) = (116701543786344873568135213858418431247151424651386117693344152428551346821494968972719816641 : Int) * 43679066004996319598438432087572935915073268554475758430780688863773439569 * 3521743981409172906354289 := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082P07LogP3 * (q11EdgeS005G020082P07LogY ^ 2)) = N3.frac (116701543786344873568135213858418431247151424651386117693344152428551346821494968972719816641) (153826487816669794857058052428729199350975029046917999253780554763601036039547860059920545645461441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (153826487816669794857058052428729199350975029046917999253780554763601036039547860059920545645461441 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (153826487816669794857058052428729199350975029046917999253780554763601036039547860059920545645461441 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (116701543786344873568135213858418431247151424651386117693344152428551346821494968972719816641 : Int) * 153826487816669794857058052428729199350975029046917999253780554763601036039547860059920545645461441 = (116701543786344873568135213858418431247151424651386117693344152428551346821494968972719816641 : Int) * 153826487816669794857058052428729199350975029046917999253780554763601036039547860059920545645461441 := by decide +kernel
  have hBridge19 : (q11EdgeS005G020082P07LogP3 * (q11EdgeS005G020082P07LogY ^ 2)) = q11EdgeS005G020082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P07LogY ^ 2) 3 q11EdgeS005G020082P07LogP3 q11EdgeS005G020082P07LogP4 q11EdgeS005G020082P07LogP3_exact hBridge19
theorem q11EdgeS005G020082P07LogP5_exact : (q11EdgeS005G020082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G020082P07LogP5 := by
  have hBridge1 : q11EdgeS005G020082P07LogP5 = N3.frac (12129579671277436887979978139118385837264815124486501346325110156213124619855809342393176161445036678438236867594801) (541737507649668312596568359254625912166321139749697436349983600397931578674179192035009457249353985392964914721102434470449) := by simp only [q11EdgeS005G020082P07LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082P07LogP4 = N3.frac (116701543786344873568135213858418431247151424651386117693344152428551346821494968972719816641) (153826487816669794857058052428729199350975029046917999253780554763601036039547860059920545645461441) := by simp only [q11EdgeS005G020082P07LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082P07LogY = N3.frac (-322392236569) (1876631018983) := by simp only [q11EdgeS005G020082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1876631018983 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1876631018983 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3521743981409172906354289 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-322392236569 : Int) * (-322392236569 : Int) * (3521743981409172906354289 : Int) = (103936754199962060891761 : Int) * 1876631018983 * 1876631018983 := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082P07LogY * q11EdgeS005G020082P07LogY) = N3.frac (103936754199962060891761) (3521743981409172906354289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P07LogY ^ 2) = (q11EdgeS005G020082P07LogY * q11EdgeS005G020082P07LogY) := pow_two q11EdgeS005G020082P07LogY
  have hBridge10 : (q11EdgeS005G020082P07LogY ^ 2) = N3.frac (103936754199962060891761) (3521743981409172906354289) := hBridge9.trans hBridge8
  have hInt11 : (153826487816669794857058052428729199350975029046917999253780554763601036039547860059920545645461441 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3521743981409172906354289 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (541737507649668312596568359254625912166321139749697436349983600397931578674179192035009457249353985392964914721102434470449 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (116701543786344873568135213858418431247151424651386117693344152428551346821494968972719816641 : Int) * (103936754199962060891761 : Int) * (541737507649668312596568359254625912166321139749697436349983600397931578674179192035009457249353985392964914721102434470449 : Int) = (12129579671277436887979978139118385837264815124486501346325110156213124619855809342393176161445036678438236867594801 : Int) * 153826487816669794857058052428729199350975029046917999253780554763601036039547860059920545645461441 * 3521743981409172906354289 := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082P07LogP4 * (q11EdgeS005G020082P07LogY ^ 2)) = N3.frac (12129579671277436887979978139118385837264815124486501346325110156213124619855809342393176161445036678438236867594801) (541737507649668312596568359254625912166321139749697436349983600397931578674179192035009457249353985392964914721102434470449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (541737507649668312596568359254625912166321139749697436349983600397931578674179192035009457249353985392964914721102434470449 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (541737507649668312596568359254625912166321139749697436349983600397931578674179192035009457249353985392964914721102434470449 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (12129579671277436887979978139118385837264815124486501346325110156213124619855809342393176161445036678438236867594801 : Int) * 541737507649668312596568359254625912166321139749697436349983600397931578674179192035009457249353985392964914721102434470449 = (12129579671277436887979978139118385837264815124486501346325110156213124619855809342393176161445036678438236867594801 : Int) * 541737507649668312596568359254625912166321139749697436349983600397931578674179192035009457249353985392964914721102434470449 := by decide +kernel
  have hBridge19 : (q11EdgeS005G020082P07LogP4 * (q11EdgeS005G020082P07LogY ^ 2)) = q11EdgeS005G020082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P07LogY ^ 2) 4 q11EdgeS005G020082P07LogP4 q11EdgeS005G020082P07LogP5 q11EdgeS005G020082P07LogP4_exact hBridge19
theorem q11EdgeS005G020082P07LogP6_exact : (q11EdgeS005G020082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G020082P07LogP6 := by
  have hBridge1 : q11EdgeS005G020082P07LogP6 = N3.frac (1260709140842419572395945753649429509759869423661880937190247829960374488848821527129078085170198291935135407403386183428918200533267334561) (1907860807068825147019534753708972070563769030682513328912794917082978119899782289901402005592582359323128510588558172524114497425041848860894905761) := by simp only [q11EdgeS005G020082P07LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082P07LogP5 = N3.frac (12129579671277436887979978139118385837264815124486501346325110156213124619855809342393176161445036678438236867594801) (541737507649668312596568359254625912166321139749697436349983600397931578674179192035009457249353985392964914721102434470449) := by simp only [q11EdgeS005G020082P07LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082P07LogY = N3.frac (-322392236569) (1876631018983) := by simp only [q11EdgeS005G020082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1876631018983 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1876631018983 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3521743981409172906354289 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-322392236569 : Int) * (-322392236569 : Int) * (3521743981409172906354289 : Int) = (103936754199962060891761 : Int) * 1876631018983 * 1876631018983 := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082P07LogY * q11EdgeS005G020082P07LogY) = N3.frac (103936754199962060891761) (3521743981409172906354289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P07LogY ^ 2) = (q11EdgeS005G020082P07LogY * q11EdgeS005G020082P07LogY) := pow_two q11EdgeS005G020082P07LogY
  have hBridge10 : (q11EdgeS005G020082P07LogY ^ 2) = N3.frac (103936754199962060891761) (3521743981409172906354289) := hBridge9.trans hBridge8
  have hInt11 : (541737507649668312596568359254625912166321139749697436349983600397931578674179192035009457249353985392964914721102434470449 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3521743981409172906354289 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1907860807068825147019534753708972070563769030682513328912794917082978119899782289901402005592582359323128510588558172524114497425041848860894905761 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (12129579671277436887979978139118385837264815124486501346325110156213124619855809342393176161445036678438236867594801 : Int) * (103936754199962060891761 : Int) * (1907860807068825147019534753708972070563769030682513328912794917082978119899782289901402005592582359323128510588558172524114497425041848860894905761 : Int) = (1260709140842419572395945753649429509759869423661880937190247829960374488848821527129078085170198291935135407403386183428918200533267334561 : Int) * 541737507649668312596568359254625912166321139749697436349983600397931578674179192035009457249353985392964914721102434470449 * 3521743981409172906354289 := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082P07LogP5 * (q11EdgeS005G020082P07LogY ^ 2)) = N3.frac (1260709140842419572395945753649429509759869423661880937190247829960374488848821527129078085170198291935135407403386183428918200533267334561) (1907860807068825147019534753708972070563769030682513328912794917082978119899782289901402005592582359323128510588558172524114497425041848860894905761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1907860807068825147019534753708972070563769030682513328912794917082978119899782289901402005592582359323128510588558172524114497425041848860894905761 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1907860807068825147019534753708972070563769030682513328912794917082978119899782289901402005592582359323128510588558172524114497425041848860894905761 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1260709140842419572395945753649429509759869423661880937190247829960374488848821527129078085170198291935135407403386183428918200533267334561 : Int) * 1907860807068825147019534753708972070563769030682513328912794917082978119899782289901402005592582359323128510588558172524114497425041848860894905761 = (1260709140842419572395945753649429509759869423661880937190247829960374488848821527129078085170198291935135407403386183428918200533267334561 : Int) * 1907860807068825147019534753708972070563769030682513328912794917082978119899782289901402005592582359323128510588558172524114497425041848860894905761 := by decide +kernel
  have hBridge19 : (q11EdgeS005G020082P07LogP5 * (q11EdgeS005G020082P07LogY ^ 2)) = q11EdgeS005G020082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P07LogY ^ 2) 5 q11EdgeS005G020082P07LogP5 q11EdgeS005G020082P07LogP6 q11EdgeS005G020082P07LogP5_exact hBridge19
def q11EdgeS005G020082P07LogPositive : QI := ⟨((190281366905 : Rat) / 549755813888), ((380562734327 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G020082P07LogPositive_exact : logPos q11EdgeS005G020082P07LogArgument q11EdgeS005G020082P07LogK = q11EdgeS005G020082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G020082P07LogArgument q11EdgeS005G020082P07LogK q11EdgeS005G020082P07LogDown q11EdgeS005G020082P07LogUp q11EdgeS005G020082P07LogY q11EdgeS005G020082P07LogH0 q11EdgeS005G020082P07LogP6 q11EdgeS005G020082P07LogPositive
    q11EdgeS005G020082P07LogDown_exact q11EdgeS005G020082P07LogUp_exact q11EdgeS005G020082P07LogY_exact q11EdgeS005G020082P07LogH0_exact q11EdgeS005G020082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G020082P07LogDown = N3.frac (777119391207) (1099511627776) := by simp only [q11EdgeS005G020082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G020082P07LogUp = N3.frac (97139923901) (137438953472) := by simp only [q11EdgeS005G020082P07LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G020082P07LogY = N3.frac (-322392236569) (1876631018983) := by simp only [q11EdgeS005G020082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G020082P07LogH0 = N3.frac (270845845438914967775161268051762232705374482677504736545676662940679528085507071206411700663714392195441210600527954681706996) (268160066286585814735301337831039826522328964176100230993241882196976131443718700057329681338430222769517632786945705062872255) := by simp only [q11EdgeS005G020082P07LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G020082P07LogP6 = N3.frac (1260709140842419572395945753649429509759869423661880937190247829960374488848821527129078085170198291935135407403386183428918200533267334561) (1907860807068825147019534753708972070563769030682513328912794917082978119899782289901402005592582359323128510588558172524114497425041848860894905761) := by simp only [q11EdgeS005G020082P07LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (777119391207 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G020082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1876631018983 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-322392236569 : Int) * 1 < (0 : Int) * 1876631018983 := by decide +kernel
  have hBridge16 : q11EdgeS005G020082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G020082P07LogY) = N3.frac (322392236569) (1876631018983) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-322392236569) (1876631018983))
  have hInt18 : (1876631018983 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (268160066286585814735301337831039826522328964176100230993241882196976131443718700057329681338430222769517632786945705062872255 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (503237498445944362410781806035427396733053753244129879543989191573904164272555171003398740408108988233603563568351928632433341981409016665 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-322392236569 : Int) * (270845845438914967775161268051762232705374482677504736545676662940679528085507071206411700663714392195441210600527954681706996 : Int) * (503237498445944362410781806035427396733053753244129879543989191573904164272555171003398740408108988233603563568351928632433341981409016665 : Int) = (-87318597876473483929644803131869751463690719097102099559051810592954029632158075360699809229985824642922730051257158922042592951174336724 : Int) * 1876631018983 * 268160066286585814735301337831039826522328964176100230993241882196976131443718700057329681338430222769517632786945705062872255 := by decide +kernel
  have hBridge22 : (q11EdgeS005G020082P07LogY * q11EdgeS005G020082P07LogH0) = N3.frac (-87318597876473483929644803131869751463690719097102099559051810592954029632158075360699809229985824642922730051257158922042592951174336724) (503237498445944362410781806035427396733053753244129879543989191573904164272555171003398740408108988233603563568351928632433341981409016665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (503237498445944362410781806035427396733053753244129879543989191573904164272555171003398740408108988233603563568351928632433341981409016665 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (503237498445944362410781806035427396733053753244129879543989191573904164272555171003398740408108988233603563568351928632433341981409016665 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-87318597876473483929644803131869751463690719097102099559051810592954029632158075360699809229985824642922730051257158922042592951174336724 : Int) * (503237498445944362410781806035427396733053753244129879543989191573904164272555171003398740408108988233603563568351928632433341981409016665 : Int) = (-174637195752946967859289606263739502927381438194204199118103621185908059264316150721399618459971649285845460102514317844085185902348673448 : Int) * 1 * 503237498445944362410781806035427396733053753244129879543989191573904164272555171003398740408108988233603563568351928632433341981409016665 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G020082P07LogY * q11EdgeS005G020082P07LogH0)) = N3.frac (-174637195752946967859289606263739502927381438194204199118103621185908059264316150721399618459971649285845460102514317844085185902348673448) (503237498445944362410781806035427396733053753244129879543989191573904164272555171003398740408108988233603563568351928632433341981409016665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1876631018983 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1907860807068825147019534753708972070563769030682513328912794917082978119899782289901402005592582359323128510588558172524114497425041848860894905761 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3580350770447298105063924290259450195411573255330783180397097760791932223111821988537525156355527697722912906985265028364701302442519214489239484819539187061063 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (322392236569 : Int) * (1260709140842419572395945753649429509759869423661880937190247829960374488848821527129078085170198291935135407403386183428918200533267334561 : Int) * (3580350770447298105063924290259450195411573255330783180397097760791932223111821988537525156355527697722912906985265028364701302442519214489239484819539187061063 : Int) = (406442839579170070734229565547037873602393517615750805370149808556323938104781722251057593433064098362191899066640672459681824102070904478309981761209 : Int) * 1876631018983 * 1907860807068825147019534753708972070563769030682513328912794917082978119899782289901402005592582359323128510588558172524114497425041848860894905761 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G020082P07LogY) * q11EdgeS005G020082P07LogP6) = N3.frac (406442839579170070734229565547037873602393517615750805370149808556323938104781722251057593433064098362191899066640672459681824102070904478309981761209) (3580350770447298105063924290259450195411573255330783180397097760791932223111821988537525156355527697722912906985265028364701302442519214489239484819539187061063) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1876631018983 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1876631018983 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3521743981409172906354289 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-322392236569 : Int) * (-322392236569 : Int) * (3521743981409172906354289 : Int) = (103936754199962060891761 : Int) * 1876631018983 * 1876631018983 := by decide +kernel
  have hBridge37 : (q11EdgeS005G020082P07LogY * q11EdgeS005G020082P07LogY) = N3.frac (103936754199962060891761) (3521743981409172906354289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G020082P07LogY ^ 2) = (q11EdgeS005G020082P07LogY * q11EdgeS005G020082P07LogY) := pow_two q11EdgeS005G020082P07LogY
  have hBridge39 : (q11EdgeS005G020082P07LogY ^ 2) = N3.frac (103936754199962060891761) (3521743981409172906354289) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (3521743981409172906354289 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (3521743981409172906354289 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 3521743981409172906354289 - (103936754199962060891761 : Int) * 1) * (3521743981409172906354289 : Int) = (3417807227209210845462528 : Int) * 1 * 3521743981409172906354289 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G020082P07LogY ^ 2)) = N3.frac (3417807227209210845462528) (3521743981409172906354289) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3580350770447298105063924290259450195411573255330783180397097760791932223111821988537525156355527697722912906985265028364701302442519214489239484819539187061063 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3521743981409172906354289 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (3474684362002490208496567353438682075548402546274521971181530329577422738630100735693761372640260153282917904446052976157933765891991902079206305903193700171776 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3417807227209210845462528 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (406442839579170070734229565547037873602393517615750805370149808556323938104781722251057593433064098362191899066640672459681824102070904478309981761209 : Int) * 3521743981409172906354289 * (3474684362002490208496567353438682075548402546274521971181530329577422738630100735693761372640260153282917904446052976157933765891991902079206305903193700171776 : Int) = (406442839579170070734229565547037873602393517615750805370149808556323938104781722251057593433064098362191899066640672459681824102070904478309981761209 : Int) * 3580350770447298105063924290259450195411573255330783180397097760791932223111821988537525156355527697722912906985265028364701302442519214489239484819539187061063 * (3417807227209210845462528 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G020082P07LogY) * q11EdgeS005G020082P07LogP6) / ((1 : Rat) - (q11EdgeS005G020082P07LogY ^ 2))) = N3.frac (406442839579170070734229565547037873602393517615750805370149808556323938104781722251057593433064098362191899066640672459681824102070904478309981761209) (3474684362002490208496567353438682075548402546274521971181530329577422738630100735693761372640260153282917904446052976157933765891991902079206305903193700171776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (3474684362002490208496567353438682075548402546274521971181530329577422738630100735693761372640260153282917904446052976157933765891991902079206305903193700171776 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (1737342181001245104248283676719341037774201273137260985590765164788711369315050367846880686320130076641458952223026488078966882945995951039603152951596850085888 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (406442839579170070734229565547037873602393517615750805370149808556323938104781722251057593433064098362191899066640672459681824102070904478309981761209 : Int) * (1737342181001245104248283676719341037774201273137260985590765164788711369315050367846880686320130076641458952223026488078966882945995951039603152951596850085888 : Int) = (406442839579170070734229565547037873602393517615750805370149808556323938104781722251057593433064098362191899066640672459681824102070904478309981761209 : Int) * 1 * 3474684362002490208496567353438682075548402546274521971181530329577422738630100735693761372640260153282917904446052976157933765891991902079206305903193700171776 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G020082P07LogY) * q11EdgeS005G020082P07LogP6) / ((1 : Rat) - (q11EdgeS005G020082P07LogY ^ 2)))) = N3.frac (406442839579170070734229565547037873602393517615750805370149808556323938104781722251057593433064098362191899066640672459681824102070904478309981761209) (1737342181001245104248283676719341037774201273137260985590765164788711369315050367846880686320130076641458952223026488078966882945995951039603152951596850085888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G020082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G020082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G020082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G020082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((97139923901 : Int) * 1099511627776 - (777119391207 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G020082P07LogUp - q11EdgeS005G020082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (777119391207 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (777119391207 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (777119391207 : Int) = (1 : Int) * 1099511627776 * (777119391207 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G020082P07LogUp - q11EdgeS005G020082P07LogDown) / q11EdgeS005G020082P07LogDown) = N3.frac (1) (777119391207) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (503237498445944362410781806035427396733053753244129879543989191573904164272555171003398740408108988233603563568351928632433341981409016665 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (1737342181001245104248283676719341037774201273137260985590765164788711369315050367846880686320130076641458952223026488078966882945995951039603152951596850085888 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (95553819955068480733655602219563757077581070022549354207492084063379125312327770231578437747607154215280242372266456844343178562029777307178173412337826754723840 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-174637195752946967859289606263739502927381438194204199118103621185908059264316150721399618459971649285845460102514317844085185902348673448 : Int) * 1737342181001245104248283676719341037774201273137260985590765164788711369315050367846880686320130076641458952223026488078966882945995951039603152951596850085888 - (406442839579170070734229565547037873602393517615750805370149808556323938104781722251057593433064098362191899066640672459681824102070904478309981761209 : Int) * 503237498445944362410781806035427396733053753244129879543989191573904164272555171003398740408108988233603563568351928632433341981409016665) * (95553819955068480733655602219563757077581070022549354207492084063379125312327770231578437747607154215280242372266456844343178562029777307178173412337826754723840 : Int) = (-33159792788130569991848563592462749212129731543635937379506416488091709954302594485723784868392095831364513881792928817933778297045900035771616136180752929786303 : Int) * 503237498445944362410781806035427396733053753244129879543989191573904164272555171003398740408108988233603563568351928632433341981409016665 * 1737342181001245104248283676719341037774201273137260985590765164788711369315050367846880686320130076641458952223026488078966882945995951039603152951596850085888 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G020082P07LogY * q11EdgeS005G020082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G020082P07LogY) * q11EdgeS005G020082P07LogP6) / ((1 : Rat) - (q11EdgeS005G020082P07LogY ^ 2))))) = N3.frac (-33159792788130569991848563592462749212129731543635937379506416488091709954302594485723784868392095831364513881792928817933778297045900035771616136180752929786303) (95553819955068480733655602219563757077581070022549354207492084063379125312327770231578437747607154215280242372266456844343178562029777307178173412337826754723840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G020082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (95553819955068480733655602219563757077581070022549354207492084063379125312327770231578437747607154215280242372266456844343178562029777307178173412337826754723840 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (9112722392565582345357475492435813625105006220107016964673241049135124713166024230153888487587657376792930829264302906450574737742402773588006345018179584000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-33159792788130569991848563592462749212129731543635937379506416488091709954302594485723784868392095831364513881792928817933778297045900035771616136180752929786303 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 95553819955068480733655602219563757077581070022549354207492084063379125312327770231578437747607154215280242372266456844343178562029777307178173412337826754723840) * (9112722392565582345357475492435813625105006220107016964673241049135124713166024230153888487587657376792930829264302906450574737742402773588006345018179584000000000000000000000 : Int) = (3154093561692980519894244924455690306353543118614372237006778503573432718014814152486128451539061062781473116559792241746891989969016428639981584927337289724299001911008983153 : Int) * 95553819955068480733655602219563757077581070022549354207492084063379125312327770231578437747607154215280242372266456844343178562029777307178173412337826754723840 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G020082P07LogY * q11EdgeS005G020082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G020082P07LogY) * q11EdgeS005G020082P07LogP6) / ((1 : Rat) - (q11EdgeS005G020082P07LogY ^ 2))))) + ((q11EdgeS005G020082P07LogK : Rat) * L2.lo)) = N3.frac (3154093561692980519894244924455690306353543118614372237006778503573432718014814152486128451539061062781473116559792241746891989969016428639981584927337289724299001911008983153) (9112722392565582345357475492435813625105006220107016964673241049135124713166024230153888487587657376792930829264302906450574737742402773588006345018179584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (503237498445944362410781806035427396733053753244129879543989191573904164272555171003398740408108988233603563568351928632433341981409016665 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1737342181001245104248283676719341037774201273137260985590765164788711369315050367846880686320130076641458952223026488078966882945995951039603152951596850085888 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (10617091106118720081517289135507084119731230002505483800832453784819902812480863359064270860845239357253360263585161871593686506892197478575352601370869639413760 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-174637195752946967859289606263739502927381438194204199118103621185908059264316150721399618459971649285845460102514317844085185902348673448 : Int) * 1737342181001245104248283676719341037774201273137260985590765164788711369315050367846880686320130076641458952223026488078966882945995951039603152951596850085888 + (406442839579170070734229565547037873602393517615750805370149808556323938104781722251057593433064098362191899066640672459681824102070904478309981761209 : Int) * 503237498445944362410781806035427396733053753244129879543989191573904164272555171003398740408108988233603563568351928632433341981409016665) * (10617091106118720081517289135507084119731230002505483800832453784819902812480863359064270860845239357253360263585161871593686506892197478575352601370869639413760 : Int) = (-3684421415935761959793317312410833000217285049708072271308203099708359001456329032688643935641751172636384784661313324511478258497877709393757404840739437339257 : Int) * 503237498445944362410781806035427396733053753244129879543989191573904164272555171003398740408108988233603563568351928632433341981409016665 * 1737342181001245104248283676719341037774201273137260985590765164788711369315050367846880686320130076641458952223026488078966882945995951039603152951596850085888 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G020082P07LogY * q11EdgeS005G020082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G020082P07LogY) * q11EdgeS005G020082P07LogP6) / ((1 : Rat) - (q11EdgeS005G020082P07LogY ^ 2))))) = N3.frac (-3684421415935761959793317312410833000217285049708072271308203099708359001456329032688643935641751172636384784661313324511478258497877709393757404840739437339257) (10617091106118720081517289135507084119731230002505483800832453784819902812480863359064270860845239357253360263585161871593686506892197478575352601370869639413760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (10617091106118720081517289135507084119731230002505483800832453784819902812480863359064270860845239357253360263585161871593686506892197478575352601370869639413760 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (777119391207 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (95553819955068480733655602219563757077581070022549354207492084063379125312327770231578437747607154215280242372266456844343178562029777307178173412337826754723840 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-3684421415935761959793317312410833000217285049708072271308203099708359001456329032688643935641751172636384784661313324511478258497877709393757404840739437339257 : Int) * 777119391207 + (1 : Int) * 10617091106118720081517289135507084119731230002505483800832453784819902812480863359064270860845239357253360263585161871593686506892197478575352601370869639413760) * (95553819955068480733655602219563757077581070022549354207492084063379125312327770231578437747607154215280242372266456844343178562029777307178173412337826754723840 : Int) = (-33159792743298898642345584132528650519482948141126911313602103567469859821857189367294963856555157668328683510795654168354123677572393658892751153557015455856193 : Int) * 10617091106118720081517289135507084119731230002505483800832453784819902812480863359064270860845239357253360263585161871593686506892197478575352601370869639413760 * 777119391207 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G020082P07LogY * q11EdgeS005G020082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G020082P07LogY) * q11EdgeS005G020082P07LogP6) / ((1 : Rat) - (q11EdgeS005G020082P07LogY ^ 2))))) + ((q11EdgeS005G020082P07LogUp - q11EdgeS005G020082P07LogDown) / q11EdgeS005G020082P07LogDown)) = N3.frac (-33159792743298898642345584132528650519482948141126911313602103567469859821857189367294963856555157668328683510795654168354123677572393658892751153557015455856193) (95553819955068480733655602219563757077581070022549354207492084063379125312327770231578437747607154215280242372266456844343178562029777307178173412337826754723840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G020082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (95553819955068480733655602219563757077581070022549354207492084063379125312327770231578437747607154215280242372266456844343178562029777307178173412337826754723840 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (9112722392565582345357475492435813625105006220107016964673241049135124713166024230153888487587657376792930829264302906450574737742402773588006345018179584000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-33159792743298898642345584132528650519482948141126911313602103567469859821857189367294963856555157668328683510795654168354123677572393658892751153557015455856193 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 95553819955068480733655602219563757077581070022549354207492084063379125312327770231578437747607154215280242372266456844343178562029777307178173412337826754723840) * (9112722392565582345357475492435813625105006220107016964673241049135124713166024230153888487587657376792930829264302906450574737742402773588006345018179584000000000000000000000 : Int) = (3154093565968461872662049383063284526837364892594378438081559348323302969351188168531908646503399931234251819175995721875650884111717847871702333941788054498362891739913881487 : Int) * 95553819955068480733655602219563757077581070022549354207492084063379125312327770231578437747607154215280242372266456844343178562029777307178173412337826754723840 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G020082P07LogY * q11EdgeS005G020082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G020082P07LogY) * q11EdgeS005G020082P07LogP6) / ((1 : Rat) - (q11EdgeS005G020082P07LogY ^ 2))))) + ((q11EdgeS005G020082P07LogUp - q11EdgeS005G020082P07LogDown) / q11EdgeS005G020082P07LogDown)) + ((q11EdgeS005G020082P07LogK : Rat) * L2.hi)) = N3.frac (3154093565968461872662049383063284526837364892594378438081559348323302969351188168531908646503399931234251819175995721875650884111717847871702333941788054498362891739913881487) (9112722392565582345357475492435813625105006220107016964673241049135124713166024230153888487587657376792930829264302906450574737742402773588006345018179584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (9112722392565582345357475492435813625105006220107016964673241049135124713166024230153888487587657376792930829264302906450574737742402773588006345018179584000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (380562733810 : Int) * 9112722392565582345357475492435813625105006220107016964673241049135124713166024230153888487587657376792930829264302906450574737742402773588006345018179584000000000000000000000 ≤ (3154093561692980519894244924455690306353543118614372237006778503573432718014814152486128451539061062781473116559792241746891989969016428639981584927337289724299001911008983153 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (3154093561692980519894244924455690306353543118614372237006778503573432718014814152486128451539061062781473116559792241746891989969016428639981584927337289724299001911008983153 : Int) * 1099511627776 < ((380562733810 : Int)+1) * 9112722392565582345357475492435813625105006220107016964673241049135124713166024230153888487587657376792930829264302906450574737742402773588006345018179584000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G020082P07LogY * q11EdgeS005G020082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G020082P07LogY) * q11EdgeS005G020082P07LogP6) / ((1 : Rat) - (q11EdgeS005G020082P07LogY ^ 2))))) + ((q11EdgeS005G020082P07LogK : Rat) * L2.lo))) = N3.frac (380562733810) 1099511627776 := root129_rdn_cert (380562733810 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (9112722392565582345357475492435813625105006220107016964673241049135124713166024230153888487587657376792930829264302906450574737742402773588006345018179584000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((380562734327 : Int)-1) * 9112722392565582345357475492435813625105006220107016964673241049135124713166024230153888487587657376792930829264302906450574737742402773588006345018179584000000000000000000000 < (3154093565968461872662049383063284526837364892594378438081559348323302969351188168531908646503399931234251819175995721875650884111717847871702333941788054498362891739913881487 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (3154093565968461872662049383063284526837364892594378438081559348323302969351188168531908646503399931234251819175995721875650884111717847871702333941788054498362891739913881487 : Int) * 1099511627776 ≤ (380562734327 : Int) * 9112722392565582345357475492435813625105006220107016964673241049135124713166024230153888487587657376792930829264302906450574737742402773588006345018179584000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G020082P07LogY * q11EdgeS005G020082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G020082P07LogY) * q11EdgeS005G020082P07LogP6) / ((1 : Rat) - (q11EdgeS005G020082P07LogY ^ 2))))) + ((q11EdgeS005G020082P07LogUp - q11EdgeS005G020082P07LogDown) / q11EdgeS005G020082P07LogDown)) + ((q11EdgeS005G020082P07LogK : Rat) * L2.hi))) = N3.frac (380562734327) 1099511627776 := root129_rup_cert (380562734327 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G020082P07LogPositive.lo = N3.frac (190281366905) (549755813888) := by simp only [q11EdgeS005G020082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G020082P07LogPositive.hi = N3.frac (380562734327) (1099511627776) := by simp only [q11EdgeS005G020082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (380562733810 : Int) * 549755813888 = (190281366905 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G020082P07LogY * q11EdgeS005G020082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G020082P07LogY) * q11EdgeS005G020082P07LogP6) / ((1 : Rat) - (q11EdgeS005G020082P07LogY ^ 2))))) + ((q11EdgeS005G020082P07LogK : Rat) * L2.lo))) = q11EdgeS005G020082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (380562734327 : Int) * 1099511627776 = (380562734327 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G020082P07LogY * q11EdgeS005G020082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G020082P07LogY) * q11EdgeS005G020082P07LogP6) / ((1 : Rat) - (q11EdgeS005G020082P07LogY ^ 2))))) + ((q11EdgeS005G020082P07LogUp - q11EdgeS005G020082P07LogDown) / q11EdgeS005G020082P07LogDown)) + ((q11EdgeS005G020082P07LogK : Rat) * L2.hi))) = q11EdgeS005G020082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G020082P07LogValue : QI := ⟨((190281366905 : Rat) / 549755813888), ((380562734327 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G020082P07LogValue_exact : logI q11EdgeS005G020082P07LogArgument = q11EdgeS005G020082P07LogValue := by
  refine q11LogI082_exact q11EdgeS005G020082P07LogArgument q11EdgeS005G020082P07LogK q11EdgeS005G020082P07LogPositive q11EdgeS005G020082P07LogValue q11EdgeS005G020082P07LogK_exact q11EdgeS005G020082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G020082P07LogArgument = N3.frac (12274770637440238421092926429510299133346009) (8683513239312528574108557501479273906640625) := by simp only [q11EdgeS005G020082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (8683513239312528574108557501479273906640625 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 8683513239312528574108557501479273906640625 < (12274770637440238421092926429510299133346009 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G020082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G020082P07LogPositive.lo = N3.frac (190281366905) (549755813888) := by simp only [q11EdgeS005G020082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G020082P07LogPositive.hi = N3.frac (380562734327) (1099511627776) := by simp only [q11EdgeS005G020082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G020082P07LogValue.lo = N3.frac (190281366905) (549755813888) := by simp only [q11EdgeS005G020082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G020082P07LogValue.hi = N3.frac (380562734327) (1099511627776) := by simp only [q11EdgeS005G020082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (190281366905 : Int) * 549755813888 = (190281366905 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G020082P07LogPositive.lo = q11EdgeS005G020082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (380562734327 : Int) * 1099511627776 = (380562734327 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G020082P07LogPositive.hi = q11EdgeS005G020082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G020082P07AtanMagnitude : Rat := ((2159859044440879297253 : Rat) / 2758582887206250000000)
def q11EdgeS005G020082P07AtanReduced : Rat := ((2159859044440879297253 : Rat) / 2758582887206250000000)
def q11EdgeS005G020082P07AtanRatio : Rat := ((363687516144767189012 : Rat) / 17513908682147637891759)
def q11EdgeS005G020082P07AtanDown : Rat := ((22832062227 : Rat) / 1099511627776)
def q11EdgeS005G020082P07AtanUp : Rat := ((5708015557 : Rat) / 274877906944)
def q11EdgeS005G020082P07AtanIndex : Nat := 3
theorem q11EdgeS005G020082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G020082P07AtanArgument = q11EdgeS005G020082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS005G020082P07AtanArgument = N3.frac (-2159859044440879297253) (2758582887206250000000) := by simp only [q11EdgeS005G020082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (2758582887206250000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-2159859044440879297253 : Int) * 1 < (0 : Int) * 2758582887206250000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G020082P07AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G020082P07AtanArgument) = N3.frac (2159859044440879297253) (2758582887206250000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-2159859044440879297253) (2758582887206250000000))
  have hBridge8 : q11EdgeS005G020082P07AtanMagnitude = N3.frac (2159859044440879297253) (2758582887206250000000) := by simp only [q11EdgeS005G020082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (2758582887206250000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2758582887206250000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2159859044440879297253 : Int) * 2758582887206250000000 = (2159859044440879297253 : Int) * 2758582887206250000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G020082P07AtanArgument) = q11EdgeS005G020082P07AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G020082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS005G020082P07AtanMagnitude = q11EdgeS005G020082P07AtanReduced := by
  have hBridge1 : q11EdgeS005G020082P07AtanMagnitude = N3.frac (2159859044440879297253) (2758582887206250000000) := by simp only [q11EdgeS005G020082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (2758582887206250000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (2159859044440879297253 : Int) * 1 ≤ (1 : Int) * 2758582887206250000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G020082P07AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G020082P07AtanReduced = N3.frac (2159859044440879297253) (2758582887206250000000) := by simp only [q11EdgeS005G020082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (2758582887206250000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (2758582887206250000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2159859044440879297253 : Int) * 2758582887206250000000 = (2159859044440879297253 : Int) * 2758582887206250000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G020082P07AtanMagnitude = q11EdgeS005G020082P07AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G020082P07AtanIndex_exact : atIdx q11EdgeS005G020082P07AtanReduced = q11EdgeS005G020082P07AtanIndex := by
  have hBridge1 : q11EdgeS005G020082P07AtanReduced = N3.frac (2159859044440879297253) (2758582887206250000000) := by simp only [q11EdgeS005G020082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (2758582887206250000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 2758582887206250000000 ≤ (2159859044440879297253 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G020082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (2758582887206250000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 2758582887206250000000 ≤ (2159859044440879297253 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G020082P07AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (2758582887206250000000 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 2758582887206250000000 ≤ (2159859044440879297253 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G020082P07AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G020082P07AtanIndex]
theorem q11EdgeS005G020082P07AtanRatio_exact : (q11EdgeS005G020082P07AtanReduced - (q11EdgeS005G020082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS005G020082P07AtanReduced * ((q11EdgeS005G020082P07AtanIndex : Rat) / 4)) = q11EdgeS005G020082P07AtanRatio := by
  have hBridge1 : q11EdgeS005G020082P07AtanReduced = N3.frac (2159859044440879297253) (2758582887206250000000) := by simp only [q11EdgeS005G020082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G020082P07AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G020082P07AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G020082P07AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G020082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2758582887206250000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2758582887206250000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((2159859044440879297253 : Int) * 4 - (3 : Int) * 2758582887206250000000) * (2758582887206250000000 : Int) = (90921879036191797253 : Int) * 2758582887206250000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G020082P07AtanReduced - ((q11EdgeS005G020082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (90921879036191797253) (2758582887206250000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2758582887206250000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3678110516275000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2159859044440879297253 : Int) * (3 : Int) * (3678110516275000000000 : Int) = (2159859044440879297253 : Int) * 2758582887206250000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G020082P07AtanReduced * ((q11EdgeS005G020082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (2159859044440879297253) (3678110516275000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (3678110516275000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3678110516275000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 3678110516275000000000 + (2159859044440879297253 : Int) * 1) * (3678110516275000000000 : Int) = (5837969560715879297253 : Int) * 1 * 3678110516275000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G020082P07AtanReduced * ((q11EdgeS005G020082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (5837969560715879297253) (3678110516275000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2758582887206250000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (3678110516275000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (17513908682147637891759 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5837969560715879297253 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (90921879036191797253 : Int) * 3678110516275000000000 * (17513908682147637891759 : Int) = (363687516144767189012 : Int) * 2758582887206250000000 * (5837969560715879297253 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G020082P07AtanReduced - ((q11EdgeS005G020082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G020082P07AtanReduced * ((q11EdgeS005G020082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (363687516144767189012) (17513908682147637891759) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G020082P07AtanRatio = N3.frac (363687516144767189012) (17513908682147637891759) := by simp only [q11EdgeS005G020082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (17513908682147637891759 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (17513908682147637891759 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (363687516144767189012 : Int) * 17513908682147637891759 = (363687516144767189012 : Int) * 17513908682147637891759 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G020082P07AtanReduced - ((q11EdgeS005G020082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G020082P07AtanReduced * ((q11EdgeS005G020082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G020082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G020082P07AtanDown_exact : rdn q11EdgeS005G020082P07AtanRatio = q11EdgeS005G020082P07AtanDown := by
  have hBridge1 : q11EdgeS005G020082P07AtanRatio = N3.frac (363687516144767189012) (17513908682147637891759) := by simp only [q11EdgeS005G020082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (17513908682147637891759 : Nat) := by decide +kernel
  have hInt3 : (22832062227 : Int) * 17513908682147637891759 ≤ (363687516144767189012 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (363687516144767189012 : Int) * 1099511627776 < ((22832062227 : Int)+1) * 17513908682147637891759 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G020082P07AtanRatio) = N3.frac (22832062227) 1099511627776 := root129_rdn_cert (22832062227 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G020082P07AtanDown = N3.frac (22832062227) (1099511627776) := by simp only [q11EdgeS005G020082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (22832062227 : Int) * 1099511627776 = (22832062227 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G020082P07AtanRatio) = q11EdgeS005G020082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G020082P07AtanUp_exact : rup q11EdgeS005G020082P07AtanRatio = q11EdgeS005G020082P07AtanUp := by
  have hBridge1 : q11EdgeS005G020082P07AtanRatio = N3.frac (363687516144767189012) (17513908682147637891759) := by simp only [q11EdgeS005G020082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (17513908682147637891759 : Nat) := by decide +kernel
  have hInt3 : ((22832062228 : Int)-1) * 17513908682147637891759 < (363687516144767189012 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (363687516144767189012 : Int) * 1099511627776 ≤ (22832062228 : Int) * 17513908682147637891759 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G020082P07AtanRatio) = N3.frac (22832062228) 1099511627776 := root129_rup_cert (22832062228 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G020082P07AtanUp = N3.frac (5708015557) (274877906944) := by simp only [q11EdgeS005G020082P07AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (22832062228 : Int) * 274877906944 = (5708015557 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G020082P07AtanRatio) = q11EdgeS005G020082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G020082P07AtanH0 : Rat := ((994023341294824952288225838407502073638591244152142940255941758547862239971059809583283353395860503197764391835283031426117 : Rat) / (385 * 2 ^ 400))
def q11EdgeS005G020082P07AtanH1 : Rat := ((822142308836377776979805419433950726042960857647914227952650741240626483975766573718474146600126601 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS005G020082P07AtanH2 : Rat := ((136005334346317503193125929423165324021917851304837143097745881295566471157 : Rat) / (385 * 2 ^ 240))
def q11EdgeS005G020082P07AtanH3 : Rat := ((16071128058643191185942742948001325507009402779511 : Rat) / (77 * 2 ^ 160))
def q11EdgeS005G020082P07AtanH4 : Rat := ((13293492288171082519972175 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G020082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G020082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G020082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G020082P07AtanP1 : Rat := ((521303065537600199529 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G020082P07AtanP2 : Rat := ((271756886138899488807172487303620611821841 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G020082P07AtanP3 : Rat := ((141667697825160875453764311206263041920646607362203777800112889 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G020082P07AtanP4 : Rat := ((73851805163910781109751167219906783068082825210766502024395477700203054805124629281 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G020082P07AtanP5 : Rat := ((38499172427432262770752653333621406572644211254413694129452170264599394829508879258224369178177755808649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G020082P07AtanP6 : Rat := ((20069736607081091440967710278387891613591607659032513531155552475740988211478846587623914536574185602308796484544141143926321 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G020082P07AtanH6_exact : hsum (-q11EdgeS005G020082P07AtanDown ^ 2) 6 0 = q11EdgeS005G020082P07AtanH6 := by
  have hBridge1 : q11EdgeS005G020082P07AtanDown = N3.frac (22832062227) (1099511627776) := by simp only [q11EdgeS005G020082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22832062227 : Int) * (22832062227 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (521303065537600199529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G020082P07AtanDown * q11EdgeS005G020082P07AtanDown) = N3.frac (521303065537600199529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P07AtanDown ^ 2) = (q11EdgeS005G020082P07AtanDown * q11EdgeS005G020082P07AtanDown) := pow_two q11EdgeS005G020082P07AtanDown
  have hBridge8 : (q11EdgeS005G020082P07AtanDown ^ 2) = N3.frac (521303065537600199529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082P07AtanDown ^ 2)) = N3.frac (-521303065537600199529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (521303065537600199529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082P07AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G020082P07AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G020082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G020082P07AtanH5_exact : hsum (-q11EdgeS005G020082P07AtanDown ^ 2) 5 1 = q11EdgeS005G020082P07AtanH5 := by
  have hBridge1 : q11EdgeS005G020082P07AtanDown = N3.frac (22832062227) (1099511627776) := by simp only [q11EdgeS005G020082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22832062227 : Int) * (22832062227 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (521303065537600199529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G020082P07AtanDown * q11EdgeS005G020082P07AtanDown) = N3.frac (521303065537600199529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P07AtanDown ^ 2) = (q11EdgeS005G020082P07AtanDown * q11EdgeS005G020082P07AtanDown) := pow_two q11EdgeS005G020082P07AtanDown
  have hBridge8 : (q11EdgeS005G020082P07AtanDown ^ 2) = N3.frac (521303065537600199529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082P07AtanDown ^ 2)) = N3.frac (-521303065537600199529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (521303065537600199529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082P07AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G020082P07AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G020082P07AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G020082P07AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-521303065537600199529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G020082P07AtanDown ^ 2)) * q11EdgeS005G020082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G020082P07AtanDown ^ 2)) * q11EdgeS005G020082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G020082P07AtanDown ^ 2)) * q11EdgeS005G020082P07AtanH6)) = q11EdgeS005G020082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G020082P07AtanDown ^ 2) 5 0 q11EdgeS005G020082P07AtanH6 q11EdgeS005G020082P07AtanH5 q11EdgeS005G020082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0dd8a8d1dbc46dca : q11EdgeS005G020082P07AtanH4 = N3.frac (13293492288171082519972175) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G020082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P07AtanH4_exact : hsum (-q11EdgeS005G020082P07AtanDown ^ 2) 4 2 = q11EdgeS005G020082P07AtanH4 := by
  have hBridge1 : q11EdgeS005G020082P07AtanDown = N3.frac (22832062227) (1099511627776) := by simp only [q11EdgeS005G020082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22832062227 : Int) * (22832062227 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (521303065537600199529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G020082P07AtanDown * q11EdgeS005G020082P07AtanDown) = N3.frac (521303065537600199529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P07AtanDown ^ 2) = (q11EdgeS005G020082P07AtanDown * q11EdgeS005G020082P07AtanDown) := pow_two q11EdgeS005G020082P07AtanDown
  have hBridge8 : (q11EdgeS005G020082P07AtanDown ^ 2) = N3.frac (521303065537600199529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082P07AtanDown ^ 2)) = N3.frac (-521303065537600199529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (521303065537600199529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082P07AtanH4 = N3.frac (13293492288171082519972175) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0dd8a8d1dbc46dca
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G020082P07AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G020082P07AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-521303065537600199529 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-521303065537600199529 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G020082P07AtanDown ^ 2)) * q11EdgeS005G020082P07AtanH5) = N3.frac (-521303065537600199529) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-521303065537600199529 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13293492288171082519972175 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G020082P07AtanDown ^ 2)) * q11EdgeS005G020082P07AtanH5)) = N3.frac (13293492288171082519972175) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13293492288171082519972175 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13293492288171082519972175 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G020082P07AtanDown ^ 2)) * q11EdgeS005G020082P07AtanH5)) = q11EdgeS005G020082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G020082P07AtanDown ^ 2) 4 1 q11EdgeS005G020082P07AtanH5 q11EdgeS005G020082P07AtanH4 q11EdgeS005G020082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5e520092f4978699 : q11EdgeS005G020082P07AtanH3 = N3.frac (16071128058643191185942742948001325507009402779511) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G020082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P07AtanH3_exact : hsum (-q11EdgeS005G020082P07AtanDown ^ 2) 3 3 = q11EdgeS005G020082P07AtanH3 := by
  have hBridge1 : q11EdgeS005G020082P07AtanDown = N3.frac (22832062227) (1099511627776) := by simp only [q11EdgeS005G020082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22832062227 : Int) * (22832062227 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (521303065537600199529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G020082P07AtanDown * q11EdgeS005G020082P07AtanDown) = N3.frac (521303065537600199529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P07AtanDown ^ 2) = (q11EdgeS005G020082P07AtanDown * q11EdgeS005G020082P07AtanDown) := pow_two q11EdgeS005G020082P07AtanDown
  have hBridge8 : (q11EdgeS005G020082P07AtanDown ^ 2) = N3.frac (521303065537600199529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082P07AtanDown ^ 2)) = N3.frac (-521303065537600199529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (521303065537600199529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082P07AtanH3 = N3.frac (16071128058643191185942742948001325507009402779511) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5e520092f4978699
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G020082P07AtanH4 = N3.frac (13293492288171082519972175) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0dd8a8d1dbc46dca
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-521303065537600199529 : Int) * (13293492288171082519972175 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-769993142391559185398601696826815600836456175 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G020082P07AtanDown ^ 2)) * q11EdgeS005G020082P07AtanH4) = N3.frac (-769993142391559185398601696826815600836456175) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-769993142391559185398601696826815600836456175 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16071128058643191185942742948001325507009402779511 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G020082P07AtanDown ^ 2)) * q11EdgeS005G020082P07AtanH4)) = N3.frac (16071128058643191185942742948001325507009402779511) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16071128058643191185942742948001325507009402779511 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16071128058643191185942742948001325507009402779511 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G020082P07AtanDown ^ 2)) * q11EdgeS005G020082P07AtanH4)) = q11EdgeS005G020082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G020082P07AtanDown ^ 2) 3 2 q11EdgeS005G020082P07AtanH4 q11EdgeS005G020082P07AtanH3 q11EdgeS005G020082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_08dd31e11cc8d898 : q11EdgeS005G020082P07AtanH2 = N3.frac (136005334346317503193125929423165324021917851304837143097745881295566471157) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G020082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P07AtanH2_exact : hsum (-q11EdgeS005G020082P07AtanDown ^ 2) 2 4 = q11EdgeS005G020082P07AtanH2 := by
  have hBridge1 : q11EdgeS005G020082P07AtanDown = N3.frac (22832062227) (1099511627776) := by simp only [q11EdgeS005G020082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22832062227 : Int) * (22832062227 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (521303065537600199529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G020082P07AtanDown * q11EdgeS005G020082P07AtanDown) = N3.frac (521303065537600199529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P07AtanDown ^ 2) = (q11EdgeS005G020082P07AtanDown * q11EdgeS005G020082P07AtanDown) := pow_two q11EdgeS005G020082P07AtanDown
  have hBridge8 : (q11EdgeS005G020082P07AtanDown ^ 2) = N3.frac (521303065537600199529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082P07AtanDown ^ 2)) = N3.frac (-521303065537600199529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (521303065537600199529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082P07AtanH2 = N3.frac (136005334346317503193125929423165324021917851304837143097745881295566471157) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_08dd31e11cc8d898
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G020082P07AtanH3 = N3.frac (16071128058643191185942742948001325507009402779511) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5e520092f4978699
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-521303065537600199529 : Int) * (16071128058643191185942742948001325507009402779511 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-8377928323618036957595626807880339359681750917103335523559240793050319 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G020082P07AtanDown ^ 2)) * q11EdgeS005G020082P07AtanH3) = N3.frac (-8377928323618036957595626807880339359681750917103335523559240793050319) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-8377928323618036957595626807880339359681750917103335523559240793050319 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136005334346317503193125929423165324021917851304837143097745881295566471157 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G020082P07AtanDown ^ 2)) * q11EdgeS005G020082P07AtanH3)) = N3.frac (136005334346317503193125929423165324021917851304837143097745881295566471157) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136005334346317503193125929423165324021917851304837143097745881295566471157 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136005334346317503193125929423165324021917851304837143097745881295566471157 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G020082P07AtanDown ^ 2)) * q11EdgeS005G020082P07AtanH3)) = q11EdgeS005G020082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G020082P07AtanDown ^ 2) 2 3 q11EdgeS005G020082P07AtanH3 q11EdgeS005G020082P07AtanH2 q11EdgeS005G020082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c8e04c384e0b5c69 : q11EdgeS005G020082P07AtanH1 = N3.frac (822142308836377776979805419433950726042960857647914227952650741240626483975766573718474146600126601) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G020082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P07AtanH1_exact : hsum (-q11EdgeS005G020082P07AtanDown ^ 2) 1 5 = q11EdgeS005G020082P07AtanH1 := by
  have hBridge1 : q11EdgeS005G020082P07AtanDown = N3.frac (22832062227) (1099511627776) := by simp only [q11EdgeS005G020082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22832062227 : Int) * (22832062227 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (521303065537600199529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G020082P07AtanDown * q11EdgeS005G020082P07AtanDown) = N3.frac (521303065537600199529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P07AtanDown ^ 2) = (q11EdgeS005G020082P07AtanDown * q11EdgeS005G020082P07AtanDown) := pow_two q11EdgeS005G020082P07AtanDown
  have hBridge8 : (q11EdgeS005G020082P07AtanDown ^ 2) = N3.frac (521303065537600199529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082P07AtanDown ^ 2)) = N3.frac (-521303065537600199529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (521303065537600199529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082P07AtanH1 = N3.frac (822142308836377776979805419433950726042960857647914227952650741240626483975766573718474146600126601) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c8e04c384e0b5c69
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G020082P07AtanH2 = N3.frac (136005334346317503193125929423165324021917851304837143097745881295566471157) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_08dd31e11cc8d898
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-521303065537600199529 : Int) * (136005334346317503193125929423165324021917851304837143097745881295566471157 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-70899997724201580759312480442279359693461153132362825653425923642703483260012680122085623485053 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G020082P07AtanDown ^ 2)) * q11EdgeS005G020082P07AtanH2) = N3.frac (-70899997724201580759312480442279359693461153132362825653425923642703483260012680122085623485053) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-70899997724201580759312480442279359693461153132362825653425923642703483260012680122085623485053 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822142308836377776979805419433950726042960857647914227952650741240626483975766573718474146600126601 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G020082P07AtanDown ^ 2)) * q11EdgeS005G020082P07AtanH2)) = N3.frac (822142308836377776979805419433950726042960857647914227952650741240626483975766573718474146600126601) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822142308836377776979805419433950726042960857647914227952650741240626483975766573718474146600126601 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822142308836377776979805419433950726042960857647914227952650741240626483975766573718474146600126601 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G020082P07AtanDown ^ 2)) * q11EdgeS005G020082P07AtanH2)) = q11EdgeS005G020082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G020082P07AtanDown ^ 2) 1 4 q11EdgeS005G020082P07AtanH2 q11EdgeS005G020082P07AtanH1 q11EdgeS005G020082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ee9f900e93406963 : q11EdgeS005G020082P07AtanH0 = N3.frac (994023341294824952288225838407502073638591244152142940255941758547862239971059809583283353395860503197764391835283031426117) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G020082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P07AtanH0_exact : hsum (-q11EdgeS005G020082P07AtanDown ^ 2) 0 6 = q11EdgeS005G020082P07AtanH0 := by
  have hBridge1 : q11EdgeS005G020082P07AtanDown = N3.frac (22832062227) (1099511627776) := by simp only [q11EdgeS005G020082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22832062227 : Int) * (22832062227 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (521303065537600199529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G020082P07AtanDown * q11EdgeS005G020082P07AtanDown) = N3.frac (521303065537600199529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P07AtanDown ^ 2) = (q11EdgeS005G020082P07AtanDown * q11EdgeS005G020082P07AtanDown) := pow_two q11EdgeS005G020082P07AtanDown
  have hBridge8 : (q11EdgeS005G020082P07AtanDown ^ 2) = N3.frac (521303065537600199529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082P07AtanDown ^ 2)) = N3.frac (-521303065537600199529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (521303065537600199529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082P07AtanH0 = N3.frac (994023341294824952288225838407502073638591244152142940255941758547862239971059809583283353395860503197764391835283031426117) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ee9f900e93406963
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G020082P07AtanH1 = N3.frac (822142308836377776979805419433950726042960857647914227952650741240626483975766573718474146600126601) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c8e04c384e0b5c69
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-521303065537600199529 : Int) * (822142308836377776979805419433950726042960857647914227952650741240626483975766573718474146600126601 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-142861768634854729303042813657497978345486087108112183862093720287094505424050349130107616992561905058329374224753523643 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G020082P07AtanDown ^ 2)) * q11EdgeS005G020082P07AtanH1) = N3.frac (-142861768634854729303042813657497978345486087108112183862093720287094505424050349130107616992561905058329374224753523643) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-142861768634854729303042813657497978345486087108112183862093720287094505424050349130107616992561905058329374224753523643 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (994023341294824952288225838407502073638591244152142940255941758547862239971059809583283353395860503197764391835283031426117 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G020082P07AtanDown ^ 2)) * q11EdgeS005G020082P07AtanH1)) = N3.frac (994023341294824952288225838407502073638591244152142940255941758547862239971059809583283353395860503197764391835283031426117) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (994023341294824952288225838407502073638591244152142940255941758547862239971059809583283353395860503197764391835283031426117 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (994023341294824952288225838407502073638591244152142940255941758547862239971059809583283353395860503197764391835283031426117 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G020082P07AtanDown ^ 2)) * q11EdgeS005G020082P07AtanH1)) = q11EdgeS005G020082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G020082P07AtanDown ^ 2) 0 5 q11EdgeS005G020082P07AtanH1 q11EdgeS005G020082P07AtanH0 q11EdgeS005G020082P07AtanH1_exact hBridge33
theorem q11EdgeS005G020082P07AtanP0_exact : (q11EdgeS005G020082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G020082P07AtanP0 := by
  have hBridge1 : q11EdgeS005G020082P07AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G020082P07AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G020082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_20e0d35ee8a778d1 : q11EdgeS005G020082P07AtanP1 = N3.frac (521303065537600199529) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G020082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P07AtanP1_exact : (q11EdgeS005G020082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G020082P07AtanP1 := by
  have hBridge1 : q11EdgeS005G020082P07AtanP1 = N3.frac (521303065537600199529) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_20e0d35ee8a778d1
  have hBridge2 : q11EdgeS005G020082P07AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G020082P07AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082P07AtanDown = N3.frac (22832062227) (1099511627776) := by simp only [q11EdgeS005G020082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22832062227 : Int) * (22832062227 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (521303065537600199529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G020082P07AtanDown * q11EdgeS005G020082P07AtanDown) = N3.frac (521303065537600199529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P07AtanDown ^ 2) = (q11EdgeS005G020082P07AtanDown * q11EdgeS005G020082P07AtanDown) := pow_two q11EdgeS005G020082P07AtanDown
  have hBridge10 : (q11EdgeS005G020082P07AtanDown ^ 2) = N3.frac (521303065537600199529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (521303065537600199529 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (521303065537600199529 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G020082P07AtanP0 * (q11EdgeS005G020082P07AtanDown ^ 2)) = N3.frac (521303065537600199529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (521303065537600199529 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (521303065537600199529 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G020082P07AtanP0 * (q11EdgeS005G020082P07AtanDown ^ 2)) = q11EdgeS005G020082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P07AtanDown ^ 2) 0 q11EdgeS005G020082P07AtanP0 q11EdgeS005G020082P07AtanP1 q11EdgeS005G020082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_23f1d27165ff348c : q11EdgeS005G020082P07AtanP2 = N3.frac (271756886138899488807172487303620611821841) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G020082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P07AtanP2_exact : (q11EdgeS005G020082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G020082P07AtanP2 := by
  have hBridge1 : q11EdgeS005G020082P07AtanP2 = N3.frac (271756886138899488807172487303620611821841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_23f1d27165ff348c
  have hBridge2 : q11EdgeS005G020082P07AtanP1 = N3.frac (521303065537600199529) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_20e0d35ee8a778d1
  have hBridge3 : q11EdgeS005G020082P07AtanDown = N3.frac (22832062227) (1099511627776) := by simp only [q11EdgeS005G020082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22832062227 : Int) * (22832062227 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (521303065537600199529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G020082P07AtanDown * q11EdgeS005G020082P07AtanDown) = N3.frac (521303065537600199529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P07AtanDown ^ 2) = (q11EdgeS005G020082P07AtanDown * q11EdgeS005G020082P07AtanDown) := pow_two q11EdgeS005G020082P07AtanDown
  have hBridge10 : (q11EdgeS005G020082P07AtanDown ^ 2) = N3.frac (521303065537600199529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (521303065537600199529 : Int) * (521303065537600199529 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (271756886138899488807172487303620611821841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G020082P07AtanP1 * (q11EdgeS005G020082P07AtanDown ^ 2)) = N3.frac (271756886138899488807172487303620611821841) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (271756886138899488807172487303620611821841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (271756886138899488807172487303620611821841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G020082P07AtanP1 * (q11EdgeS005G020082P07AtanDown ^ 2)) = q11EdgeS005G020082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P07AtanDown ^ 2) 1 q11EdgeS005G020082P07AtanP1 q11EdgeS005G020082P07AtanP2 q11EdgeS005G020082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_45bf53e1f204e085 : q11EdgeS005G020082P07AtanP3 = N3.frac (141667697825160875453764311206263041920646607362203777800112889) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G020082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P07AtanP3_exact : (q11EdgeS005G020082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G020082P07AtanP3 := by
  have hBridge1 : q11EdgeS005G020082P07AtanP3 = N3.frac (141667697825160875453764311206263041920646607362203777800112889) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_45bf53e1f204e085
  have hBridge2 : q11EdgeS005G020082P07AtanP2 = N3.frac (271756886138899488807172487303620611821841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_23f1d27165ff348c
  have hBridge3 : q11EdgeS005G020082P07AtanDown = N3.frac (22832062227) (1099511627776) := by simp only [q11EdgeS005G020082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22832062227 : Int) * (22832062227 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (521303065537600199529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G020082P07AtanDown * q11EdgeS005G020082P07AtanDown) = N3.frac (521303065537600199529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P07AtanDown ^ 2) = (q11EdgeS005G020082P07AtanDown * q11EdgeS005G020082P07AtanDown) := pow_two q11EdgeS005G020082P07AtanDown
  have hBridge10 : (q11EdgeS005G020082P07AtanDown ^ 2) = N3.frac (521303065537600199529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (271756886138899488807172487303620611821841 : Int) * (521303065537600199529 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (141667697825160875453764311206263041920646607362203777800112889 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G020082P07AtanP2 * (q11EdgeS005G020082P07AtanDown ^ 2)) = N3.frac (141667697825160875453764311206263041920646607362203777800112889) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (141667697825160875453764311206263041920646607362203777800112889 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (141667697825160875453764311206263041920646607362203777800112889 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G020082P07AtanP2 * (q11EdgeS005G020082P07AtanDown ^ 2)) = q11EdgeS005G020082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P07AtanDown ^ 2) 2 q11EdgeS005G020082P07AtanP2 q11EdgeS005G020082P07AtanP3 q11EdgeS005G020082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_37f8f3dbdf87acae : q11EdgeS005G020082P07AtanP4 = N3.frac (73851805163910781109751167219906783068082825210766502024395477700203054805124629281) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G020082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P07AtanP4_exact : (q11EdgeS005G020082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G020082P07AtanP4 := by
  have hBridge1 : q11EdgeS005G020082P07AtanP4 = N3.frac (73851805163910781109751167219906783068082825210766502024395477700203054805124629281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_37f8f3dbdf87acae
  have hBridge2 : q11EdgeS005G020082P07AtanP3 = N3.frac (141667697825160875453764311206263041920646607362203777800112889) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_45bf53e1f204e085
  have hBridge3 : q11EdgeS005G020082P07AtanDown = N3.frac (22832062227) (1099511627776) := by simp only [q11EdgeS005G020082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22832062227 : Int) * (22832062227 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (521303065537600199529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G020082P07AtanDown * q11EdgeS005G020082P07AtanDown) = N3.frac (521303065537600199529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P07AtanDown ^ 2) = (q11EdgeS005G020082P07AtanDown * q11EdgeS005G020082P07AtanDown) := pow_two q11EdgeS005G020082P07AtanDown
  have hBridge10 : (q11EdgeS005G020082P07AtanDown ^ 2) = N3.frac (521303065537600199529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (141667697825160875453764311206263041920646607362203777800112889 : Int) * (521303065537600199529 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (73851805163910781109751167219906783068082825210766502024395477700203054805124629281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G020082P07AtanP3 * (q11EdgeS005G020082P07AtanDown ^ 2)) = N3.frac (73851805163910781109751167219906783068082825210766502024395477700203054805124629281) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (73851805163910781109751167219906783068082825210766502024395477700203054805124629281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (73851805163910781109751167219906783068082825210766502024395477700203054805124629281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G020082P07AtanP3 * (q11EdgeS005G020082P07AtanDown ^ 2)) = q11EdgeS005G020082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P07AtanDown ^ 2) 3 q11EdgeS005G020082P07AtanP3 q11EdgeS005G020082P07AtanP4 q11EdgeS005G020082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6cec2f4a348831e2 : q11EdgeS005G020082P07AtanP5 = N3.frac (38499172427432262770752653333621406572644211254413694129452170264599394829508879258224369178177755808649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G020082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P07AtanP5_exact : (q11EdgeS005G020082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G020082P07AtanP5 := by
  have hBridge1 : q11EdgeS005G020082P07AtanP5 = N3.frac (38499172427432262770752653333621406572644211254413694129452170264599394829508879258224369178177755808649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6cec2f4a348831e2
  have hBridge2 : q11EdgeS005G020082P07AtanP4 = N3.frac (73851805163910781109751167219906783068082825210766502024395477700203054805124629281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_37f8f3dbdf87acae
  have hBridge3 : q11EdgeS005G020082P07AtanDown = N3.frac (22832062227) (1099511627776) := by simp only [q11EdgeS005G020082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22832062227 : Int) * (22832062227 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (521303065537600199529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G020082P07AtanDown * q11EdgeS005G020082P07AtanDown) = N3.frac (521303065537600199529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P07AtanDown ^ 2) = (q11EdgeS005G020082P07AtanDown * q11EdgeS005G020082P07AtanDown) := pow_two q11EdgeS005G020082P07AtanDown
  have hBridge10 : (q11EdgeS005G020082P07AtanDown ^ 2) = N3.frac (521303065537600199529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (73851805163910781109751167219906783068082825210766502024395477700203054805124629281 : Int) * (521303065537600199529 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (38499172427432262770752653333621406572644211254413694129452170264599394829508879258224369178177755808649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G020082P07AtanP4 * (q11EdgeS005G020082P07AtanDown ^ 2)) = N3.frac (38499172427432262770752653333621406572644211254413694129452170264599394829508879258224369178177755808649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (38499172427432262770752653333621406572644211254413694129452170264599394829508879258224369178177755808649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (38499172427432262770752653333621406572644211254413694129452170264599394829508879258224369178177755808649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G020082P07AtanP4 * (q11EdgeS005G020082P07AtanDown ^ 2)) = q11EdgeS005G020082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P07AtanDown ^ 2) 4 q11EdgeS005G020082P07AtanP4 q11EdgeS005G020082P07AtanP5 q11EdgeS005G020082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_65fd7c795de133d1 : q11EdgeS005G020082P07AtanP6 = N3.frac (20069736607081091440967710278387891613591607659032513531155552475740988211478846587623914536574185602308796484544141143926321) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G020082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P07AtanP6_exact : (q11EdgeS005G020082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G020082P07AtanP6 := by
  have hBridge1 : q11EdgeS005G020082P07AtanP6 = N3.frac (20069736607081091440967710278387891613591607659032513531155552475740988211478846587623914536574185602308796484544141143926321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_65fd7c795de133d1
  have hBridge2 : q11EdgeS005G020082P07AtanP5 = N3.frac (38499172427432262770752653333621406572644211254413694129452170264599394829508879258224369178177755808649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6cec2f4a348831e2
  have hBridge3 : q11EdgeS005G020082P07AtanDown = N3.frac (22832062227) (1099511627776) := by simp only [q11EdgeS005G020082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22832062227 : Int) * (22832062227 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (521303065537600199529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G020082P07AtanDown * q11EdgeS005G020082P07AtanDown) = N3.frac (521303065537600199529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P07AtanDown ^ 2) = (q11EdgeS005G020082P07AtanDown * q11EdgeS005G020082P07AtanDown) := pow_two q11EdgeS005G020082P07AtanDown
  have hBridge10 : (q11EdgeS005G020082P07AtanDown ^ 2) = N3.frac (521303065537600199529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (38499172427432262770752653333621406572644211254413694129452170264599394829508879258224369178177755808649 : Int) * (521303065537600199529 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (20069736607081091440967710278387891613591607659032513531155552475740988211478846587623914536574185602308796484544141143926321 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G020082P07AtanP5 * (q11EdgeS005G020082P07AtanDown ^ 2)) = N3.frac (20069736607081091440967710278387891613591607659032513531155552475740988211478846587623914536574185602308796484544141143926321) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20069736607081091440967710278387891613591607659032513531155552475740988211478846587623914536574185602308796484544141143926321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (20069736607081091440967710278387891613591607659032513531155552475740988211478846587623914536574185602308796484544141143926321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G020082P07AtanP5 * (q11EdgeS005G020082P07AtanDown ^ 2)) = q11EdgeS005G020082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P07AtanDown ^ 2) 5 q11EdgeS005G020082P07AtanP5 q11EdgeS005G020082P07AtanP6 q11EdgeS005G020082P07AtanP5_exact hBridge19
def q11EdgeS005G020082P07AtanSeries : QI := ⟨((27437300196731781874934021424260948454240872466608228315959462932761498962232119768822414246075720758571622170829359946888044162573652711568922612565710577169 : Rat) / (385 * 2 ^ 520)), ((27437300197933655066832819954559873311021529488997890298778933623479022092735646624387552106445099994016971824731642668313385456655902860607858254532854309359 : Rat) / (385 * 2 ^ 520))⟩
def q11EdgeS005G020082P07AtanShifted : QI := ⟨((83714198550160709453935482667703899612274902663336245305544296272316977287936161367329794010057162482757152068966080817825346725414462587950783667402685301221430778615789377 : Rat) / (36716461181640625 * 2 ^ 520)), ((83714198550275329013530616647489253008396373393756627822132873255386884421211380433135072303969423303668458677617205078084829188681322616619290444656512318635897684252199103 : Rat) / (36716461181640625 * 2 ^ 520))⟩
def q11EdgeS005G020082P07AtanPositive : QI := ⟨((83714198550160709453935482667703899612274902663336245305544296272316977287936161367329794010057162482757152068966080817825346725414462587950783667402685301221430778615789377 : Rat) / (36716461181640625 * 2 ^ 520)), ((83714198550275329013530616647489253008396373393756627822132873255386884421211380433135072303969423303668458677617205078084829188681322616619290444656512318635897684252199103 : Rat) / (36716461181640625 * 2 ^ 520))⟩
def q11EdgeS005G020082P07AtanValue : QI := ⟨((-356623893 : Rat) / 536870912), ((-365182866431 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_4ef12348c155bb8b : q11EdgeS005G020082P07AtanSeries.lo = N3.frac (27437300196731781874934021424260948454240872466608228315959462932761498962232119768822414246075720758571622170829359946888044162573652711568922612565710577169) (((385 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G020082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_66a1069ce4e3b75e : q11EdgeS005G020082P07AtanSeries.hi = N3.frac (27437300197933655066832819954559873311021529488997890298778933623479022092735646624387552106445099994016971824731642668313385456655902860607858254532854309359) (((385 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G020082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P07AtanSeries_exact : atser q11EdgeS005G020082P07AtanRatio = q11EdgeS005G020082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G020082P07AtanRatio q11EdgeS005G020082P07AtanDown q11EdgeS005G020082P07AtanUp q11EdgeS005G020082P07AtanH0 q11EdgeS005G020082P07AtanP6 q11EdgeS005G020082P07AtanSeries
    q11EdgeS005G020082P07AtanDown_exact q11EdgeS005G020082P07AtanUp_exact q11EdgeS005G020082P07AtanH0_exact q11EdgeS005G020082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G020082P07AtanDown = N3.frac (22832062227) (1099511627776) := by simp only [q11EdgeS005G020082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G020082P07AtanUp = N3.frac (5708015557) (274877906944) := by simp only [q11EdgeS005G020082P07AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G020082P07AtanH0 = N3.frac (994023341294824952288225838407502073638591244152142940255941758547862239971059809583283353395860503197764391835283031426117) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ee9f900e93406963
  have hBridge7 : q11EdgeS005G020082P07AtanP6 = N3.frac (20069736607081091440967710278387891613591607659032513531155552475740988211478846587623914536574185602308796484544141143926321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_65fd7c795de133d1
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (22832062227 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G020082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (22832062227 : Int) * (994023341294824952288225838407502073638591244152142940255941758547862239971059809583283353395860503197764391835283031426117 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (22695602783533902063717078381949333928947851595099077467322405537652599820842844251544296463707518773222889081667992907678299896982559 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G020082P07AtanDown * q11EdgeS005G020082P07AtanH0) = N3.frac (22695602783533902063717078381949333928947851595099077467322405537652599820842844251544296463707518773222889081667992907678299896982559) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (22832062227 : Int) * (20069736607081091440967710278387891613591607659032513531155552475740988211478846587623914536574185602308796484544141143926321 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (458233475092375328615251858173859834564855025036000147559563077342682150778958460982815824772391673073761916204590674326396724175176867 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G020082P07AtanDown * q11EdgeS005G020082P07AtanP6) = N3.frac (458233475092375328615251858173859834564855025036000147559563077342682150778958460982815824772391673073761916204590674326396724175176867) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (458233475092375328615251858173859834564855025036000147559563077342682150778958460982815824772391673073761916204590674326396724175176867 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (35248728853259640662711681397989218043450386541230780581504852103283242367612189306370448059414744082597070477276205717415132628859759 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G020082P07AtanDown * q11EdgeS005G020082P07AtanP6) / (13 : Rat)) = N3.frac (35248728853259640662711681397989218043450386541230780581504852103283242367612189306370448059414744082597070477276205717415132628859759) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : ((22695602783533902063717078381949333928947851595099077467322405537652599820842844251544296463707518773222889081667992907678299896982559 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (35248728853259640662711681397989218043450386541230780581504852103283242367612189306370448059414744082597070477276205717415132628859759 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (27437300196731781874934021424260948454240872466608228315959462932761498962232119768822414246075720758571622170829359946888044162573652711568922612565710577169 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G020082P07AtanDown * q11EdgeS005G020082P07AtanH0) - ((q11EdgeS005G020082P07AtanDown * q11EdgeS005G020082P07AtanP6) / (13 : Rat))) = N3.frac (27437300196731781874934021424260948454240872466608228315959462932761498962232119768822414246075720758571622170829359946888044162573652711568922612565710577169) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt37 : ((22695602783533902063717078381949333928947851595099077467322405537652599820842844251544296463707518773222889081667992907678299896982559 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (35248728853259640662711681397989218043450386541230780581504852103283242367612189306370448059414744082597070477276205717415132628859759 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (27437300196731781874961162945477958377551160461284680013852919730398246663279878504941942342698782144337527415835109299831643906841155389971332264689932591599 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G020082P07AtanDown * q11EdgeS005G020082P07AtanH0) + ((q11EdgeS005G020082P07AtanDown * q11EdgeS005G020082P07AtanP6) / (13 : Rat))) = N3.frac (27437300196731781874961162945477958377551160461284680013852919730398246663279878504941942342698782144337527415835109299831643906841155389971332264689932591599) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((5708015557 : Int) * 1099511627776 - (22832062227 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G020082P07AtanUp - q11EdgeS005G020082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt47 : ((27437300196731781874961162945477958377551160461284680013852919730398246663279878504941942342698782144337527415835109299831643906841155389971332264689932591599 : Int) * 1099511627776 + (1 : Int) * ((385 * 2 ^ 520 : Nat) : Int)) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (27437300197933655066832819954559873311021529488997890298778933623479022092735646624387552106445099994016971824731642668313385456655902860607858254532854309359 : Int) * ((385 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G020082P07AtanDown * q11EdgeS005G020082P07AtanH0) + ((q11EdgeS005G020082P07AtanDown * q11EdgeS005G020082P07AtanP6) / (13 : Rat))) + (q11EdgeS005G020082P07AtanUp - q11EdgeS005G020082P07AtanDown)) = N3.frac (27437300197933655066832819954559873311021529488997890298778933623479022092735646624387552106445099994016971824731642668313385456655902860607858254532854309359) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G020082P07AtanSeries.lo = N3.frac (27437300196731781874934021424260948454240872466608228315959462932761498962232119768822414246075720758571622170829359946888044162573652711568922612565710577169) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4ef12348c155bb8b
  have hBridge52 : q11EdgeS005G020082P07AtanSeries.hi = N3.frac (27437300197933655066832819954559873311021529488997890298778933623479022092735646624387552106445099994016971824731642668313385456655902860607858254532854309359) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_66a1069ce4e3b75e
  have hInt53 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt54 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt55 : (27437300196731781874934021424260948454240872466608228315959462932761498962232119768822414246075720758571622170829359946888044162573652711568922612565710577169 : Int) * ((385 * 2 ^ 520 : Nat) : Int) = (27437300196731781874934021424260948454240872466608228315959462932761498962232119768822414246075720758571622170829359946888044162573652711568922612565710577169 : Int) * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G020082P07AtanDown * q11EdgeS005G020082P07AtanH0) - ((q11EdgeS005G020082P07AtanDown * q11EdgeS005G020082P07AtanP6) / (13 : Rat))) = q11EdgeS005G020082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt58 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt59 : (27437300197933655066832819954559873311021529488997890298778933623479022092735646624387552106445099994016971824731642668313385456655902860607858254532854309359 : Int) * ((385 * 2 ^ 520 : Nat) : Int) = (27437300197933655066832819954559873311021529488997890298778933623479022092735646624387552106445099994016971824731642668313385456655902860607858254532854309359 : Int) * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G020082P07AtanDown * q11EdgeS005G020082P07AtanH0) + ((q11EdgeS005G020082P07AtanDown * q11EdgeS005G020082P07AtanP6) / (13 : Rat))) + (q11EdgeS005G020082P07AtanUp - q11EdgeS005G020082P07AtanDown)) = q11EdgeS005G020082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_44dd56d064f9b87a : q11EdgeS005G020082P07AtanShifted.lo = N3.frac (83714198550160709453935482667703899612274902663336245305544296272316977287936161367329794010057162482757152068966080817825346725414462587950783667402685301221430778615789377) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G020082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_513af24680afee58 : q11EdgeS005G020082P07AtanShifted.hi = N3.frac (83714198550275329013530616647489253008396373393756627822132873255386884421211380433135072303969423303668458677617205078084829188681322616619290444656512318635897684252199103) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G020082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P07AtanShifted_exact : atanS q11EdgeS005G020082P07AtanReduced = q11EdgeS005G020082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G020082P07AtanReduced q11EdgeS005G020082P07AtanRatio q11EdgeS005G020082P07AtanIndex q11EdgeS005G020082P07AtanSeries q11EdgeS005G020082P07AtanShifted
    q11EdgeS005G020082P07AtanIndex_exact q11EdgeS005G020082P07AtanRatio_exact q11EdgeS005G020082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G020082P07AtanSeries.lo = N3.frac (27437300196731781874934021424260948454240872466608228315959462932761498962232119768822414246075720758571622170829359946888044162573652711568922612565710577169) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4ef12348c155bb8b
  have hBridge9 : q11EdgeS005G020082P07AtanSeries.hi = N3.frac (27437300197933655066832819954559873311021529488997890298778933623479022092735646624387552106445099994016971824731642668313385456655902860607858254532854309359) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_66a1069ce4e3b75e
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt12 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt13 : ((643501108793284386802 : Int) * ((385 * 2 ^ 520 : Nat) : Int) + (27437300196731781874934021424260948454240872466608228315959462932761498962232119768822414246075720758571622170829359946888044162573652711568922612565710577169 : Int) * 1000000000000000000000) * (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) = (83714198550160709453935482667703899612274902663336245305544296272316977287936161367329794010057162482757152068966080817825346725414462587950783667402685301221430778615789377 : Int) * 1000000000000000000000 * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G020082P07AtanSeries.lo) = N3.frac (83714198550160709453935482667703899612274902663336245305544296272316977287936161367329794010057162482757152068966080817825346725414462587950783667402685301221430778615789377) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt17 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt18 : ((643501108793284386803 : Int) * ((385 * 2 ^ 520 : Nat) : Int) + (27437300197933655066832819954559873311021529488997890298778933623479022092735646624387552106445099994016971824731642668313385456655902860607858254532854309359 : Int) * 1000000000000000000000) * (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) = (83714198550275329013530616647489253008396373393756627822132873255386884421211380433135072303969423303668458677617205078084829188681322616619290444656512318635897684252199103 : Int) * 1000000000000000000000 * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G020082P07AtanSeries.hi) = N3.frac (83714198550275329013530616647489253008396373393756627822132873255386884421211380433135072303969423303668458677617205078084829188681322616619290444656512318635897684252199103) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G020082P07AtanShifted.lo = N3.frac (83714198550160709453935482667703899612274902663336245305544296272316977287936161367329794010057162482757152068966080817825346725414462587950783667402685301221430778615789377) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_44dd56d064f9b87a
  have hBridge21 : q11EdgeS005G020082P07AtanShifted.hi = N3.frac (83714198550275329013530616647489253008396373393756627822132873255386884421211380433135072303969423303668458677617205078084829188681322616619290444656512318635897684252199103) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_513af24680afee58
  have hInt22 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt23 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt24 : (83714198550160709453935482667703899612274902663336245305544296272316977287936161367329794010057162482757152068966080817825346725414462587950783667402685301221430778615789377 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) = (83714198550160709453935482667703899612274902663336245305544296272316977287936161367329794010057162482757152068966080817825346725414462587950783667402685301221430778615789377 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G020082P07AtanSeries.lo) = q11EdgeS005G020082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt27 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt28 : (83714198550275329013530616647489253008396373393756627822132873255386884421211380433135072303969423303668458677617205078084829188681322616619290444656512318635897684252199103 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) = (83714198550275329013530616647489253008396373393756627822132873255386884421211380433135072303969423303668458677617205078084829188681322616619290444656512318635897684252199103 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G020082P07AtanSeries.hi) = q11EdgeS005G020082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G020082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_bb2e0f77092d50b7 : q11EdgeS005G020082P07AtanPositive.lo = N3.frac (83714198550160709453935482667703899612274902663336245305544296272316977287936161367329794010057162482757152068966080817825346725414462587950783667402685301221430778615789377) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G020082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_963436079cfc53d5 : q11EdgeS005G020082P07AtanPositive.hi = N3.frac (83714198550275329013530616647489253008396373393756627822132873255386884421211380433135072303969423303668458677617205078084829188681322616619290444656512318635897684252199103) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G020082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P07AtanPositive_exact : atanP q11EdgeS005G020082P07AtanMagnitude = q11EdgeS005G020082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G020082P07AtanMagnitude q11EdgeS005G020082P07AtanReduced q11EdgeS005G020082P07AtanShifted q11EdgeS005G020082P07AtanPositive
    q11EdgeS005G020082P07AtanReduced_exact q11EdgeS005G020082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G020082P07AtanMagnitude = N3.frac (2159859044440879297253) (2758582887206250000000) := by simp only [q11EdgeS005G020082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (2758582887206250000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (2159859044440879297253 : Int) * 1 ≤ (1 : Int) * 2758582887206250000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G020082P07AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G020082P07AtanShifted.lo = N3.frac (83714198550160709453935482667703899612274902663336245305544296272316977287936161367329794010057162482757152068966080817825346725414462587950783667402685301221430778615789377) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_44dd56d064f9b87a
  have hBridge10 : q11EdgeS005G020082P07AtanShifted.hi = N3.frac (83714198550275329013530616647489253008396373393756627822132873255386884421211380433135072303969423303668458677617205078084829188681322616619290444656512318635897684252199103) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_513af24680afee58
  have hBridge11 : q11EdgeS005G020082P07AtanPositive.lo = N3.frac (83714198550160709453935482667703899612274902663336245305544296272316977287936161367329794010057162482757152068966080817825346725414462587950783667402685301221430778615789377) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bb2e0f77092d50b7
  have hBridge12 : q11EdgeS005G020082P07AtanPositive.hi = N3.frac (83714198550275329013530616647489253008396373393756627822132873255386884421211380433135072303969423303668458677617205078084829188681322616619290444656512318635897684252199103) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_963436079cfc53d5
  have hInt13 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt14 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt15 : (83714198550160709453935482667703899612274902663336245305544296272316977287936161367329794010057162482757152068966080817825346725414462587950783667402685301221430778615789377 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) = (83714198550160709453935482667703899612274902663336245305544296272316977287936161367329794010057162482757152068966080817825346725414462587950783667402685301221430778615789377 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G020082P07AtanShifted.lo = q11EdgeS005G020082P07AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt18 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt19 : (83714198550275329013530616647489253008396373393756627822132873255386884421211380433135072303969423303668458677617205078084829188681322616619290444656512318635897684252199103 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) = (83714198550275329013530616647489253008396373393756627822132873255386884421211380433135072303969423303668458677617205078084829188681322616619290444656512318635897684252199103 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G020082P07AtanShifted.hi = q11EdgeS005G020082P07AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G020082P07AtanValue_exact : atanI q11EdgeS005G020082P07AtanArgument = q11EdgeS005G020082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G020082P07AtanArgument q11EdgeS005G020082P07AtanMagnitude q11EdgeS005G020082P07AtanPositive q11EdgeS005G020082P07AtanValue
    q11EdgeS005G020082P07AtanMagnitude_exact q11EdgeS005G020082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G020082P07AtanArgument = N3.frac (-2159859044440879297253) (2758582887206250000000) := by simp only [q11EdgeS005G020082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (2758582887206250000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-2159859044440879297253 : Int) * 1 < (0 : Int) * 2758582887206250000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G020082P07AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G020082P07AtanPositive.lo = N3.frac (83714198550160709453935482667703899612274902663336245305544296272316977287936161367329794010057162482757152068966080817825346725414462587950783667402685301221430778615789377) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bb2e0f77092d50b7
  have hBridge10 : q11EdgeS005G020082P07AtanPositive.hi = N3.frac (83714198550275329013530616647489253008396373393756627822132873255386884421211380433135072303969423303668458677617205078084829188681322616619290444656512318635897684252199103) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_963436079cfc53d5
  have hBridge11 : (-q11EdgeS005G020082P07AtanPositive.hi) = N3.frac (-83714198550275329013530616647489253008396373393756627822132873255386884421211380433135072303969423303668458677617205078084829188681322616619290444656512318635897684252199103) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (83714198550275329013530616647489253008396373393756627822132873255386884421211380433135072303969423303668458677617205078084829188681322616619290444656512318635897684252199103) (((36716461181640625 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((36716461181640625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt13 : (-730365732864 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) ≤ (-83714198550275329013530616647489253008396373393756627822132873255386884421211380433135072303969423303668458677617205078084829188681322616619290444656512318635897684252199103 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 42218323835492014491169522079613529548431429308596954591221571112499412507863935933909101905371249433519504900323678673128359006479283577442151105083421320875682952822915072 rfl
  have hInt14 : (-83714198550275329013530616647489253008396373393756627822132873255386884421211380433135072303969423303668458677617205078084829188681322616619290444656512318635897684252199103 : Int) * 1099511627776 < ((-730365732864 : Int)+1) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 83807214568509447504338281248249037811909289464061039803885146559201738653716034429096796649176060616789632438587384060726505370537304055110997207107554679124317047177084927 rfl
  have hBridge15 : (rdn (-q11EdgeS005G020082P07AtanPositive.hi)) = N3.frac (-730365732864) 1099511627776 := root129_rdn_cert (-730365732864 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G020082P07AtanPositive.lo) = N3.frac (-83714198550160709453935482667703899612274902663336245305544296272316977287936161367329794010057162482757152068966080817825346725414462587950783667402685301221430778615789377) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (83714198550160709453935482667703899612274902663336245305544296272316977287936161367329794010057162482757152068966080817825346725414462587950783667402685301221430778615789377) (((36716461181640625 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((36716461181640625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt18 : ((-730365732862 : Int)-1) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) < (-83714198550160709453935482667703899612274902663336245305544296272316977287936161367329794010057162482757152068966080817825346725414462587950783667402685301221430778615789377 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 42218323976904554138264710404678970015745172118816561338795639149388150592835562763053249875284688384234206651760047265144891427122608510532197835800051588446329999561064447 rfl
  have hInt19 : (-83714198550160709453935482667703899612274902663336245305544296272316977287936161367329794010057162482757152068966080817825346725414462587950783667402685301221430778615789377 : Int) * 1099511627776 ≤ (-730365732862 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 83807214427096907857243092923183597344595546653841433056311078522313000568744407599952648679262621666074930687151015468709972949893979122020950476390924411553670000438935552 rfl
  have hBridge20 : (rup (-q11EdgeS005G020082P07AtanPositive.lo)) = N3.frac (-730365732862) 1099511627776 := root129_rup_cert (-730365732862 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G020082P07AtanValue.lo = N3.frac (-356623893) (536870912) := by simp only [q11EdgeS005G020082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G020082P07AtanValue.hi = N3.frac (-365182866431) (549755813888) := by simp only [q11EdgeS005G020082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (536870912 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-730365732864 : Int) * 536870912 = (-356623893 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G020082P07AtanPositive.hi)) = q11EdgeS005G020082P07AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-730365732862 : Int) * 549755813888 = (-365182866431 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G020082P07AtanPositive.lo)) = q11EdgeS005G020082P07AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G020082P07 : EV := ⟨⟨((-17295219753 : Rat) / 1099511627776), ((-2161902445 : Rat) / 137438953472)⟩, ⟨((190281366905 : Rat) / 1099511627776), ((380562734327 : Rat) / 2199023255552)⟩, ⟨((-356623893 : Rat) / 536870912), ((-365182866431 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G020082P07AtU_exact : edge q11EdgeS005G020082P07U q11EdgeS005G020082Y = q11EdgeS005G020082P07 := by
  refine q11Edge082_exact q11EdgeS005G020082P07U q11EdgeS005G020082Y q11EdgeS005G020082P07LogArgument q11EdgeS005G020082P07AtanArgument q11EdgeS005G020082P07LogValue q11EdgeS005G020082P07AtanValue q11EdgeS005G020082P07
    q11EdgeS005G020082P07LogArgument_exact q11EdgeS005G020082P07AtanArgument_exact q11EdgeS005G020082P07LogValue_exact q11EdgeS005G020082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G020082P07U = N3.frac (-2159859044440879297253) (2946780147773587905625) := by simp only [q11EdgeS005G020082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G020082Y = N3.frac (4413732619530000000) (4714848236437740649) := by simp only [q11EdgeS005G020082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (2946780147773587905625 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-2159859044440879297253 : Int) * 1 < (0 : Int) * 2946780147773587905625 := by decide +kernel
  have hBridge19 : q11EdgeS005G020082P07U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (4714848236437740649 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 4714848236437740649 ≤ (4413732619530000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G020082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G020082P07LogValue.lo = N3.frac (190281366905) (549755813888) := by simp only [q11EdgeS005G020082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G020082P07LogValue.hi = N3.frac (380562734327) (1099511627776) := by simp only [q11EdgeS005G020082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (190281366905 : Int) * (1099511627776 : Int) = (190281366905 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P07LogValue.lo) = N3.frac (190281366905) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (380562734327 : Int) * (2199023255552 : Int) = (380562734327 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P07LogValue.hi) = N3.frac (380562734327) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G020082P07AtanValue.lo = N3.frac (-356623893) (536870912) := by simp only [q11EdgeS005G020082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G020082P07AtanValue.hi = N3.frac (-365182866431) (549755813888) := by simp only [q11EdgeS005G020082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((380562734327 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1818460521225 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1818460521225) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2946780147773587905625 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (259201522958123156833085633331200 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-2159859044440879297253 : Int) * (-1818460521225 : Int) * (259201522958123156833085633331200 : Int) = (157104736149059672223200083627797 : Int) * 2946780147773587905625 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G020082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P07LogValue.hi) - (1 : Rat))) = N3.frac (157104736149059672223200083627797) (259201522958123156833085633331200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (536870912 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (19775506817483761355063296 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (4413732619530000000 : Int) * (-356623893 : Int) * (19775506817483761355063296 : Int) = (-12297207104983409611640625 : Int) * 4714848236437740649 * 536870912 := by decide +kernel
  have hBridge52 : (q11EdgeS005G020082Y * q11EdgeS005G020082P07AtanValue.lo) = N3.frac (-12297207104983409611640625) (19775506817483761355063296) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (259201522958123156833085633331200 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (19775506817483761355063296 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (259201522958123156833085633331200 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((157104736149059672223200083627797 : Int) * 19775506817483761355063296 + (-12297207104983409611640625 : Int) * 259201522958123156833085633331200) * (259201522958123156833085633331200 : Int) = (-4077216817378874238495916372203 : Int) * 259201522958123156833085633331200 * 19775506817483761355063296 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G020082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G020082Y * q11EdgeS005G020082P07AtanValue.lo)) = N3.frac (-4077216817378874238495916372203) (259201522958123156833085633331200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((190281366905 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-909230260871 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P07LogValue.lo) - (1 : Rat)) = N3.frac (-909230260871) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2946780147773587905625 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (3240019036976539460413570416640000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-2159859044440879297253 : Int) * (-909230260871 : Int) * (3240019036976539460413570416640000 : Int) = (1963809202421569465777968343687363 : Int) * 2946780147773587905625 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G020082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P07LogValue.lo) - (1 : Rat))) = N3.frac (1963809202421569465777968343687363) (3240019036976539460413570416640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (20250118981103371627584815104 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (4413732619530000000 : Int) * (-365182866431 : Int) * (20250118981103371627584815104 : Int) = (-12592340075468529156229921875 : Int) * 4714848236437740649 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G020082Y * q11EdgeS005G020082P07AtanValue.hi) = N3.frac (-12592340075468529156229921875) (20250118981103371627584815104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (3240019036976539460413570416640000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (20250118981103371627584815104 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (3240019036976539460413570416640000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((1963809202421569465777968343687363 : Int) * 20250118981103371627584815104 + (-12592340075468529156229921875 : Int) * 3240019036976539460413570416640000) * (3240019036976539460413570416640000 : Int) = (-50965209653395199218819156312637 : Int) * 3240019036976539460413570416640000 * 20250118981103371627584815104 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G020082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G020082Y * q11EdgeS005G020082P07AtanValue.hi)) = N3.frac (-50965209653395199218819156312637) (3240019036976539460413570416640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (259201522958123156833085633331200 : Nat) := by decide +kernel
  have hInt79 : (-17295219753 : Int) * 259201522958123156833085633331200 ≤ (-4077216817378874238495916372203 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-4077216817378874238495916372203 : Int) * 1099511627776 < ((-17295219753 : Int)+1) * 259201522958123156833085633331200 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G020082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G020082Y * q11EdgeS005G020082P07AtanValue.lo))) = N3.frac (-17295219753) 1099511627776 := root129_rdn_cert (-17295219753 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (3240019036976539460413570416640000 : Nat) := by decide +kernel
  have hInt83 : ((-17295219560 : Int)-1) * 3240019036976539460413570416640000 < (-50965209653395199218819156312637 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-50965209653395199218819156312637 : Int) * 1099511627776 ≤ (-17295219560 : Int) * 3240019036976539460413570416640000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G020082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G020082Y * q11EdgeS005G020082P07AtanValue.hi))) = N3.frac (-17295219560) 1099511627776 := root129_rup_cert (-17295219560 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G020082P07.g.lo = N3.frac (-17295219753) (1099511627776) := by simp only [q11EdgeS005G020082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-17295219753 : Int) * 1099511627776 = (-17295219753 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G020082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G020082Y * q11EdgeS005G020082P07AtanValue.lo))) = q11EdgeS005G020082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G020082P07.g.hi = N3.frac (-2161902445) (137438953472) := by simp only [q11EdgeS005G020082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-17295219560 : Int) * 137438953472 = (-2161902445 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G020082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G020082Y * q11EdgeS005G020082P07AtanValue.hi))) = q11EdgeS005G020082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G020082P07.l.lo = N3.frac (190281366905) (1099511627776) := by simp only [q11EdgeS005G020082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (190281366905 : Int) * 1099511627776 = (190281366905 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P07LogValue.lo) = q11EdgeS005G020082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G020082P07.l.hi = N3.frac (380562734327) (2199023255552) := by simp only [q11EdgeS005G020082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (380562734327 : Int) * 2199023255552 = (380562734327 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P07LogValue.hi) = q11EdgeS005G020082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G020082P07.a.lo = N3.frac (-356623893) (536870912) := by simp only [q11EdgeS005G020082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (536870912 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (536870912 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-356623893 : Int) * 536870912 = (-356623893 : Int) * 536870912 := by decide +kernel
  have hBridge110 : q11EdgeS005G020082P07AtanValue.lo = q11EdgeS005G020082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G020082P07.a.hi = N3.frac (-365182866431) (549755813888) := by simp only [q11EdgeS005G020082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-365182866431 : Int) * 549755813888 = (-365182866431 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G020082P07AtanValue.hi = q11EdgeS005G020082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G020082P07_exact : edge (q11EdgeS005G020082X - pinnedEdge 7) q11EdgeS005G020082Y = q11EdgeS005G020082P07 := by
  rw [q11EdgeS005G020082P07U_exact]
  exact q11EdgeS005G020082P07AtU_exact

end Li2Lean.P0.Q11Data
end
