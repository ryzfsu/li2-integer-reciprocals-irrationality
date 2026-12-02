/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G012.Coordinates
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

def q11EdgeS005G012082P03U : Rat := ((44624639637447445359 : Rat) / 200089957898029611250)
def q11EdgeS005G012082P03LogArgument : Rat := ((51959830002854630382896712021715290638881 : Rat) / 40035991251635262405935615181826126562500)
def q11EdgeS005G012082P03AtanArgument : Rat := ((44624639637447445359 : Rat) / 223536286853125000000)
theorem q11EdgeS005G012082P03U_exact : q11EdgeS005G012082X - pinnedEdge 3 = q11EdgeS005G012082P03U := by
  have hBridge1 : q11EdgeS005G012082X = N3.frac (678723453294863809561) (800359831592118445000) := by simp only [q11EdgeS005G012082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (200089957898029611250 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((678723453294863809561 : Int) * 32 - (20 : Int) * 800359831592118445000) * (200089957898029611250 : Int) = (44624639637447445359 : Int) * 800359831592118445000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G012082X - pinnedEdge 3) = N3.frac (44624639637447445359) (200089957898029611250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G012082P03U = N3.frac (44624639637447445359) (200089957898029611250) := by simp only [q11EdgeS005G012082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (200089957898029611250 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (200089957898029611250 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (44624639637447445359 : Int) * 200089957898029611250 = (44624639637447445359 : Int) * 200089957898029611250 := by decide +kernel
  have hBridge12 : (q11EdgeS005G012082X - pinnedEdge 3) = q11EdgeS005G012082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G012082P03LogArgument_exact : q11EdgeS005G012082P03U ^ 2 + q11EdgeS005G012082Y ^ 2 = q11EdgeS005G012082P03LogArgument := by
  have hBridge1 : q11EdgeS005G012082P03U = N3.frac (44624639637447445359) (200089957898029611250) := by simp only [q11EdgeS005G012082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (200089957898029611250 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (200089957898029611250 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (40035991251635262405935615181826126562500 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (44624639637447445359 : Int) * (44624639637447445359 : Int) * (40035991251635262405935615181826126562500 : Int) = (1991358462772045667574446396715290638881 : Int) * 200089957898029611250 * 200089957898029611250 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082P03U * q11EdgeS005G012082P03U) = N3.frac (1991358462772045667574446396715290638881) (40035991251635262405935615181826126562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P03U ^ 2) = (q11EdgeS005G012082P03U * q11EdgeS005G012082P03U) := pow_two q11EdgeS005G012082P03U
  have hBridge8 : (q11EdgeS005G012082P03U ^ 2) = N3.frac (1991358462772045667574446396715290638881) (40035991251635262405935615181826126562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082Y = N3.frac (178829029482500000) (160071966318423689) := by simp only [q11EdgeS005G012082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (160071966318423689 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (160071966318423689 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (25623034401046567939798793716368721 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (178829029482500000 : Int) * (178829029482500000 : Int) * (25623034401046567939798793716368721 : Int) = (31979821785652854217806250000000000 : Int) * 160071966318423689 * 160071966318423689 := by decide +kernel
  have hBridge14 : (q11EdgeS005G012082Y * q11EdgeS005G012082Y) = N3.frac (31979821785652854217806250000000000) (25623034401046567939798793716368721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G012082Y ^ 2) = (q11EdgeS005G012082Y * q11EdgeS005G012082Y) := pow_two q11EdgeS005G012082Y
  have hBridge16 : (q11EdgeS005G012082Y ^ 2) = N3.frac (31979821785652854217806250000000000) (25623034401046567939798793716368721) := hBridge15.trans hBridge14
  have hInt17 : (40035991251635262405935615181826126562500 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (25623034401046567939798793716368721 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (40035991251635262405935615181826126562500 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((1991358462772045667574446396715290638881 : Int) * 25623034401046567939798793716368721 + (31979821785652854217806250000000000 : Int) * 40035991251635262405935615181826126562500) * (40035991251635262405935615181826126562500 : Int) = (51959830002854630382896712021715290638881 : Int) * 40035991251635262405935615181826126562500 * 25623034401046567939798793716368721 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G012082P03U ^ 2) + (q11EdgeS005G012082Y ^ 2)) = N3.frac (51959830002854630382896712021715290638881) (40035991251635262405935615181826126562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G012082P03LogArgument = N3.frac (51959830002854630382896712021715290638881) (40035991251635262405935615181826126562500) := by simp only [q11EdgeS005G012082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (40035991251635262405935615181826126562500 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (40035991251635262405935615181826126562500 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (51959830002854630382896712021715290638881 : Int) * 40035991251635262405935615181826126562500 = (51959830002854630382896712021715290638881 : Int) * 40035991251635262405935615181826126562500 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G012082P03U ^ 2) + (q11EdgeS005G012082Y ^ 2)) = q11EdgeS005G012082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G012082P03AtanArgument_exact : q11EdgeS005G012082P03U / q11EdgeS005G012082Y = q11EdgeS005G012082P03AtanArgument := by
  have hBridge1 : q11EdgeS005G012082P03U = N3.frac (44624639637447445359) (200089957898029611250) := by simp only [q11EdgeS005G012082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082Y = N3.frac (178829029482500000) (160071966318423689) := by simp only [q11EdgeS005G012082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200089957898029611250 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (160071966318423689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (223536286853125000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (178829029482500000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (44624639637447445359 : Int) * 160071966318423689 * (223536286853125000000 : Int) = (44624639637447445359 : Int) * 200089957898029611250 * (178829029482500000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082P03U / q11EdgeS005G012082Y) = N3.frac (44624639637447445359) (223536286853125000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G012082P03AtanArgument = N3.frac (44624639637447445359) (223536286853125000000) := by simp only [q11EdgeS005G012082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (223536286853125000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (223536286853125000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (44624639637447445359 : Int) * 223536286853125000000 = (44624639637447445359 : Int) * 223536286853125000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G012082P03U / q11EdgeS005G012082Y) = q11EdgeS005G012082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G012082P03LogK : Int := 0
def q11EdgeS005G012082P03LogDown : Rat := ((1426976964459 : Rat) / 1099511627776)
def q11EdgeS005G012082P03LogUp : Rat := ((356744241115 : Rat) / 274877906944)
def q11EdgeS005G012082P03LogY : Rat := ((327465336683 : Rat) / 2526488592235)
theorem q11EdgeS005G012082P03LogK_exact : logRed q11EdgeS005G012082P03LogArgument = q11EdgeS005G012082P03LogK := by
  have hBridge1 : q11EdgeS005G012082P03LogArgument = N3.frac (51959830002854630382896712021715290638881) (40035991251635262405935615181826126562500) := by simp only [q11EdgeS005G012082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (40035991251635262405935615181826126562500 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-6224366381325355717231472117846220121479 : Int) * 51959830002854630382896712021715290638881 + (8078156901783692363369456678800349975098 : Int) * 40035991251635262405935615181826126562500 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G012082P03LogArgument.num = (51959830002854630382896712021715290638881 : Int) ∧ q11EdgeS005G012082P03LogArgument.den = (40035991251635262405935615181826126562500 : Nat) := N3.canonical hInt2 (-6224366381325355717231472117846220121479) (8078156901783692363369456678800349975098) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 51959830002854630382896712021715290638881 := by decide +kernel
  have hInt6 : (51959830002854630382896712021715290638881 : Nat) < 2 ^ (135 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 51959830002854630382896712021715290638881 = 135 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 40035991251635262405935615181826126562500 := by decide +kernel
  have hInt9 : (40035991251635262405935615181826126562500 : Nat) < 2 ^ (134 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 40035991251635262405935615181826126562500 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (40035991251635262405935615181826126562500 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (80071982503270524811871230363652253125000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (51959830002854630382896712021715290638881 : Int) * 1 * (80071982503270524811871230363652253125000 : Int) = (51959830002854630382896712021715290638881 : Int) * 40035991251635262405935615181826126562500 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G012082P03LogArgument / pow2z (1 : Int)) = N3.frac (51959830002854630382896712021715290638881) (80071982503270524811871230363652253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (80071982503270524811871230363652253125000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (51959830002854630382896712021715290638881 : Int) * 3 ≤ (4 : Int) * 80071982503270524811871230363652253125000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G012082P03LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (80071982503270524811871230363652253125000 : Int) := by decide +kernel
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : (51959830002854630382896712021715290638881 : Int) * 3 < (2 : Int) * 80071982503270524811871230363652253125000 := by decide +kernel
  have hBridge46 : (q11EdgeS005G012082P03LogArgument / pow2z (1 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (135 : Int) - 134 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G012082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G012082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 51959830002854630382896712021715290638881 : Int) - (Nat.log2 40035991251635262405935615181826126562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS005G012082P03LogArgument 1 he hBridge42 hBridge46
theorem q11EdgeS005G012082P03LogDown_exact : rdn (q11EdgeS005G012082P03LogArgument / pow2z q11EdgeS005G012082P03LogK) = q11EdgeS005G012082P03LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G012082P03LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G012082P03LogK]
  have hBridge8 : pow2z q11EdgeS005G012082P03LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082P03LogArgument = N3.frac (51959830002854630382896712021715290638881) (40035991251635262405935615181826126562500) := by simp only [q11EdgeS005G012082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (40035991251635262405935615181826126562500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (40035991251635262405935615181826126562500 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (51959830002854630382896712021715290638881 : Int) * 1 * (40035991251635262405935615181826126562500 : Int) = (51959830002854630382896712021715290638881 : Int) * 40035991251635262405935615181826126562500 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082P03LogArgument / pow2z q11EdgeS005G012082P03LogK) = N3.frac (51959830002854630382896712021715290638881) (40035991251635262405935615181826126562500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (40035991251635262405935615181826126562500 : Nat) := by decide +kernel
  have hInt17 : (1426976964459 : Int) * 40035991251635262405935615181826126562500 ≤ (51959830002854630382896712021715290638881 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (51959830002854630382896712021715290638881 : Int) * 1099511627776 < ((1426976964459 : Int)+1) * 40035991251635262405935615181826126562500 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G012082P03LogArgument / pow2z q11EdgeS005G012082P03LogK)) = N3.frac (1426976964459) 1099511627776 := root129_rdn_cert (1426976964459 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G012082P03LogDown = N3.frac (1426976964459) (1099511627776) := by simp only [q11EdgeS005G012082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1426976964459 : Int) * 1099511627776 = (1426976964459 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G012082P03LogArgument / pow2z q11EdgeS005G012082P03LogK)) = q11EdgeS005G012082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G012082P03LogUp_exact : rup (q11EdgeS005G012082P03LogArgument / pow2z q11EdgeS005G012082P03LogK) = q11EdgeS005G012082P03LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G012082P03LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G012082P03LogK]
  have hBridge8 : pow2z q11EdgeS005G012082P03LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082P03LogArgument = N3.frac (51959830002854630382896712021715290638881) (40035991251635262405935615181826126562500) := by simp only [q11EdgeS005G012082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (40035991251635262405935615181826126562500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (40035991251635262405935615181826126562500 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (51959830002854630382896712021715290638881 : Int) * 1 * (40035991251635262405935615181826126562500 : Int) = (51959830002854630382896712021715290638881 : Int) * 40035991251635262405935615181826126562500 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082P03LogArgument / pow2z q11EdgeS005G012082P03LogK) = N3.frac (51959830002854630382896712021715290638881) (40035991251635262405935615181826126562500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (40035991251635262405935615181826126562500 : Nat) := by decide +kernel
  have hInt17 : ((1426976964460 : Int)-1) * 40035991251635262405935615181826126562500 < (51959830002854630382896712021715290638881 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (51959830002854630382896712021715290638881 : Int) * 1099511627776 ≤ (1426976964460 : Int) * 40035991251635262405935615181826126562500 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G012082P03LogArgument / pow2z q11EdgeS005G012082P03LogK)) = N3.frac (1426976964460) 1099511627776 := root129_rup_cert (1426976964460 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G012082P03LogUp = N3.frac (356744241115) (274877906944) := by simp only [q11EdgeS005G012082P03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1426976964460 : Int) * 274877906944 = (356744241115 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G012082P03LogArgument / pow2z q11EdgeS005G012082P03LogK)) = q11EdgeS005G012082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G012082P03LogY_exact : logCoordinate q11EdgeS005G012082P03LogDown = q11EdgeS005G012082P03LogY := by
  have hBridge1 : q11EdgeS005G012082P03LogDown = N3.frac (1426976964459) (1099511627776) := by simp only [q11EdgeS005G012082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1426976964459 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (327465336683 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G012082P03LogDown - (1 : Rat)) = N3.frac (327465336683) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1426976964459 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2526488592235 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G012082P03LogDown + (1 : Rat)) = N3.frac (2526488592235) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2526488592235 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2526488592235 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (327465336683 : Int) * 1099511627776 * (2526488592235 : Int) = (327465336683 : Int) * 1099511627776 * (2526488592235 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G012082P03LogDown - (1 : Rat)) / (q11EdgeS005G012082P03LogDown + (1 : Rat))) = N3.frac (327465336683) (2526488592235) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G012082P03LogDown = ((q11EdgeS005G012082P03LogDown - (1 : Rat)) / (q11EdgeS005G012082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G012082P03LogDown = N3.frac (327465336683) (2526488592235) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G012082P03LogY = N3.frac (327465336683) (2526488592235) := by simp only [q11EdgeS005G012082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2526488592235 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2526488592235 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (327465336683 : Int) * 2526488592235 = (327465336683 : Int) * 2526488592235 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G012082P03LogDown = q11EdgeS005G012082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G012082P03LogH0 : Rat := ((7385102276267119560618907978529902616110947453069863256421134525216142776782907217385452301281186604263253227077362748740771612 : Rat) / 7343560055139481165325273270634606540916552309325176845480923683696038177248042347663714835146294384451756338807544218330078125)
def q11EdgeS005G012082P03LogH1 : Rat := ((387399488265163058192010049464629090390530034954888452020031165497629776498398950046663510091803662183 : Rat) / 1150461176680654127606379984719333351083061532527656954034894675370852889895192996618158288439520703125)
def q11EdgeS005G012082P03LogH2 : Rat := ((36485125140012527953451447268136354973520895137701003149504149438530314357472 : Rat) / 180234233683855396986760018392715979491485574593479452219157768184987084328125)
def q11EdgeS005G012082P03LogH3 : Rat := ((4087138928169827477941881852005786559232198067471423 : Rat) / 28235962803483314378411913943158453833474149055833125)
def q11EdgeS005G012082P03LogH4 : Rat := ((71179692594189708034229876 : Rat) / 631931316062665618127227275)
def q11EdgeS005G012082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G012082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G012082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G012082P03LogP1 : Rat := ((107233546728910545442489 : Rat) / 6383144606693592102295225)
def q11EdgeS005G012082P03LogP2 : Rat := ((11499033544061441540495052329254821488806515121 : Rat) / 40744535069961492609541001360979009860713057800625)
def q11EdgeS005G012082P03LogP3 : Rat := ((1233082150884422430922289777367645414774488509730754108159357014376169 : Rat) / 260078259284062621914516621057310215716429400567791417343662003152939515625)
def q11EdgeS005G012082P03LogP4 : Rat := ((132227772447450236606299057263171454802261359182339791934225812153207102529105906736401644641 : Rat) / 1660117138067321973457979775929773955386813178250587235259588276148416868535632029752032162250390625)
def q11EdgeS005G012082P03LogP5 : Rat := ((14179253015603405267148724474363134312794391461584624884047111279115785959427052585111558068037564686051266680551449 : Rat) / 10596767756334027655592024921550658789201374183730413918442891318464701554470479578158318665434768231532115929015215322265625)
def q11EdgeS005G012082P03LogP6 : Rat := ((1520491590829753526041970159517527529953458469121471397537283544812642241459431861603964978178819070995490637697437766135390533340235116561 : Rat) / 67640700952228105389697032431245578740434104755218193824080153322916860934421843259016016147280508347370910177654312995115790828465089189609619140625)
theorem q11EdgeS005G012082P03LogH6_exact : hsum (q11EdgeS005G012082P03LogY ^ 2) 6 0 = q11EdgeS005G012082P03LogH6 := by
  have hBridge1 : q11EdgeS005G012082P03LogY = N3.frac (327465336683) (2526488592235) := by simp only [q11EdgeS005G012082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2526488592235 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2526488592235 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6383144606693592102295225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (327465336683 : Int) * (327465336683 : Int) * (6383144606693592102295225 : Int) = (107233546728910545442489 : Int) * 2526488592235 * 2526488592235 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082P03LogY * q11EdgeS005G012082P03LogY) = N3.frac (107233546728910545442489) (6383144606693592102295225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P03LogY ^ 2) = (q11EdgeS005G012082P03LogY * q11EdgeS005G012082P03LogY) := pow_two q11EdgeS005G012082P03LogY
  have hBridge8 : (q11EdgeS005G012082P03LogY ^ 2) = N3.frac (107233546728910545442489) (6383144606693592102295225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082P03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G012082P03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G012082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G012082P03LogH5_exact : hsum (q11EdgeS005G012082P03LogY ^ 2) 5 1 = q11EdgeS005G012082P03LogH5 := by
  have hBridge1 : q11EdgeS005G012082P03LogY = N3.frac (327465336683) (2526488592235) := by simp only [q11EdgeS005G012082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2526488592235 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2526488592235 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6383144606693592102295225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (327465336683 : Int) * (327465336683 : Int) * (6383144606693592102295225 : Int) = (107233546728910545442489 : Int) * 2526488592235 * 2526488592235 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082P03LogY * q11EdgeS005G012082P03LogY) = N3.frac (107233546728910545442489) (6383144606693592102295225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P03LogY ^ 2) = (q11EdgeS005G012082P03LogY * q11EdgeS005G012082P03LogY) := pow_two q11EdgeS005G012082P03LogY
  have hBridge8 : (q11EdgeS005G012082P03LogY ^ 2) = N3.frac (107233546728910545442489) (6383144606693592102295225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082P03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G012082P03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G012082P03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G012082P03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6383144606693592102295225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (107233546728910545442489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6383144606693592102295225 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G012082P03LogY ^ 2) * q11EdgeS005G012082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G012082P03LogY ^ 2) * q11EdgeS005G012082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G012082P03LogY ^ 2) * q11EdgeS005G012082P03LogH6)) = q11EdgeS005G012082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G012082P03LogY ^ 2) 5 0 q11EdgeS005G012082P03LogH6 q11EdgeS005G012082P03LogH5 q11EdgeS005G012082P03LogH6_exact hBridge32
theorem q11EdgeS005G012082P03LogH4_exact : hsum (q11EdgeS005G012082P03LogY ^ 2) 4 2 = q11EdgeS005G012082P03LogH4 := by
  have hBridge1 : q11EdgeS005G012082P03LogY = N3.frac (327465336683) (2526488592235) := by simp only [q11EdgeS005G012082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2526488592235 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2526488592235 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6383144606693592102295225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (327465336683 : Int) * (327465336683 : Int) * (6383144606693592102295225 : Int) = (107233546728910545442489 : Int) * 2526488592235 * 2526488592235 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082P03LogY * q11EdgeS005G012082P03LogY) = N3.frac (107233546728910545442489) (6383144606693592102295225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P03LogY ^ 2) = (q11EdgeS005G012082P03LogY * q11EdgeS005G012082P03LogY) := pow_two q11EdgeS005G012082P03LogY
  have hBridge8 : (q11EdgeS005G012082P03LogY ^ 2) = N3.frac (107233546728910545442489) (6383144606693592102295225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082P03LogH4 = N3.frac (71179692594189708034229876) (631931316062665618127227275) := by simp only [q11EdgeS005G012082P03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G012082P03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G012082P03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6383144606693592102295225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (70214590673629513125247475 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (107233546728910545442489 : Int) * (1 : Int) * (70214590673629513125247475 : Int) = (107233546728910545442489 : Int) * 6383144606693592102295225 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G012082P03LogY ^ 2) * q11EdgeS005G012082P03LogH5) = N3.frac (107233546728910545442489) (70214590673629513125247475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (70214590673629513125247475 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (631931316062665618127227275 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 70214590673629513125247475 + (107233546728910545442489 : Int) * 9) * (631931316062665618127227275 : Int) = (71179692594189708034229876 : Int) * 9 * 70214590673629513125247475 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G012082P03LogY ^ 2) * q11EdgeS005G012082P03LogH5)) = N3.frac (71179692594189708034229876) (631931316062665618127227275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (631931316062665618127227275 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (631931316062665618127227275 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (71179692594189708034229876 : Int) * 631931316062665618127227275 = (71179692594189708034229876 : Int) * 631931316062665618127227275 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G012082P03LogY ^ 2) * q11EdgeS005G012082P03LogH5)) = q11EdgeS005G012082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G012082P03LogY ^ 2) 4 1 q11EdgeS005G012082P03LogH5 q11EdgeS005G012082P03LogH4 q11EdgeS005G012082P03LogH5_exact hBridge32
theorem q11EdgeS005G012082P03LogH3_exact : hsum (q11EdgeS005G012082P03LogY ^ 2) 3 3 = q11EdgeS005G012082P03LogH3 := by
  have hBridge1 : q11EdgeS005G012082P03LogY = N3.frac (327465336683) (2526488592235) := by simp only [q11EdgeS005G012082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2526488592235 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2526488592235 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6383144606693592102295225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (327465336683 : Int) * (327465336683 : Int) * (6383144606693592102295225 : Int) = (107233546728910545442489 : Int) * 2526488592235 * 2526488592235 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082P03LogY * q11EdgeS005G012082P03LogY) = N3.frac (107233546728910545442489) (6383144606693592102295225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P03LogY ^ 2) = (q11EdgeS005G012082P03LogY * q11EdgeS005G012082P03LogY) := pow_two q11EdgeS005G012082P03LogY
  have hBridge8 : (q11EdgeS005G012082P03LogY ^ 2) = N3.frac (107233546728910545442489) (6383144606693592102295225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082P03LogH3 = N3.frac (4087138928169827477941881852005786559232198067471423) (28235962803483314378411913943158453833474149055833125) := by simp only [q11EdgeS005G012082P03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G012082P03LogH4 = N3.frac (71179692594189708034229876) (631931316062665618127227275) := by simp only [q11EdgeS005G012082P03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6383144606693592102295225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (631931316062665618127227275 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4033708971926187768344559134736921976210592722261875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (107233546728910545442489 : Int) * (71179692594189708034229876 : Int) * (4033708971926187768344559134736921976210592722261875 : Int) = (7632850891948529942474673895552083288800763601364 : Int) * 6383144606693592102295225 * 631931316062665618127227275 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G012082P03LogY ^ 2) * q11EdgeS005G012082P03LogH4) = N3.frac (7632850891948529942474673895552083288800763601364) (4033708971926187768344559134736921976210592722261875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4033708971926187768344559134736921976210592722261875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (28235962803483314378411913943158453833474149055833125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4033708971926187768344559134736921976210592722261875 + (7632850891948529942474673895552083288800763601364 : Int) * 7) * (28235962803483314378411913943158453833474149055833125 : Int) = (4087138928169827477941881852005786559232198067471423 : Int) * 7 * 4033708971926187768344559134736921976210592722261875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G012082P03LogY ^ 2) * q11EdgeS005G012082P03LogH4)) = N3.frac (4087138928169827477941881852005786559232198067471423) (28235962803483314378411913943158453833474149055833125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (28235962803483314378411913943158453833474149055833125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (28235962803483314378411913943158453833474149055833125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4087138928169827477941881852005786559232198067471423 : Int) * 28235962803483314378411913943158453833474149055833125 = (4087138928169827477941881852005786559232198067471423 : Int) * 28235962803483314378411913943158453833474149055833125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G012082P03LogY ^ 2) * q11EdgeS005G012082P03LogH4)) = q11EdgeS005G012082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G012082P03LogY ^ 2) 3 2 q11EdgeS005G012082P03LogH4 q11EdgeS005G012082P03LogH3 q11EdgeS005G012082P03LogH4_exact hBridge32
theorem q11EdgeS005G012082P03LogH2_exact : hsum (q11EdgeS005G012082P03LogY ^ 2) 2 4 = q11EdgeS005G012082P03LogH2 := by
  have hBridge1 : q11EdgeS005G012082P03LogY = N3.frac (327465336683) (2526488592235) := by simp only [q11EdgeS005G012082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2526488592235 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2526488592235 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6383144606693592102295225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (327465336683 : Int) * (327465336683 : Int) * (6383144606693592102295225 : Int) = (107233546728910545442489 : Int) * 2526488592235 * 2526488592235 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082P03LogY * q11EdgeS005G012082P03LogY) = N3.frac (107233546728910545442489) (6383144606693592102295225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P03LogY ^ 2) = (q11EdgeS005G012082P03LogY * q11EdgeS005G012082P03LogY) := pow_two q11EdgeS005G012082P03LogY
  have hBridge8 : (q11EdgeS005G012082P03LogY ^ 2) = N3.frac (107233546728910545442489) (6383144606693592102295225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082P03LogH2 = N3.frac (36485125140012527953451447268136354973520895137701003149504149438530314357472) (180234233683855396986760018392715979491485574593479452219157768184987084328125) := by simp only [q11EdgeS005G012082P03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G012082P03LogH3 = N3.frac (4087138928169827477941881852005786559232198067471423) (28235962803483314378411913943158453833474149055833125) := by simp only [q11EdgeS005G012082P03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6383144606693592102295225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (28235962803483314378411913943158453833474149055833125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (180234233683855396986760018392715979491485574593479452219157768184987084328125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (107233546728910545442489 : Int) * (4087138928169827477941881852005786559232198067471423 : Int) * (180234233683855396986760018392715979491485574593479452219157768184987084328125 : Int) = (438278403241448556099443589593159075223780219005112705672595801532897491847 : Int) * 6383144606693592102295225 * 28235962803483314378411913943158453833474149055833125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G012082P03LogY ^ 2) * q11EdgeS005G012082P03LogH3) = N3.frac (438278403241448556099443589593159075223780219005112705672595801532897491847) (180234233683855396986760018392715979491485574593479452219157768184987084328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (180234233683855396986760018392715979491485574593479452219157768184987084328125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (180234233683855396986760018392715979491485574593479452219157768184987084328125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 180234233683855396986760018392715979491485574593479452219157768184987084328125 + (438278403241448556099443589593159075223780219005112705672595801532897491847 : Int) * 5) * (180234233683855396986760018392715979491485574593479452219157768184987084328125 : Int) = (36485125140012527953451447268136354973520895137701003149504149438530314357472 : Int) * 5 * 180234233683855396986760018392715979491485574593479452219157768184987084328125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G012082P03LogY ^ 2) * q11EdgeS005G012082P03LogH3)) = N3.frac (36485125140012527953451447268136354973520895137701003149504149438530314357472) (180234233683855396986760018392715979491485574593479452219157768184987084328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (180234233683855396986760018392715979491485574593479452219157768184987084328125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (180234233683855396986760018392715979491485574593479452219157768184987084328125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (36485125140012527953451447268136354973520895137701003149504149438530314357472 : Int) * 180234233683855396986760018392715979491485574593479452219157768184987084328125 = (36485125140012527953451447268136354973520895137701003149504149438530314357472 : Int) * 180234233683855396986760018392715979491485574593479452219157768184987084328125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G012082P03LogY ^ 2) * q11EdgeS005G012082P03LogH3)) = q11EdgeS005G012082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G012082P03LogY ^ 2) 2 3 q11EdgeS005G012082P03LogH3 q11EdgeS005G012082P03LogH2 q11EdgeS005G012082P03LogH3_exact hBridge32
theorem q11EdgeS005G012082P03LogH1_exact : hsum (q11EdgeS005G012082P03LogY ^ 2) 1 5 = q11EdgeS005G012082P03LogH1 := by
  have hBridge1 : q11EdgeS005G012082P03LogY = N3.frac (327465336683) (2526488592235) := by simp only [q11EdgeS005G012082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2526488592235 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2526488592235 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6383144606693592102295225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (327465336683 : Int) * (327465336683 : Int) * (6383144606693592102295225 : Int) = (107233546728910545442489 : Int) * 2526488592235 * 2526488592235 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082P03LogY * q11EdgeS005G012082P03LogY) = N3.frac (107233546728910545442489) (6383144606693592102295225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P03LogY ^ 2) = (q11EdgeS005G012082P03LogY * q11EdgeS005G012082P03LogY) := pow_two q11EdgeS005G012082P03LogY
  have hBridge8 : (q11EdgeS005G012082P03LogY ^ 2) = N3.frac (107233546728910545442489) (6383144606693592102295225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082P03LogH1 = N3.frac (387399488265163058192010049464629090390530034954888452020031165497629776498398950046663510091803662183) (1150461176680654127606379984719333351083061532527656954034894675370852889895192996618158288439520703125) := by simp only [q11EdgeS005G012082P03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G012082P03LogH2 = N3.frac (36485125140012527953451447268136354973520895137701003149504149438530314357472) (180234233683855396986760018392715979491485574593479452219157768184987084328125) := by simp only [q11EdgeS005G012082P03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6383144606693592102295225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (180234233683855396986760018392715979491485574593479452219157768184987084328125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1150461176680654127606379984719333351083061532527656954034894675370852889895192996618158288439520703125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (107233546728910545442489 : Int) * (36485125140012527953451447268136354973520895137701003149504149438530314357472 : Int) * (1150461176680654127606379984719333351083061532527656954034894675370852889895192996618158288439520703125 : Int) = (3912429371611682323216721224851306696176190779002800675066273707345479866667951173944080611963427808 : Int) * 6383144606693592102295225 * 180234233683855396986760018392715979491485574593479452219157768184987084328125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G012082P03LogY ^ 2) * q11EdgeS005G012082P03LogH2) = N3.frac (3912429371611682323216721224851306696176190779002800675066273707345479866667951173944080611963427808) (1150461176680654127606379984719333351083061532527656954034894675370852889895192996618158288439520703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1150461176680654127606379984719333351083061532527656954034894675370852889895192996618158288439520703125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1150461176680654127606379984719333351083061532527656954034894675370852889895192996618158288439520703125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1150461176680654127606379984719333351083061532527656954034894675370852889895192996618158288439520703125 + (3912429371611682323216721224851306696176190779002800675066273707345479866667951173944080611963427808 : Int) * 3) * (1150461176680654127606379984719333351083061532527656954034894675370852889895192996618158288439520703125 : Int) = (387399488265163058192010049464629090390530034954888452020031165497629776498398950046663510091803662183 : Int) * 3 * 1150461176680654127606379984719333351083061532527656954034894675370852889895192996618158288439520703125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G012082P03LogY ^ 2) * q11EdgeS005G012082P03LogH2)) = N3.frac (387399488265163058192010049464629090390530034954888452020031165497629776498398950046663510091803662183) (1150461176680654127606379984719333351083061532527656954034894675370852889895192996618158288439520703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1150461176680654127606379984719333351083061532527656954034894675370852889895192996618158288439520703125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1150461176680654127606379984719333351083061532527656954034894675370852889895192996618158288439520703125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (387399488265163058192010049464629090390530034954888452020031165497629776498398950046663510091803662183 : Int) * 1150461176680654127606379984719333351083061532527656954034894675370852889895192996618158288439520703125 = (387399488265163058192010049464629090390530034954888452020031165497629776498398950046663510091803662183 : Int) * 1150461176680654127606379984719333351083061532527656954034894675370852889895192996618158288439520703125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G012082P03LogY ^ 2) * q11EdgeS005G012082P03LogH2)) = q11EdgeS005G012082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G012082P03LogY ^ 2) 1 4 q11EdgeS005G012082P03LogH2 q11EdgeS005G012082P03LogH1 q11EdgeS005G012082P03LogH2_exact hBridge32
theorem q11EdgeS005G012082P03LogH0_exact : hsum (q11EdgeS005G012082P03LogY ^ 2) 0 6 = q11EdgeS005G012082P03LogH0 := by
  have hBridge1 : q11EdgeS005G012082P03LogY = N3.frac (327465336683) (2526488592235) := by simp only [q11EdgeS005G012082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2526488592235 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2526488592235 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6383144606693592102295225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (327465336683 : Int) * (327465336683 : Int) * (6383144606693592102295225 : Int) = (107233546728910545442489 : Int) * 2526488592235 * 2526488592235 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082P03LogY * q11EdgeS005G012082P03LogY) = N3.frac (107233546728910545442489) (6383144606693592102295225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P03LogY ^ 2) = (q11EdgeS005G012082P03LogY * q11EdgeS005G012082P03LogY) := pow_two q11EdgeS005G012082P03LogY
  have hBridge8 : (q11EdgeS005G012082P03LogY ^ 2) = N3.frac (107233546728910545442489) (6383144606693592102295225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082P03LogH0 = N3.frac (7385102276267119560618907978529902616110947453069863256421134525216142776782907217385452301281186604263253227077362748740771612) (7343560055139481165325273270634606540916552309325176845480923683696038177248042347663714835146294384451756338807544218330078125) := by simp only [q11EdgeS005G012082P03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G012082P03LogH1 = N3.frac (387399488265163058192010049464629090390530034954888452020031165497629776498398950046663510091803662183) (1150461176680654127606379984719333351083061532527656954034894675370852889895192996618158288439520703125) := by simp only [q11EdgeS005G012082P03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6383144606693592102295225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1150461176680654127606379984719333351083061532527656954034894675370852889895192996618158288439520703125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7343560055139481165325273270634606540916552309325176845480923683696038177248042347663714835146294384451756338807544218330078125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (107233546728910545442489 : Int) * (387399488265163058192010049464629090390530034954888452020031165497629776498398950046663510091803662183 : Int) * (7343560055139481165325273270634606540916552309325176845480923683696038177248042347663714835146294384451756338807544218330078125 : Int) = (41542221127638395293634707895296075194395143744686410940210841520104599534864869721737466134892219811496888269818530410693487 : Int) * 6383144606693592102295225 * 1150461176680654127606379984719333351083061532527656954034894675370852889895192996618158288439520703125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G012082P03LogY ^ 2) * q11EdgeS005G012082P03LogH1) = N3.frac (41542221127638395293634707895296075194395143744686410940210841520104599534864869721737466134892219811496888269818530410693487) (7343560055139481165325273270634606540916552309325176845480923683696038177248042347663714835146294384451756338807544218330078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (7343560055139481165325273270634606540916552309325176845480923683696038177248042347663714835146294384451756338807544218330078125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (7343560055139481165325273270634606540916552309325176845480923683696038177248042347663714835146294384451756338807544218330078125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 7343560055139481165325273270634606540916552309325176845480923683696038177248042347663714835146294384451756338807544218330078125 + (41542221127638395293634707895296075194395143744686410940210841520104599534864869721737466134892219811496888269818530410693487 : Int) * 1) * (7343560055139481165325273270634606540916552309325176845480923683696038177248042347663714835146294384451756338807544218330078125 : Int) = (7385102276267119560618907978529902616110947453069863256421134525216142776782907217385452301281186604263253227077362748740771612 : Int) * 1 * 7343560055139481165325273270634606540916552309325176845480923683696038177248042347663714835146294384451756338807544218330078125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G012082P03LogY ^ 2) * q11EdgeS005G012082P03LogH1)) = N3.frac (7385102276267119560618907978529902616110947453069863256421134525216142776782907217385452301281186604263253227077362748740771612) (7343560055139481165325273270634606540916552309325176845480923683696038177248042347663714835146294384451756338807544218330078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7343560055139481165325273270634606540916552309325176845480923683696038177248042347663714835146294384451756338807544218330078125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (7343560055139481165325273270634606540916552309325176845480923683696038177248042347663714835146294384451756338807544218330078125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (7385102276267119560618907978529902616110947453069863256421134525216142776782907217385452301281186604263253227077362748740771612 : Int) * 7343560055139481165325273270634606540916552309325176845480923683696038177248042347663714835146294384451756338807544218330078125 = (7385102276267119560618907978529902616110947453069863256421134525216142776782907217385452301281186604263253227077362748740771612 : Int) * 7343560055139481165325273270634606540916552309325176845480923683696038177248042347663714835146294384451756338807544218330078125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G012082P03LogY ^ 2) * q11EdgeS005G012082P03LogH1)) = q11EdgeS005G012082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G012082P03LogY ^ 2) 0 5 q11EdgeS005G012082P03LogH1 q11EdgeS005G012082P03LogH0 q11EdgeS005G012082P03LogH1_exact hBridge32
theorem q11EdgeS005G012082P03LogP0_exact : (q11EdgeS005G012082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G012082P03LogP0 := by
  have hBridge1 : q11EdgeS005G012082P03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G012082P03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G012082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G012082P03LogP1_exact : (q11EdgeS005G012082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G012082P03LogP1 := by
  have hBridge1 : q11EdgeS005G012082P03LogP1 = N3.frac (107233546728910545442489) (6383144606693592102295225) := by simp only [q11EdgeS005G012082P03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082P03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G012082P03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082P03LogY = N3.frac (327465336683) (2526488592235) := by simp only [q11EdgeS005G012082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2526488592235 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2526488592235 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6383144606693592102295225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (327465336683 : Int) * (327465336683 : Int) * (6383144606693592102295225 : Int) = (107233546728910545442489 : Int) * 2526488592235 * 2526488592235 := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082P03LogY * q11EdgeS005G012082P03LogY) = N3.frac (107233546728910545442489) (6383144606693592102295225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P03LogY ^ 2) = (q11EdgeS005G012082P03LogY * q11EdgeS005G012082P03LogY) := pow_two q11EdgeS005G012082P03LogY
  have hBridge10 : (q11EdgeS005G012082P03LogY ^ 2) = N3.frac (107233546728910545442489) (6383144606693592102295225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6383144606693592102295225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6383144606693592102295225 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (107233546728910545442489 : Int) * (6383144606693592102295225 : Int) = (107233546728910545442489 : Int) * 1 * 6383144606693592102295225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082P03LogP0 * (q11EdgeS005G012082P03LogY ^ 2)) = N3.frac (107233546728910545442489) (6383144606693592102295225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6383144606693592102295225 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6383144606693592102295225 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (107233546728910545442489 : Int) * 6383144606693592102295225 = (107233546728910545442489 : Int) * 6383144606693592102295225 := by decide +kernel
  have hBridge19 : (q11EdgeS005G012082P03LogP0 * (q11EdgeS005G012082P03LogY ^ 2)) = q11EdgeS005G012082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P03LogY ^ 2) 0 q11EdgeS005G012082P03LogP0 q11EdgeS005G012082P03LogP1 q11EdgeS005G012082P03LogP0_exact hBridge19
theorem q11EdgeS005G012082P03LogP2_exact : (q11EdgeS005G012082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G012082P03LogP2 := by
  have hBridge1 : q11EdgeS005G012082P03LogP2 = N3.frac (11499033544061441540495052329254821488806515121) (40744535069961492609541001360979009860713057800625) := by simp only [q11EdgeS005G012082P03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082P03LogP1 = N3.frac (107233546728910545442489) (6383144606693592102295225) := by simp only [q11EdgeS005G012082P03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082P03LogY = N3.frac (327465336683) (2526488592235) := by simp only [q11EdgeS005G012082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2526488592235 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2526488592235 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6383144606693592102295225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (327465336683 : Int) * (327465336683 : Int) * (6383144606693592102295225 : Int) = (107233546728910545442489 : Int) * 2526488592235 * 2526488592235 := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082P03LogY * q11EdgeS005G012082P03LogY) = N3.frac (107233546728910545442489) (6383144606693592102295225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P03LogY ^ 2) = (q11EdgeS005G012082P03LogY * q11EdgeS005G012082P03LogY) := pow_two q11EdgeS005G012082P03LogY
  have hBridge10 : (q11EdgeS005G012082P03LogY ^ 2) = N3.frac (107233546728910545442489) (6383144606693592102295225) := hBridge9.trans hBridge8
  have hInt11 : (6383144606693592102295225 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6383144606693592102295225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (40744535069961492609541001360979009860713057800625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (107233546728910545442489 : Int) * (107233546728910545442489 : Int) * (40744535069961492609541001360979009860713057800625 : Int) = (11499033544061441540495052329254821488806515121 : Int) * 6383144606693592102295225 * 6383144606693592102295225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082P03LogP1 * (q11EdgeS005G012082P03LogY ^ 2)) = N3.frac (11499033544061441540495052329254821488806515121) (40744535069961492609541001360979009860713057800625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40744535069961492609541001360979009860713057800625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (40744535069961492609541001360979009860713057800625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (11499033544061441540495052329254821488806515121 : Int) * 40744535069961492609541001360979009860713057800625 = (11499033544061441540495052329254821488806515121 : Int) * 40744535069961492609541001360979009860713057800625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G012082P03LogP1 * (q11EdgeS005G012082P03LogY ^ 2)) = q11EdgeS005G012082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P03LogY ^ 2) 1 q11EdgeS005G012082P03LogP1 q11EdgeS005G012082P03LogP2 q11EdgeS005G012082P03LogP1_exact hBridge19
theorem q11EdgeS005G012082P03LogP3_exact : (q11EdgeS005G012082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G012082P03LogP3 := by
  have hBridge1 : q11EdgeS005G012082P03LogP3 = N3.frac (1233082150884422430922289777367645414774488509730754108159357014376169) (260078259284062621914516621057310215716429400567791417343662003152939515625) := by simp only [q11EdgeS005G012082P03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082P03LogP2 = N3.frac (11499033544061441540495052329254821488806515121) (40744535069961492609541001360979009860713057800625) := by simp only [q11EdgeS005G012082P03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082P03LogY = N3.frac (327465336683) (2526488592235) := by simp only [q11EdgeS005G012082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2526488592235 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2526488592235 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6383144606693592102295225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (327465336683 : Int) * (327465336683 : Int) * (6383144606693592102295225 : Int) = (107233546728910545442489 : Int) * 2526488592235 * 2526488592235 := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082P03LogY * q11EdgeS005G012082P03LogY) = N3.frac (107233546728910545442489) (6383144606693592102295225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P03LogY ^ 2) = (q11EdgeS005G012082P03LogY * q11EdgeS005G012082P03LogY) := pow_two q11EdgeS005G012082P03LogY
  have hBridge10 : (q11EdgeS005G012082P03LogY ^ 2) = N3.frac (107233546728910545442489) (6383144606693592102295225) := hBridge9.trans hBridge8
  have hInt11 : (40744535069961492609541001360979009860713057800625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6383144606693592102295225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (260078259284062621914516621057310215716429400567791417343662003152939515625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11499033544061441540495052329254821488806515121 : Int) * (107233546728910545442489 : Int) * (260078259284062621914516621057310215716429400567791417343662003152939515625 : Int) = (1233082150884422430922289777367645414774488509730754108159357014376169 : Int) * 40744535069961492609541001360979009860713057800625 * 6383144606693592102295225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082P03LogP2 * (q11EdgeS005G012082P03LogY ^ 2)) = N3.frac (1233082150884422430922289777367645414774488509730754108159357014376169) (260078259284062621914516621057310215716429400567791417343662003152939515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (260078259284062621914516621057310215716429400567791417343662003152939515625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (260078259284062621914516621057310215716429400567791417343662003152939515625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1233082150884422430922289777367645414774488509730754108159357014376169 : Int) * 260078259284062621914516621057310215716429400567791417343662003152939515625 = (1233082150884422430922289777367645414774488509730754108159357014376169 : Int) * 260078259284062621914516621057310215716429400567791417343662003152939515625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G012082P03LogP2 * (q11EdgeS005G012082P03LogY ^ 2)) = q11EdgeS005G012082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P03LogY ^ 2) 2 q11EdgeS005G012082P03LogP2 q11EdgeS005G012082P03LogP3 q11EdgeS005G012082P03LogP2_exact hBridge19
theorem q11EdgeS005G012082P03LogP4_exact : (q11EdgeS005G012082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G012082P03LogP4 := by
  have hBridge1 : q11EdgeS005G012082P03LogP4 = N3.frac (132227772447450236606299057263171454802261359182339791934225812153207102529105906736401644641) (1660117138067321973457979775929773955386813178250587235259588276148416868535632029752032162250390625) := by simp only [q11EdgeS005G012082P03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082P03LogP3 = N3.frac (1233082150884422430922289777367645414774488509730754108159357014376169) (260078259284062621914516621057310215716429400567791417343662003152939515625) := by simp only [q11EdgeS005G012082P03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082P03LogY = N3.frac (327465336683) (2526488592235) := by simp only [q11EdgeS005G012082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2526488592235 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2526488592235 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6383144606693592102295225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (327465336683 : Int) * (327465336683 : Int) * (6383144606693592102295225 : Int) = (107233546728910545442489 : Int) * 2526488592235 * 2526488592235 := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082P03LogY * q11EdgeS005G012082P03LogY) = N3.frac (107233546728910545442489) (6383144606693592102295225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P03LogY ^ 2) = (q11EdgeS005G012082P03LogY * q11EdgeS005G012082P03LogY) := pow_two q11EdgeS005G012082P03LogY
  have hBridge10 : (q11EdgeS005G012082P03LogY ^ 2) = N3.frac (107233546728910545442489) (6383144606693592102295225) := hBridge9.trans hBridge8
  have hInt11 : (260078259284062621914516621057310215716429400567791417343662003152939515625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6383144606693592102295225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1660117138067321973457979775929773955386813178250587235259588276148416868535632029752032162250390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1233082150884422430922289777367645414774488509730754108159357014376169 : Int) * (107233546728910545442489 : Int) * (1660117138067321973457979775929773955386813178250587235259588276148416868535632029752032162250390625 : Int) = (132227772447450236606299057263171454802261359182339791934225812153207102529105906736401644641 : Int) * 260078259284062621914516621057310215716429400567791417343662003152939515625 * 6383144606693592102295225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082P03LogP3 * (q11EdgeS005G012082P03LogY ^ 2)) = N3.frac (132227772447450236606299057263171454802261359182339791934225812153207102529105906736401644641) (1660117138067321973457979775929773955386813178250587235259588276148416868535632029752032162250390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1660117138067321973457979775929773955386813178250587235259588276148416868535632029752032162250390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1660117138067321973457979775929773955386813178250587235259588276148416868535632029752032162250390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (132227772447450236606299057263171454802261359182339791934225812153207102529105906736401644641 : Int) * 1660117138067321973457979775929773955386813178250587235259588276148416868535632029752032162250390625 = (132227772447450236606299057263171454802261359182339791934225812153207102529105906736401644641 : Int) * 1660117138067321973457979775929773955386813178250587235259588276148416868535632029752032162250390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G012082P03LogP3 * (q11EdgeS005G012082P03LogY ^ 2)) = q11EdgeS005G012082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P03LogY ^ 2) 3 q11EdgeS005G012082P03LogP3 q11EdgeS005G012082P03LogP4 q11EdgeS005G012082P03LogP3_exact hBridge19
theorem q11EdgeS005G012082P03LogP5_exact : (q11EdgeS005G012082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G012082P03LogP5 := by
  have hBridge1 : q11EdgeS005G012082P03LogP5 = N3.frac (14179253015603405267148724474363134312794391461584624884047111279115785959427052585111558068037564686051266680551449) (10596767756334027655592024921550658789201374183730413918442891318464701554470479578158318665434768231532115929015215322265625) := by simp only [q11EdgeS005G012082P03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082P03LogP4 = N3.frac (132227772447450236606299057263171454802261359182339791934225812153207102529105906736401644641) (1660117138067321973457979775929773955386813178250587235259588276148416868535632029752032162250390625) := by simp only [q11EdgeS005G012082P03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082P03LogY = N3.frac (327465336683) (2526488592235) := by simp only [q11EdgeS005G012082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2526488592235 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2526488592235 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6383144606693592102295225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (327465336683 : Int) * (327465336683 : Int) * (6383144606693592102295225 : Int) = (107233546728910545442489 : Int) * 2526488592235 * 2526488592235 := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082P03LogY * q11EdgeS005G012082P03LogY) = N3.frac (107233546728910545442489) (6383144606693592102295225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P03LogY ^ 2) = (q11EdgeS005G012082P03LogY * q11EdgeS005G012082P03LogY) := pow_two q11EdgeS005G012082P03LogY
  have hBridge10 : (q11EdgeS005G012082P03LogY ^ 2) = N3.frac (107233546728910545442489) (6383144606693592102295225) := hBridge9.trans hBridge8
  have hInt11 : (1660117138067321973457979775929773955386813178250587235259588276148416868535632029752032162250390625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6383144606693592102295225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (10596767756334027655592024921550658789201374183730413918442891318464701554470479578158318665434768231532115929015215322265625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (132227772447450236606299057263171454802261359182339791934225812153207102529105906736401644641 : Int) * (107233546728910545442489 : Int) * (10596767756334027655592024921550658789201374183730413918442891318464701554470479578158318665434768231532115929015215322265625 : Int) = (14179253015603405267148724474363134312794391461584624884047111279115785959427052585111558068037564686051266680551449 : Int) * 1660117138067321973457979775929773955386813178250587235259588276148416868535632029752032162250390625 * 6383144606693592102295225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082P03LogP4 * (q11EdgeS005G012082P03LogY ^ 2)) = N3.frac (14179253015603405267148724474363134312794391461584624884047111279115785959427052585111558068037564686051266680551449) (10596767756334027655592024921550658789201374183730413918442891318464701554470479578158318665434768231532115929015215322265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10596767756334027655592024921550658789201374183730413918442891318464701554470479578158318665434768231532115929015215322265625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (10596767756334027655592024921550658789201374183730413918442891318464701554470479578158318665434768231532115929015215322265625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (14179253015603405267148724474363134312794391461584624884047111279115785959427052585111558068037564686051266680551449 : Int) * 10596767756334027655592024921550658789201374183730413918442891318464701554470479578158318665434768231532115929015215322265625 = (14179253015603405267148724474363134312794391461584624884047111279115785959427052585111558068037564686051266680551449 : Int) * 10596767756334027655592024921550658789201374183730413918442891318464701554470479578158318665434768231532115929015215322265625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G012082P03LogP4 * (q11EdgeS005G012082P03LogY ^ 2)) = q11EdgeS005G012082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P03LogY ^ 2) 4 q11EdgeS005G012082P03LogP4 q11EdgeS005G012082P03LogP5 q11EdgeS005G012082P03LogP4_exact hBridge19
theorem q11EdgeS005G012082P03LogP6_exact : (q11EdgeS005G012082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G012082P03LogP6 := by
  have hBridge1 : q11EdgeS005G012082P03LogP6 = N3.frac (1520491590829753526041970159517527529953458469121471397537283544812642241459431861603964978178819070995490637697437766135390533340235116561) (67640700952228105389697032431245578740434104755218193824080153322916860934421843259016016147280508347370910177654312995115790828465089189609619140625) := by simp only [q11EdgeS005G012082P03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082P03LogP5 = N3.frac (14179253015603405267148724474363134312794391461584624884047111279115785959427052585111558068037564686051266680551449) (10596767756334027655592024921550658789201374183730413918442891318464701554470479578158318665434768231532115929015215322265625) := by simp only [q11EdgeS005G012082P03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082P03LogY = N3.frac (327465336683) (2526488592235) := by simp only [q11EdgeS005G012082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2526488592235 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2526488592235 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6383144606693592102295225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (327465336683 : Int) * (327465336683 : Int) * (6383144606693592102295225 : Int) = (107233546728910545442489 : Int) * 2526488592235 * 2526488592235 := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082P03LogY * q11EdgeS005G012082P03LogY) = N3.frac (107233546728910545442489) (6383144606693592102295225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P03LogY ^ 2) = (q11EdgeS005G012082P03LogY * q11EdgeS005G012082P03LogY) := pow_two q11EdgeS005G012082P03LogY
  have hBridge10 : (q11EdgeS005G012082P03LogY ^ 2) = N3.frac (107233546728910545442489) (6383144606693592102295225) := hBridge9.trans hBridge8
  have hInt11 : (10596767756334027655592024921550658789201374183730413918442891318464701554470479578158318665434768231532115929015215322265625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6383144606693592102295225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (67640700952228105389697032431245578740434104755218193824080153322916860934421843259016016147280508347370910177654312995115790828465089189609619140625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (14179253015603405267148724474363134312794391461584624884047111279115785959427052585111558068037564686051266680551449 : Int) * (107233546728910545442489 : Int) * (67640700952228105389697032431245578740434104755218193824080153322916860934421843259016016147280508347370910177654312995115790828465089189609619140625 : Int) = (1520491590829753526041970159517527529953458469121471397537283544812642241459431861603964978178819070995490637697437766135390533340235116561 : Int) * 10596767756334027655592024921550658789201374183730413918442891318464701554470479578158318665434768231532115929015215322265625 * 6383144606693592102295225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082P03LogP5 * (q11EdgeS005G012082P03LogY ^ 2)) = N3.frac (1520491590829753526041970159517527529953458469121471397537283544812642241459431861603964978178819070995490637697437766135390533340235116561) (67640700952228105389697032431245578740434104755218193824080153322916860934421843259016016147280508347370910177654312995115790828465089189609619140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (67640700952228105389697032431245578740434104755218193824080153322916860934421843259016016147280508347370910177654312995115790828465089189609619140625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (67640700952228105389697032431245578740434104755218193824080153322916860934421843259016016147280508347370910177654312995115790828465089189609619140625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1520491590829753526041970159517527529953458469121471397537283544812642241459431861603964978178819070995490637697437766135390533340235116561 : Int) * 67640700952228105389697032431245578740434104755218193824080153322916860934421843259016016147280508347370910177654312995115790828465089189609619140625 = (1520491590829753526041970159517527529953458469121471397537283544812642241459431861603964978178819070995490637697437766135390533340235116561 : Int) * 67640700952228105389697032431245578740434104755218193824080153322916860934421843259016016147280508347370910177654312995115790828465089189609619140625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G012082P03LogP5 * (q11EdgeS005G012082P03LogY ^ 2)) = q11EdgeS005G012082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P03LogY ^ 2) 5 q11EdgeS005G012082P03LogP5 q11EdgeS005G012082P03LogP6 q11EdgeS005G012082P03LogP5_exact hBridge19
def q11EdgeS005G012082P03LogPositive : QI := ⟨((286633983403 : Rat) / 1099511627776), ((286633983417 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G012082P03LogPositive_exact : logPos q11EdgeS005G012082P03LogArgument q11EdgeS005G012082P03LogK = q11EdgeS005G012082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G012082P03LogArgument q11EdgeS005G012082P03LogK q11EdgeS005G012082P03LogDown q11EdgeS005G012082P03LogUp q11EdgeS005G012082P03LogY q11EdgeS005G012082P03LogH0 q11EdgeS005G012082P03LogP6 q11EdgeS005G012082P03LogPositive
    q11EdgeS005G012082P03LogDown_exact q11EdgeS005G012082P03LogUp_exact q11EdgeS005G012082P03LogY_exact q11EdgeS005G012082P03LogH0_exact q11EdgeS005G012082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G012082P03LogDown = N3.frac (1426976964459) (1099511627776) := by simp only [q11EdgeS005G012082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G012082P03LogUp = N3.frac (356744241115) (274877906944) := by simp only [q11EdgeS005G012082P03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G012082P03LogY = N3.frac (327465336683) (2526488592235) := by simp only [q11EdgeS005G012082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G012082P03LogH0 = N3.frac (7385102276267119560618907978529902616110947453069863256421134525216142776782907217385452301281186604263253227077362748740771612) (7343560055139481165325273270634606540916552309325176845480923683696038177248042347663714835146294384451756338807544218330078125) := by simp only [q11EdgeS005G012082P03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G012082P03LogP6 = N3.frac (1520491590829753526041970159517527529953458469121471397537283544812642241459431861603964978178819070995490637697437766135390533340235116561) (67640700952228105389697032431245578740434104755218193824080153322916860934421843259016016147280508347370910177654312995115790828465089189609619140625) := by simp only [q11EdgeS005G012082P03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1426976964459 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G012082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2526488592235 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2526488592235 ≤ (327465336683 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G012082P03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2526488592235 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (7343560055139481165325273270634606540916552309325176845480923683696038177248042347663714835146294384451756338807544218330078125 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (18553420705702526745950946961392301244633383170596704311181516999168673916082221917358563335039246399650403744707110090766272564588818359375 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (327465336683 : Int) * (7385102276267119560618907978529902616110947453069863256421134525216142776782907217385452301281186604263253227077362748740771612 : Int) * (18553420705702526745950946961392301244633383170596704311181516999168673916082221917358563335039246399650403744707110090766272564588818359375 : Int) = (2418365003336201987360685729045089495567973907801644113184717578936739547745813227540677808825280923618815701169774844604119110212788642996 : Int) * 2526488592235 * 7343560055139481165325273270634606540916552309325176845480923683696038177248042347663714835146294384451756338807544218330078125 := by decide +kernel
  have hBridge21 : (q11EdgeS005G012082P03LogY * q11EdgeS005G012082P03LogH0) = N3.frac (2418365003336201987360685729045089495567973907801644113184717578936739547745813227540677808825280923618815701169774844604119110212788642996) (18553420705702526745950946961392301244633383170596704311181516999168673916082221917358563335039246399650403744707110090766272564588818359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (18553420705702526745950946961392301244633383170596704311181516999168673916082221917358563335039246399650403744707110090766272564588818359375 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (18553420705702526745950946961392301244633383170596704311181516999168673916082221917358563335039246399650403744707110090766272564588818359375 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (2418365003336201987360685729045089495567973907801644113184717578936739547745813227540677808825280923618815701169774844604119110212788642996 : Int) * (18553420705702526745950946961392301244633383170596704311181516999168673916082221917358563335039246399650403744707110090766272564588818359375 : Int) = (4836730006672403974721371458090178991135947815603288226369435157873479095491626455081355617650561847237631402339549689208238220425577285992 : Int) * 1 * 18553420705702526745950946961392301244633383170596704311181516999168673916082221917358563335039246399650403744707110090766272564588818359375 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G012082P03LogY * q11EdgeS005G012082P03LogH0)) = N3.frac (4836730006672403974721371458090178991135947815603288226369435157873479095491626455081355617650561847237631402339549689208238220425577285992) (18553420705702526745950946961392301244633383170596704311181516999168673916082221917358563335039246399650403744707110090766272564588818359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2526488592235 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (67640700952228105389697032431245578740434104755218193824080153322916860934421843259016016147280508347370910177654312995115790828465089189609619140625 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (170893459326583409972616871540374781659487205795793733784859637812619177346152709429105199107260759958204297218132478993506160801027487552500523651812166748046875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (327465336683 : Int) * (1520491590829753526041970159517527529953458469121471397537283544812642241459431861603964978178819070995490637697437766135390533340235116561 : Int) * (170893459326583409972616871540374781659487205795793733784859637812619177346152709429105199107260759958204297218132478993506160801027487552500523651812166748046875 : Int) = (497908290714735513739240166675046369435930644911120390418901093047307609754340635846039851987067735262879621648365829973965076761951029035027614107163 : Int) * 2526488592235 * 67640700952228105389697032431245578740434104755218193824080153322916860934421843259016016147280508347370910177654312995115790828465089189609619140625 := by decide +kernel
  have hBridge31 : (q11EdgeS005G012082P03LogY * q11EdgeS005G012082P03LogP6) = N3.frac (497908290714735513739240166675046369435930644911120390418901093047307609754340635846039851987067735262879621648365829973965076761951029035027614107163) (170893459326583409972616871540374781659487205795793733784859637812619177346152709429105199107260759958204297218132478993506160801027487552500523651812166748046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2526488592235 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2526488592235 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (6383144606693592102295225 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (327465336683 : Int) * (327465336683 : Int) * (6383144606693592102295225 : Int) = (107233546728910545442489 : Int) * 2526488592235 * 2526488592235 := by decide +kernel
  have hBridge36 : (q11EdgeS005G012082P03LogY * q11EdgeS005G012082P03LogY) = N3.frac (107233546728910545442489) (6383144606693592102295225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G012082P03LogY ^ 2) = (q11EdgeS005G012082P03LogY * q11EdgeS005G012082P03LogY) := pow_two q11EdgeS005G012082P03LogY
  have hBridge38 : (q11EdgeS005G012082P03LogY ^ 2) = N3.frac (107233546728910545442489) (6383144606693592102295225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (6383144606693592102295225 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (6383144606693592102295225 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 6383144606693592102295225 - (107233546728910545442489 : Int) * 1) * (6383144606693592102295225 : Int) = (6275911059964681556852736 : Int) * 1 * 6383144606693592102295225 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G012082P03LogY ^ 2)) = N3.frac (6275911059964681556852736) (6383144606693592102295225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (170893459326583409972616871540374781659487205795793733784859637812619177346152709429105199107260759958204297218132478993506160801027487552500523651812166748046875 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (6383144606693592102295225 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (168022537095376933247442615930502042540084758499416788363919472851693534922082862372393508349789005130566787874707851504899151784388929595427299891609600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (6275911059964681556852736 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (497908290714735513739240166675046369435930644911120390418901093047307609754340635846039851987067735262879621648365829973965076761951029035027614107163 : Int) * 6383144606693592102295225 * (168022537095376933247442615930502042540084758499416788363919472851693534922082862372393508349789005130566787874707851504899151784388929595427299891609600000000000 : Int) = (497908290714735513739240166675046369435930644911120390418901093047307609754340635846039851987067735262879621648365829973965076761951029035027614107163 : Int) * 170893459326583409972616871540374781659487205795793733784859637812619177346152709429105199107260759958204297218132478993506160801027487552500523651812166748046875 * (6275911059964681556852736 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G012082P03LogY * q11EdgeS005G012082P03LogP6) / ((1 : Rat) - (q11EdgeS005G012082P03LogY ^ 2))) = N3.frac (497908290714735513739240166675046369435930644911120390418901093047307609754340635846039851987067735262879621648365829973965076761951029035027614107163) (168022537095376933247442615930502042540084758499416788363919472851693534922082862372393508349789005130566787874707851504899151784388929595427299891609600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (168022537095376933247442615930502042540084758499416788363919472851693534922082862372393508349789005130566787874707851504899151784388929595427299891609600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (84011268547688466623721307965251021270042379249708394181959736425846767461041431186196754174894502565283393937353925752449575892194464797713649945804800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (497908290714735513739240166675046369435930644911120390418901093047307609754340635846039851987067735262879621648365829973965076761951029035027614107163 : Int) * (84011268547688466623721307965251021270042379249708394181959736425846767461041431186196754174894502565283393937353925752449575892194464797713649945804800000000000 : Int) = (497908290714735513739240166675046369435930644911120390418901093047307609754340635846039851987067735262879621648365829973965076761951029035027614107163 : Int) * 1 * 168022537095376933247442615930502042540084758499416788363919472851693534922082862372393508349789005130566787874707851504899151784388929595427299891609600000000000 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G012082P03LogY * q11EdgeS005G012082P03LogP6) / ((1 : Rat) - (q11EdgeS005G012082P03LogY ^ 2)))) = N3.frac (497908290714735513739240166675046369435930644911120390418901093047307609754340635846039851987067735262879621648365829973965076761951029035027614107163) (84011268547688466623721307965251021270042379249708394181959736425846767461041431186196754174894502565283393937353925752449575892194464797713649945804800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G012082P03LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G012082P03LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G012082P03LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G012082P03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((356744241115 : Int) * 1099511627776 - (1426976964459 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G012082P03LogUp - q11EdgeS005G012082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1426976964459 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1426976964459 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1426976964459 : Int) = (1 : Int) * 1099511627776 * (1426976964459 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G012082P03LogUp - q11EdgeS005G012082P03LogDown) / q11EdgeS005G012082P03LogDown) = N3.frac (1) (1426976964459) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (18553420705702526745950946961392301244633383170596704311181516999168673916082221917358563335039246399650403744707110090766272564588818359375 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (84011268547688466623721307965251021270042379249708394181959736425846767461041431186196754174894502565283393937353925752449575892194464797713649945804800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (6468867678172011930026540713324328637793263202227546352010899704790201094500190201337150071466876697526821333176252282938617343698973789423951045826969600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((4836730006672403974721371458090178991135947815603288226369435157873479095491626455081355617650561847237631402339549689208238220425577285992 : Int) * 84011268547688466623721307965251021270042379249708394181959736425846767461041431186196754174894502565283393937353925752449575892194464797713649945804800000000000 - (497908290714735513739240166675046369435930644911120390418901093047307609754340635846039851987067735262879621648365829973965076761951029035027614107163 : Int) * 18553420705702526745950946961392301244633383170596704311181516999168673916082221917358563335039246399650403744707110090766272564588818359375) * (6468867678172011930026540713324328637793263202227546352010899704790201094500190201337150071466876697526821333176252282938617343698973789423951045826969600000000000 : Int) = (1686382630124904846502881500166506602176687203862605148959216968176545221732083738221070233770784404467376864937467182350375991508976804305545975825960909052619233 : Int) * 18553420705702526745950946961392301244633383170596704311181516999168673916082221917358563335039246399650403744707110090766272564588818359375 * 84011268547688466623721307965251021270042379249708394181959736425846767461041431186196754174894502565283393937353925752449575892194464797713649945804800000000000 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G012082P03LogY * q11EdgeS005G012082P03LogH0)) - ((2 : Rat) * ((q11EdgeS005G012082P03LogY * q11EdgeS005G012082P03LogP6) / ((1 : Rat) - (q11EdgeS005G012082P03LogY ^ 2))))) = N3.frac (1686382630124904846502881500166506602176687203862605148959216968176545221732083738221070233770784404467376864937467182350375991508976804305545975825960909052619233) (6468867678172011930026540713324328637793263202227546352010899704790201094500190201337150071466876697526821333176252282938617343698973789423951045826969600000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G012082P03LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (6468867678172011930026540713324328637793263202227546352010899704790201094500190201337150071466876697526821333176252282938617343698973789423951045826969600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (6468867678172011930026540713324328637793263202227546352010899704790201094500190201337150071466876697526821333176252282938617343698973789423951045826969600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((1686382630124904846502881500166506602176687203862605148959216968176545221732083738221070233770784404467376864937467182350375991508976804305545975825960909052619233 : Int) * 1 + (0 : Int) * 6468867678172011930026540713324328637793263202227546352010899704790201094500190201337150071466876697526821333176252282938617343698973789423951045826969600000000000) * (6468867678172011930026540713324328637793263202227546352010899704790201094500190201337150071466876697526821333176252282938617343698973789423951045826969600000000000 : Int) = (1686382630124904846502881500166506602176687203862605148959216968176545221732083738221070233770784404467376864937467182350375991508976804305545975825960909052619233 : Int) * 6468867678172011930026540713324328637793263202227546352010899704790201094500190201337150071466876697526821333176252282938617343698973789423951045826969600000000000 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G012082P03LogY * q11EdgeS005G012082P03LogH0)) - ((2 : Rat) * ((q11EdgeS005G012082P03LogY * q11EdgeS005G012082P03LogP6) / ((1 : Rat) - (q11EdgeS005G012082P03LogY ^ 2))))) + ((q11EdgeS005G012082P03LogK : Rat) * L2.lo)) = N3.frac (1686382630124904846502881500166506602176687203862605148959216968176545221732083738221070233770784404467376864937467182350375991508976804305545975825960909052619233) (6468867678172011930026540713324328637793263202227546352010899704790201094500190201337150071466876697526821333176252282938617343698973789423951045826969600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (18553420705702526745950946961392301244633383170596704311181516999168673916082221917358563335039246399650403744707110090766272564588818359375 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (84011268547688466623721307965251021270042379249708394181959736425846767461041431186196754174894502565283393937353925752449575892194464797713649945804800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (431257845211467462001769380888288575852884213481836423467393313652680072966679346755810004764458446501788088878416818862574489579931585961596736388464640000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((4836730006672403974721371458090178991135947815603288226369435157873479095491626455081355617650561847237631402339549689208238220425577285992 : Int) * 84011268547688466623721307965251021270042379249708394181959736425846767461041431186196754174894502565283393937353925752449575892194464797713649945804800000000000 + (497908290714735513739240166675046369435930644911120390418901093047307609754340635846039851987067735262879621648365829973965076761951029035027614107163 : Int) * 18553420705702526745950946961392301244633383170596704311181516999168673916082221917358563335039246399650403744707110090766272564588818359375) * (431257845211467462001769380888288575852884213481836423467393313652680072966679346755810004764458446501788088878416818862574489579931585961596736388464640000000000 : Int) = (112425508680105514884863384618823305856309622983715897885035300553403732670757940674882579446071636111559019744530042938948288621664495075125762286490344108341489 : Int) * 18553420705702526745950946961392301244633383170596704311181516999168673916082221917358563335039246399650403744707110090766272564588818359375 * 84011268547688466623721307965251021270042379249708394181959736425846767461041431186196754174894502565283393937353925752449575892194464797713649945804800000000000 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G012082P03LogY * q11EdgeS005G012082P03LogH0)) + ((2 : Rat) * ((q11EdgeS005G012082P03LogY * q11EdgeS005G012082P03LogP6) / ((1 : Rat) - (q11EdgeS005G012082P03LogY ^ 2))))) = N3.frac (112425508680105514884863384618823305856309622983715897885035300553403732670757940674882579446071636111559019744530042938948288621664495075125762286490344108341489) (431257845211467462001769380888288575852884213481836423467393313652680072966679346755810004764458446501788088878416818862574489579931585961596736388464640000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (431257845211467462001769380888288575852884213481836423467393313652680072966679346755810004764458446501788088878416818862574489579931585961596736388464640000000000 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1426976964459 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1293773535634402386005308142664865727558652640445509270402179940958040218900038040267430014293375339505364266635250456587723468739794757884790209165393920000000000 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((112425508680105514884863384618823305856309622983715897885035300553403732670757940674882579446071636111559019744530042938948288621664495075125762286490344108341489 : Int) * 1426976964459 + (1 : Int) * 431257845211467462001769380888288575852884213481836423467393313652680072966679346755810004764458446501788088878416818862574489579931585961596736388464640000000000) * (1293773535634402386005308142664865727558652640445509270402179940958040218900038040267430014293375339505364266635250456587723468739794757884790209165393920000000000 : Int) = (337276526041223198067965261759939993218287495180872200406850466382807115638654309291148134615770898455688694480955638277230577889893896756695115382601912325024467 : Int) * 431257845211467462001769380888288575852884213481836423467393313652680072966679346755810004764458446501788088878416818862574489579931585961596736388464640000000000 * 1426976964459 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G012082P03LogY * q11EdgeS005G012082P03LogH0)) + ((2 : Rat) * ((q11EdgeS005G012082P03LogY * q11EdgeS005G012082P03LogP6) / ((1 : Rat) - (q11EdgeS005G012082P03LogY ^ 2))))) + ((q11EdgeS005G012082P03LogUp - q11EdgeS005G012082P03LogDown) / q11EdgeS005G012082P03LogDown)) = N3.frac (337276526041223198067965261759939993218287495180872200406850466382807115638654309291148134615770898455688694480955638277230577889893896756695115382601912325024467) (1293773535634402386005308142664865727558652640445509270402179940958040218900038040267430014293375339505364266635250456587723468739794757884790209165393920000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G012082P03LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1293773535634402386005308142664865727558652640445509270402179940958040218900038040267430014293375339505364266635250456587723468739794757884790209165393920000000000 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1293773535634402386005308142664865727558652640445509270402179940958040218900038040267430014293375339505364266635250456587723468739794757884790209165393920000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((337276526041223198067965261759939993218287495180872200406850466382807115638654309291148134615770898455688694480955638277230577889893896756695115382601912325024467 : Int) * 1 + (0 : Int) * 1293773535634402386005308142664865727558652640445509270402179940958040218900038040267430014293375339505364266635250456587723468739794757884790209165393920000000000) * (1293773535634402386005308142664865727558652640445509270402179940958040218900038040267430014293375339505364266635250456587723468739794757884790209165393920000000000 : Int) = (337276526041223198067965261759939993218287495180872200406850466382807115638654309291148134615770898455688694480955638277230577889893896756695115382601912325024467 : Int) * 1293773535634402386005308142664865727558652640445509270402179940958040218900038040267430014293375339505364266635250456587723468739794757884790209165393920000000000 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G012082P03LogY * q11EdgeS005G012082P03LogH0)) + ((2 : Rat) * ((q11EdgeS005G012082P03LogY * q11EdgeS005G012082P03LogP6) / ((1 : Rat) - (q11EdgeS005G012082P03LogY ^ 2))))) + ((q11EdgeS005G012082P03LogUp - q11EdgeS005G012082P03LogDown) / q11EdgeS005G012082P03LogDown)) + ((q11EdgeS005G012082P03LogK : Rat) * L2.hi)) = N3.frac (337276526041223198067965261759939993218287495180872200406850466382807115638654309291148134615770898455688694480955638277230577889893896756695115382601912325024467) (1293773535634402386005308142664865727558652640445509270402179940958040218900038040267430014293375339505364266635250456587723468739794757884790209165393920000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (6468867678172011930026540713324328637793263202227546352010899704790201094500190201337150071466876697526821333176252282938617343698973789423951045826969600000000000 : Nat) := by decide +kernel
  have hInt113 : (286633983403 : Int) * 6468867678172011930026540713324328637793263202227546352010899704790201094500190201337150071466876697526821333176252282938617343698973789423951045826969600000000000 ≤ (1686382630124904846502881500166506602176687203862605148959216968176545221732083738221070233770784404467376864937467182350375991508976804305545975825960909052619233 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (1686382630124904846502881500166506602176687203862605148959216968176545221732083738221070233770784404467376864937467182350375991508976804305545975825960909052619233 : Int) * 1099511627776 < ((286633983403 : Int)+1) * 6468867678172011930026540713324328637793263202227546352010899704790201094500190201337150071466876697526821333176252282938617343698973789423951045826969600000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G012082P03LogY * q11EdgeS005G012082P03LogH0)) - ((2 : Rat) * ((q11EdgeS005G012082P03LogY * q11EdgeS005G012082P03LogP6) / ((1 : Rat) - (q11EdgeS005G012082P03LogY ^ 2))))) + ((q11EdgeS005G012082P03LogK : Rat) * L2.lo))) = N3.frac (286633983403) 1099511627776 := root129_rdn_cert (286633983403 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1293773535634402386005308142664865727558652640445509270402179940958040218900038040267430014293375339505364266635250456587723468739794757884790209165393920000000000 : Nat) := by decide +kernel
  have hInt117 : ((286633983417 : Int)-1) * 1293773535634402386005308142664865727558652640445509270402179940958040218900038040267430014293375339505364266635250456587723468739794757884790209165393920000000000 < (337276526041223198067965261759939993218287495180872200406850466382807115638654309291148134615770898455688694480955638277230577889893896756695115382601912325024467 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (337276526041223198067965261759939993218287495180872200406850466382807115638654309291148134615770898455688694480955638277230577889893896756695115382601912325024467 : Int) * 1099511627776 ≤ (286633983417 : Int) * 1293773535634402386005308142664865727558652640445509270402179940958040218900038040267430014293375339505364266635250456587723468739794757884790209165393920000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G012082P03LogY * q11EdgeS005G012082P03LogH0)) + ((2 : Rat) * ((q11EdgeS005G012082P03LogY * q11EdgeS005G012082P03LogP6) / ((1 : Rat) - (q11EdgeS005G012082P03LogY ^ 2))))) + ((q11EdgeS005G012082P03LogUp - q11EdgeS005G012082P03LogDown) / q11EdgeS005G012082P03LogDown)) + ((q11EdgeS005G012082P03LogK : Rat) * L2.hi))) = N3.frac (286633983417) 1099511627776 := root129_rup_cert (286633983417 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G012082P03LogPositive.lo = N3.frac (286633983403) (1099511627776) := by simp only [q11EdgeS005G012082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G012082P03LogPositive.hi = N3.frac (286633983417) (1099511627776) := by simp only [q11EdgeS005G012082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (286633983403 : Int) * 1099511627776 = (286633983403 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G012082P03LogY * q11EdgeS005G012082P03LogH0)) - ((2 : Rat) * ((q11EdgeS005G012082P03LogY * q11EdgeS005G012082P03LogP6) / ((1 : Rat) - (q11EdgeS005G012082P03LogY ^ 2))))) + ((q11EdgeS005G012082P03LogK : Rat) * L2.lo))) = q11EdgeS005G012082P03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (286633983417 : Int) * 1099511627776 = (286633983417 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G012082P03LogY * q11EdgeS005G012082P03LogH0)) + ((2 : Rat) * ((q11EdgeS005G012082P03LogY * q11EdgeS005G012082P03LogP6) / ((1 : Rat) - (q11EdgeS005G012082P03LogY ^ 2))))) + ((q11EdgeS005G012082P03LogUp - q11EdgeS005G012082P03LogDown) / q11EdgeS005G012082P03LogDown)) + ((q11EdgeS005G012082P03LogK : Rat) * L2.hi))) = q11EdgeS005G012082P03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G012082P03LogValue : QI := ⟨((286633983403 : Rat) / 1099511627776), ((286633983417 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G012082P03LogValue_exact : logI q11EdgeS005G012082P03LogArgument = q11EdgeS005G012082P03LogValue := by
  refine q11LogI082_exact q11EdgeS005G012082P03LogArgument q11EdgeS005G012082P03LogK q11EdgeS005G012082P03LogPositive q11EdgeS005G012082P03LogValue q11EdgeS005G012082P03LogK_exact q11EdgeS005G012082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G012082P03LogArgument = N3.frac (51959830002854630382896712021715290638881) (40035991251635262405935615181826126562500) := by simp only [q11EdgeS005G012082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (40035991251635262405935615181826126562500 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 40035991251635262405935615181826126562500 < (51959830002854630382896712021715290638881 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G012082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G012082P03LogPositive.lo = N3.frac (286633983403) (1099511627776) := by simp only [q11EdgeS005G012082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G012082P03LogPositive.hi = N3.frac (286633983417) (1099511627776) := by simp only [q11EdgeS005G012082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G012082P03LogValue.lo = N3.frac (286633983403) (1099511627776) := by simp only [q11EdgeS005G012082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G012082P03LogValue.hi = N3.frac (286633983417) (1099511627776) := by simp only [q11EdgeS005G012082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (286633983403 : Int) * 1099511627776 = (286633983403 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G012082P03LogPositive.lo = q11EdgeS005G012082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (286633983417 : Int) * 1099511627776 = (286633983417 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G012082P03LogPositive.hi = q11EdgeS005G012082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G012082P03AtanMagnitude : Rat := ((44624639637447445359 : Rat) / 223536286853125000000)
def q11EdgeS005G012082P03AtanReduced : Rat := ((44624639637447445359 : Rat) / 223536286853125000000)
def q11EdgeS005G012082P03AtanRatio : Rat := ((-45037728303335218564 : Rat) / 938769787049947445359)
def q11EdgeS005G012082P03AtanDown : Rat := ((-52749360537 : Rat) / 1099511627776)
def q11EdgeS005G012082P03AtanUp : Rat := ((-6593670067 : Rat) / 137438953472)
def q11EdgeS005G012082P03AtanIndex : Nat := 1
theorem q11EdgeS005G012082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G012082P03AtanArgument = q11EdgeS005G012082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS005G012082P03AtanArgument = N3.frac (44624639637447445359) (223536286853125000000) := by simp only [q11EdgeS005G012082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (223536286853125000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 223536286853125000000 ≤ (44624639637447445359 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G012082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G012082P03AtanMagnitude = N3.frac (44624639637447445359) (223536286853125000000) := by simp only [q11EdgeS005G012082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (223536286853125000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (223536286853125000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (44624639637447445359 : Int) * 223536286853125000000 = (44624639637447445359 : Int) * 223536286853125000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G012082P03AtanArgument = q11EdgeS005G012082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G012082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS005G012082P03AtanMagnitude = q11EdgeS005G012082P03AtanReduced := by
  have hBridge1 : q11EdgeS005G012082P03AtanMagnitude = N3.frac (44624639637447445359) (223536286853125000000) := by simp only [q11EdgeS005G012082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (223536286853125000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (44624639637447445359 : Int) * 1 ≤ (1 : Int) * 223536286853125000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G012082P03AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G012082P03AtanReduced = N3.frac (44624639637447445359) (223536286853125000000) := by simp only [q11EdgeS005G012082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (223536286853125000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (223536286853125000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (44624639637447445359 : Int) * 223536286853125000000 = (44624639637447445359 : Int) * 223536286853125000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G012082P03AtanMagnitude = q11EdgeS005G012082P03AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G012082P03AtanIndex_exact : atIdx q11EdgeS005G012082P03AtanReduced = q11EdgeS005G012082P03AtanIndex := by
  have hBridge1 : q11EdgeS005G012082P03AtanReduced = N3.frac (44624639637447445359) (223536286853125000000) := by simp only [q11EdgeS005G012082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (223536286853125000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 223536286853125000000 ≤ (44624639637447445359 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G012082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (223536286853125000000 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (44624639637447445359 : Int) * 8 < (3 : Int) * 223536286853125000000 := by decide +kernel
  have hBridge25 : q11EdgeS005G012082P03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G012082P03AtanIndex]
theorem q11EdgeS005G012082P03AtanRatio_exact : (q11EdgeS005G012082P03AtanReduced - (q11EdgeS005G012082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS005G012082P03AtanReduced * ((q11EdgeS005G012082P03AtanIndex : Rat) / 4)) = q11EdgeS005G012082P03AtanRatio := by
  have hBridge1 : q11EdgeS005G012082P03AtanReduced = N3.frac (44624639637447445359) (223536286853125000000) := by simp only [q11EdgeS005G012082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G012082P03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G012082P03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G012082P03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G012082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (223536286853125000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (223536286853125000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((44624639637447445359 : Int) * 4 - (1 : Int) * 223536286853125000000) * (223536286853125000000 : Int) = (-11259432075833804641 : Int) * 223536286853125000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G012082P03AtanReduced - ((q11EdgeS005G012082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-11259432075833804641) (223536286853125000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (223536286853125000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (44624639637447445359 : Int) * (1 : Int) * (894145147412500000000 : Int) = (44624639637447445359 : Int) * 223536286853125000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G012082P03AtanReduced * ((q11EdgeS005G012082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (44624639637447445359) (894145147412500000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 894145147412500000000 + (44624639637447445359 : Int) * 1) * (894145147412500000000 : Int) = (938769787049947445359 : Int) * 1 * 894145147412500000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G012082P03AtanReduced * ((q11EdgeS005G012082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (938769787049947445359) (894145147412500000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (223536286853125000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (938769787049947445359 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (938769787049947445359 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-11259432075833804641 : Int) * 894145147412500000000 * (938769787049947445359 : Int) = (-45037728303335218564 : Int) * 223536286853125000000 * (938769787049947445359 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G012082P03AtanReduced - ((q11EdgeS005G012082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G012082P03AtanReduced * ((q11EdgeS005G012082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-45037728303335218564) (938769787049947445359) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G012082P03AtanRatio = N3.frac (-45037728303335218564) (938769787049947445359) := by simp only [q11EdgeS005G012082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (938769787049947445359 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (938769787049947445359 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-45037728303335218564 : Int) * 938769787049947445359 = (-45037728303335218564 : Int) * 938769787049947445359 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G012082P03AtanReduced - ((q11EdgeS005G012082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G012082P03AtanReduced * ((q11EdgeS005G012082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G012082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G012082P03AtanDown_exact : rdn q11EdgeS005G012082P03AtanRatio = q11EdgeS005G012082P03AtanDown := by
  have hBridge1 : q11EdgeS005G012082P03AtanRatio = N3.frac (-45037728303335218564) (938769787049947445359) := by simp only [q11EdgeS005G012082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (938769787049947445359 : Nat) := by decide +kernel
  have hInt3 : (-52749360537 : Int) * 938769787049947445359 ≤ (-45037728303335218564 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-45037728303335218564 : Int) * 1099511627776 < ((-52749360537 : Int)+1) * 938769787049947445359 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G012082P03AtanRatio) = N3.frac (-52749360537) 1099511627776 := root129_rdn_cert (-52749360537 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G012082P03AtanDown = N3.frac (-52749360537) (1099511627776) := by simp only [q11EdgeS005G012082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-52749360537 : Int) * 1099511627776 = (-52749360537 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G012082P03AtanRatio) = q11EdgeS005G012082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G012082P03AtanUp_exact : rup q11EdgeS005G012082P03AtanRatio = q11EdgeS005G012082P03AtanUp := by
  have hBridge1 : q11EdgeS005G012082P03AtanRatio = N3.frac (-45037728303335218564) (938769787049947445359) := by simp only [q11EdgeS005G012082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (938769787049947445359 : Nat) := by decide +kernel
  have hInt3 : ((-52749360536 : Int)-1) * 938769787049947445359 < (-45037728303335218564 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-45037728303335218564 : Int) * 1099511627776 ≤ (-52749360536 : Int) * 938769787049947445359 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G012082P03AtanRatio) = N3.frac (-52749360536) 1099511627776 := root129_rup_cert (-52749360536 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G012082P03AtanUp = N3.frac (-6593670067) (137438953472) := by simp only [q11EdgeS005G012082P03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-52749360536 : Int) * 137438953472 = (-6593670067 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G012082P03AtanRatio) = q11EdgeS005G012082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G012082P03AtanH0 : Rat := ((993404521740141607460611828956579380773176753277744092684746050139223957174146419365717756010398045781683615952798669498957 : Rat) / (385 * 2 ^ 400))
def q11EdgeS005G012082P03AtanH1 : Rat := ((821221220350138525530222116564166040801513933131271222000791982049988245918070347277797687636165161 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS005G012082P03AtanH2 : Rat := ((135823959469225183108182267385147259908780491796493172791850170454264216557 : Rat) / (385 * 2 ^ 240))
def q11EdgeS005G012082P03AtanH3 : Rat := ((16047792771348064117179351393100374434317525992231 : Rat) / (77 * 2 ^ 160))
def q11EdgeS005G012082P03AtanH4 : Rat := ((13273141560427359205412615 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G012082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G012082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G012082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G012082P03AtanP1 : Rat := ((2782495037062412928369 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G012082P03AtanP2 : Rat := ((7742278631276958695866653382933593925000161 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G012082P03AtanP3 : Rat := ((21542851867082508825329683637897282690851084131425725606806467409 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G012082P03AtanP4 : Rat := ((59942878404327816946432743143557406080780661340125369520603475379186210242243850025921 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G012082P03AtanP5 : Rat := ((166790761667277840550574591709916112052260835534035818092691931720906403676375684494259243403575586166252849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G012082P03AtanP6 : Rat := ((464094466567060336492601911804646940985934075031444641535839973359464433107915066525161233615697602712227908047481939389779173281 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G012082P03AtanH6_exact : hsum (-q11EdgeS005G012082P03AtanDown ^ 2) 6 0 = q11EdgeS005G012082P03AtanH6 := by
  have hBridge1 : q11EdgeS005G012082P03AtanDown = N3.frac (-52749360537) (1099511627776) := by simp only [q11EdgeS005G012082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-52749360537 : Int) * (-52749360537 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2782495037062412928369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G012082P03AtanDown * q11EdgeS005G012082P03AtanDown) = N3.frac (2782495037062412928369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P03AtanDown ^ 2) = (q11EdgeS005G012082P03AtanDown * q11EdgeS005G012082P03AtanDown) := pow_two q11EdgeS005G012082P03AtanDown
  have hBridge8 : (q11EdgeS005G012082P03AtanDown ^ 2) = N3.frac (2782495037062412928369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082P03AtanDown ^ 2)) = N3.frac (-2782495037062412928369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2782495037062412928369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082P03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G012082P03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G012082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G012082P03AtanH5_exact : hsum (-q11EdgeS005G012082P03AtanDown ^ 2) 5 1 = q11EdgeS005G012082P03AtanH5 := by
  have hBridge1 : q11EdgeS005G012082P03AtanDown = N3.frac (-52749360537) (1099511627776) := by simp only [q11EdgeS005G012082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-52749360537 : Int) * (-52749360537 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2782495037062412928369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G012082P03AtanDown * q11EdgeS005G012082P03AtanDown) = N3.frac (2782495037062412928369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P03AtanDown ^ 2) = (q11EdgeS005G012082P03AtanDown * q11EdgeS005G012082P03AtanDown) := pow_two q11EdgeS005G012082P03AtanDown
  have hBridge8 : (q11EdgeS005G012082P03AtanDown ^ 2) = N3.frac (2782495037062412928369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082P03AtanDown ^ 2)) = N3.frac (-2782495037062412928369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2782495037062412928369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082P03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G012082P03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G012082P03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G012082P03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-2782495037062412928369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G012082P03AtanDown ^ 2)) * q11EdgeS005G012082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G012082P03AtanDown ^ 2)) * q11EdgeS005G012082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G012082P03AtanDown ^ 2)) * q11EdgeS005G012082P03AtanH6)) = q11EdgeS005G012082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G012082P03AtanDown ^ 2) 5 0 q11EdgeS005G012082P03AtanH6 q11EdgeS005G012082P03AtanH5 q11EdgeS005G012082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_03cced8e17e0320a : q11EdgeS005G012082P03AtanH4 = N3.frac (13273141560427359205412615) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G012082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P03AtanH4_exact : hsum (-q11EdgeS005G012082P03AtanDown ^ 2) 4 2 = q11EdgeS005G012082P03AtanH4 := by
  have hBridge1 : q11EdgeS005G012082P03AtanDown = N3.frac (-52749360537) (1099511627776) := by simp only [q11EdgeS005G012082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-52749360537 : Int) * (-52749360537 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2782495037062412928369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G012082P03AtanDown * q11EdgeS005G012082P03AtanDown) = N3.frac (2782495037062412928369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P03AtanDown ^ 2) = (q11EdgeS005G012082P03AtanDown * q11EdgeS005G012082P03AtanDown) := pow_two q11EdgeS005G012082P03AtanDown
  have hBridge8 : (q11EdgeS005G012082P03AtanDown ^ 2) = N3.frac (2782495037062412928369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082P03AtanDown ^ 2)) = N3.frac (-2782495037062412928369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2782495037062412928369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082P03AtanH4 = N3.frac (13273141560427359205412615) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_03cced8e17e0320a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G012082P03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G012082P03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2782495037062412928369 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2782495037062412928369 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G012082P03AtanDown ^ 2)) * q11EdgeS005G012082P03AtanH5) = N3.frac (-2782495037062412928369) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2782495037062412928369 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13273141560427359205412615 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G012082P03AtanDown ^ 2)) * q11EdgeS005G012082P03AtanH5)) = N3.frac (13273141560427359205412615) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13273141560427359205412615 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13273141560427359205412615 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G012082P03AtanDown ^ 2)) * q11EdgeS005G012082P03AtanH5)) = q11EdgeS005G012082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G012082P03AtanDown ^ 2) 4 1 q11EdgeS005G012082P03AtanH5 q11EdgeS005G012082P03AtanH4 q11EdgeS005G012082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3d32f47c2d76a3b2 : q11EdgeS005G012082P03AtanH3 = N3.frac (16047792771348064117179351393100374434317525992231) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G012082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P03AtanH3_exact : hsum (-q11EdgeS005G012082P03AtanDown ^ 2) 3 3 = q11EdgeS005G012082P03AtanH3 := by
  have hBridge1 : q11EdgeS005G012082P03AtanDown = N3.frac (-52749360537) (1099511627776) := by simp only [q11EdgeS005G012082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-52749360537 : Int) * (-52749360537 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2782495037062412928369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G012082P03AtanDown * q11EdgeS005G012082P03AtanDown) = N3.frac (2782495037062412928369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P03AtanDown ^ 2) = (q11EdgeS005G012082P03AtanDown * q11EdgeS005G012082P03AtanDown) := pow_two q11EdgeS005G012082P03AtanDown
  have hBridge8 : (q11EdgeS005G012082P03AtanDown ^ 2) = N3.frac (2782495037062412928369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082P03AtanDown ^ 2)) = N3.frac (-2782495037062412928369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2782495037062412928369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082P03AtanH3 = N3.frac (16047792771348064117179351393100374434317525992231) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3d32f47c2d76a3b2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G012082P03AtanH4 = N3.frac (13273141560427359205412615) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_03cced8e17e0320a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2782495037062412928369 : Int) * (13273141560427359205412615 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-4103605613123997580168823825534111699675997215 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G012082P03AtanDown ^ 2)) * q11EdgeS005G012082P03AtanH4) = N3.frac (-4103605613123997580168823825534111699675997215) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-4103605613123997580168823825534111699675997215 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16047792771348064117179351393100374434317525992231 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G012082P03AtanDown ^ 2)) * q11EdgeS005G012082P03AtanH4)) = N3.frac (16047792771348064117179351393100374434317525992231) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16047792771348064117179351393100374434317525992231 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16047792771348064117179351393100374434317525992231 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G012082P03AtanDown ^ 2)) * q11EdgeS005G012082P03AtanH4)) = q11EdgeS005G012082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G012082P03AtanDown ^ 2) 3 2 q11EdgeS005G012082P03AtanH4 q11EdgeS005G012082P03AtanH3 q11EdgeS005G012082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1c0a73e26c8dcf36 : q11EdgeS005G012082P03AtanH2 = N3.frac (135823959469225183108182267385147259908780491796493172791850170454264216557) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G012082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P03AtanH2_exact : hsum (-q11EdgeS005G012082P03AtanDown ^ 2) 2 4 = q11EdgeS005G012082P03AtanH2 := by
  have hBridge1 : q11EdgeS005G012082P03AtanDown = N3.frac (-52749360537) (1099511627776) := by simp only [q11EdgeS005G012082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-52749360537 : Int) * (-52749360537 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2782495037062412928369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G012082P03AtanDown * q11EdgeS005G012082P03AtanDown) = N3.frac (2782495037062412928369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P03AtanDown ^ 2) = (q11EdgeS005G012082P03AtanDown * q11EdgeS005G012082P03AtanDown) := pow_two q11EdgeS005G012082P03AtanDown
  have hBridge8 : (q11EdgeS005G012082P03AtanDown ^ 2) = N3.frac (2782495037062412928369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082P03AtanDown ^ 2)) = N3.frac (-2782495037062412928369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2782495037062412928369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082P03AtanH2 = N3.frac (135823959469225183108182267385147259908780491796493172791850170454264216557) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1c0a73e26c8dcf36
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G012082P03AtanH3 = N3.frac (16047792771348064117179351393100374434317525992231) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3d32f47c2d76a3b2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-2782495037062412928369 : Int) * (16047792771348064117179351393100374434317525992231 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-44652903742082053946328034411493161987153652585897396702701409053501239 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G012082P03AtanDown ^ 2)) * q11EdgeS005G012082P03AtanH3) = N3.frac (-44652903742082053946328034411493161987153652585897396702701409053501239) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-44652903742082053946328034411493161987153652585897396702701409053501239 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135823959469225183108182267385147259908780491796493172791850170454264216557 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G012082P03AtanDown ^ 2)) * q11EdgeS005G012082P03AtanH3)) = N3.frac (135823959469225183108182267385147259908780491796493172791850170454264216557) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135823959469225183108182267385147259908780491796493172791850170454264216557 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135823959469225183108182267385147259908780491796493172791850170454264216557 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G012082P03AtanDown ^ 2)) * q11EdgeS005G012082P03AtanH3)) = q11EdgeS005G012082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G012082P03AtanDown ^ 2) 2 3 q11EdgeS005G012082P03AtanH3 q11EdgeS005G012082P03AtanH2 q11EdgeS005G012082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d99461a0d6629818 : q11EdgeS005G012082P03AtanH1 = N3.frac (821221220350138525530222116564166040801513933131271222000791982049988245918070347277797687636165161) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G012082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P03AtanH1_exact : hsum (-q11EdgeS005G012082P03AtanDown ^ 2) 1 5 = q11EdgeS005G012082P03AtanH1 := by
  have hBridge1 : q11EdgeS005G012082P03AtanDown = N3.frac (-52749360537) (1099511627776) := by simp only [q11EdgeS005G012082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-52749360537 : Int) * (-52749360537 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2782495037062412928369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G012082P03AtanDown * q11EdgeS005G012082P03AtanDown) = N3.frac (2782495037062412928369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P03AtanDown ^ 2) = (q11EdgeS005G012082P03AtanDown * q11EdgeS005G012082P03AtanDown) := pow_two q11EdgeS005G012082P03AtanDown
  have hBridge8 : (q11EdgeS005G012082P03AtanDown ^ 2) = N3.frac (2782495037062412928369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082P03AtanDown ^ 2)) = N3.frac (-2782495037062412928369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2782495037062412928369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082P03AtanH1 = N3.frac (821221220350138525530222116564166040801513933131271222000791982049988245918070347277797687636165161) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d99461a0d6629818
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G012082P03AtanH2 = N3.frac (135823959469225183108182267385147259908780491796493172791850170454264216557) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1c0a73e26c8dcf36
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2782495037062412928369 : Int) * (135823959469225183108182267385147259908780491796493172791850170454264216557 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-377929493137285397287080103703841106842435992013364809606345653855449502492088160347571944805533 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G012082P03AtanDown ^ 2)) * q11EdgeS005G012082P03AtanH2) = N3.frac (-377929493137285397287080103703841106842435992013364809606345653855449502492088160347571944805533) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-377929493137285397287080103703841106842435992013364809606345653855449502492088160347571944805533 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (821221220350138525530222116564166040801513933131271222000791982049988245918070347277797687636165161 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G012082P03AtanDown ^ 2)) * q11EdgeS005G012082P03AtanH2)) = N3.frac (821221220350138525530222116564166040801513933131271222000791982049988245918070347277797687636165161) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (821221220350138525530222116564166040801513933131271222000791982049988245918070347277797687636165161 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (821221220350138525530222116564166040801513933131271222000791982049988245918070347277797687636165161 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G012082P03AtanDown ^ 2)) * q11EdgeS005G012082P03AtanH2)) = q11EdgeS005G012082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G012082P03AtanDown ^ 2) 1 4 q11EdgeS005G012082P03AtanH2 q11EdgeS005G012082P03AtanH1 q11EdgeS005G012082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7354e2d67c122a84 : q11EdgeS005G012082P03AtanH0 = N3.frac (993404521740141607460611828956579380773176753277744092684746050139223957174146419365717756010398045781683615952798669498957) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G012082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P03AtanH0_exact : hsum (-q11EdgeS005G012082P03AtanDown ^ 2) 0 6 = q11EdgeS005G012082P03AtanH0 := by
  have hBridge1 : q11EdgeS005G012082P03AtanDown = N3.frac (-52749360537) (1099511627776) := by simp only [q11EdgeS005G012082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-52749360537 : Int) * (-52749360537 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2782495037062412928369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G012082P03AtanDown * q11EdgeS005G012082P03AtanDown) = N3.frac (2782495037062412928369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P03AtanDown ^ 2) = (q11EdgeS005G012082P03AtanDown * q11EdgeS005G012082P03AtanDown) := pow_two q11EdgeS005G012082P03AtanDown
  have hBridge8 : (q11EdgeS005G012082P03AtanDown ^ 2) = N3.frac (2782495037062412928369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082P03AtanDown ^ 2)) = N3.frac (-2782495037062412928369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2782495037062412928369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082P03AtanH0 = N3.frac (993404521740141607460611828956579380773176753277744092684746050139223957174146419365717756010398045781683615952798669498957) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7354e2d67c122a84
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G012082P03AtanH1 = N3.frac (821221220350138525530222116564166040801513933131271222000791982049988245918070347277797687636165161) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d99461a0d6629818
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2782495037062412928369 : Int) * (821221220350138525530222116564166040801513933131271222000791982049988245918070347277797687636165161 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-761681323318199556917052264580190843759976961506959755057802128925377302337440566695705002455019321139105256709115450803 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G012082P03AtanDown ^ 2)) * q11EdgeS005G012082P03AtanH1) = N3.frac (-761681323318199556917052264580190843759976961506959755057802128925377302337440566695705002455019321139105256709115450803) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-761681323318199556917052264580190843759976961506959755057802128925377302337440566695705002455019321139105256709115450803 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993404521740141607460611828956579380773176753277744092684746050139223957174146419365717756010398045781683615952798669498957 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G012082P03AtanDown ^ 2)) * q11EdgeS005G012082P03AtanH1)) = N3.frac (993404521740141607460611828956579380773176753277744092684746050139223957174146419365717756010398045781683615952798669498957) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993404521740141607460611828956579380773176753277744092684746050139223957174146419365717756010398045781683615952798669498957 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993404521740141607460611828956579380773176753277744092684746050139223957174146419365717756010398045781683615952798669498957 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G012082P03AtanDown ^ 2)) * q11EdgeS005G012082P03AtanH1)) = q11EdgeS005G012082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G012082P03AtanDown ^ 2) 0 5 q11EdgeS005G012082P03AtanH1 q11EdgeS005G012082P03AtanH0 q11EdgeS005G012082P03AtanH1_exact hBridge33
theorem q11EdgeS005G012082P03AtanP0_exact : (q11EdgeS005G012082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G012082P03AtanP0 := by
  have hBridge1 : q11EdgeS005G012082P03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G012082P03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G012082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7039e42ea8bf8162 : q11EdgeS005G012082P03AtanP1 = N3.frac (2782495037062412928369) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G012082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P03AtanP1_exact : (q11EdgeS005G012082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G012082P03AtanP1 := by
  have hBridge1 : q11EdgeS005G012082P03AtanP1 = N3.frac (2782495037062412928369) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7039e42ea8bf8162
  have hBridge2 : q11EdgeS005G012082P03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G012082P03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082P03AtanDown = N3.frac (-52749360537) (1099511627776) := by simp only [q11EdgeS005G012082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-52749360537 : Int) * (-52749360537 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2782495037062412928369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G012082P03AtanDown * q11EdgeS005G012082P03AtanDown) = N3.frac (2782495037062412928369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P03AtanDown ^ 2) = (q11EdgeS005G012082P03AtanDown * q11EdgeS005G012082P03AtanDown) := pow_two q11EdgeS005G012082P03AtanDown
  have hBridge10 : (q11EdgeS005G012082P03AtanDown ^ 2) = N3.frac (2782495037062412928369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2782495037062412928369 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2782495037062412928369 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G012082P03AtanP0 * (q11EdgeS005G012082P03AtanDown ^ 2)) = N3.frac (2782495037062412928369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2782495037062412928369 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2782495037062412928369 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G012082P03AtanP0 * (q11EdgeS005G012082P03AtanDown ^ 2)) = q11EdgeS005G012082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P03AtanDown ^ 2) 0 q11EdgeS005G012082P03AtanP0 q11EdgeS005G012082P03AtanP1 q11EdgeS005G012082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_dac3c74a5d3e384b : q11EdgeS005G012082P03AtanP2 = N3.frac (7742278631276958695866653382933593925000161) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G012082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P03AtanP2_exact : (q11EdgeS005G012082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G012082P03AtanP2 := by
  have hBridge1 : q11EdgeS005G012082P03AtanP2 = N3.frac (7742278631276958695866653382933593925000161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_dac3c74a5d3e384b
  have hBridge2 : q11EdgeS005G012082P03AtanP1 = N3.frac (2782495037062412928369) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7039e42ea8bf8162
  have hBridge3 : q11EdgeS005G012082P03AtanDown = N3.frac (-52749360537) (1099511627776) := by simp only [q11EdgeS005G012082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-52749360537 : Int) * (-52749360537 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2782495037062412928369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G012082P03AtanDown * q11EdgeS005G012082P03AtanDown) = N3.frac (2782495037062412928369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P03AtanDown ^ 2) = (q11EdgeS005G012082P03AtanDown * q11EdgeS005G012082P03AtanDown) := pow_two q11EdgeS005G012082P03AtanDown
  have hBridge10 : (q11EdgeS005G012082P03AtanDown ^ 2) = N3.frac (2782495037062412928369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2782495037062412928369 : Int) * (2782495037062412928369 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (7742278631276958695866653382933593925000161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G012082P03AtanP1 * (q11EdgeS005G012082P03AtanDown ^ 2)) = N3.frac (7742278631276958695866653382933593925000161) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7742278631276958695866653382933593925000161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (7742278631276958695866653382933593925000161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G012082P03AtanP1 * (q11EdgeS005G012082P03AtanDown ^ 2)) = q11EdgeS005G012082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P03AtanDown ^ 2) 1 q11EdgeS005G012082P03AtanP1 q11EdgeS005G012082P03AtanP2 q11EdgeS005G012082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_baed3cce8cc85cf0 : q11EdgeS005G012082P03AtanP3 = N3.frac (21542851867082508825329683637897282690851084131425725606806467409) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G012082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P03AtanP3_exact : (q11EdgeS005G012082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G012082P03AtanP3 := by
  have hBridge1 : q11EdgeS005G012082P03AtanP3 = N3.frac (21542851867082508825329683637897282690851084131425725606806467409) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_baed3cce8cc85cf0
  have hBridge2 : q11EdgeS005G012082P03AtanP2 = N3.frac (7742278631276958695866653382933593925000161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_dac3c74a5d3e384b
  have hBridge3 : q11EdgeS005G012082P03AtanDown = N3.frac (-52749360537) (1099511627776) := by simp only [q11EdgeS005G012082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-52749360537 : Int) * (-52749360537 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2782495037062412928369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G012082P03AtanDown * q11EdgeS005G012082P03AtanDown) = N3.frac (2782495037062412928369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P03AtanDown ^ 2) = (q11EdgeS005G012082P03AtanDown * q11EdgeS005G012082P03AtanDown) := pow_two q11EdgeS005G012082P03AtanDown
  have hBridge10 : (q11EdgeS005G012082P03AtanDown ^ 2) = N3.frac (2782495037062412928369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7742278631276958695866653382933593925000161 : Int) * (2782495037062412928369 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (21542851867082508825329683637897282690851084131425725606806467409 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G012082P03AtanP2 * (q11EdgeS005G012082P03AtanDown ^ 2)) = N3.frac (21542851867082508825329683637897282690851084131425725606806467409) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21542851867082508825329683637897282690851084131425725606806467409 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (21542851867082508825329683637897282690851084131425725606806467409 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G012082P03AtanP2 * (q11EdgeS005G012082P03AtanDown ^ 2)) = q11EdgeS005G012082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P03AtanDown ^ 2) 2 q11EdgeS005G012082P03AtanP2 q11EdgeS005G012082P03AtanP3 q11EdgeS005G012082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a8c720aadac5bfe8 : q11EdgeS005G012082P03AtanP4 = N3.frac (59942878404327816946432743143557406080780661340125369520603475379186210242243850025921) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G012082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P03AtanP4_exact : (q11EdgeS005G012082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G012082P03AtanP4 := by
  have hBridge1 : q11EdgeS005G012082P03AtanP4 = N3.frac (59942878404327816946432743143557406080780661340125369520603475379186210242243850025921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a8c720aadac5bfe8
  have hBridge2 : q11EdgeS005G012082P03AtanP3 = N3.frac (21542851867082508825329683637897282690851084131425725606806467409) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_baed3cce8cc85cf0
  have hBridge3 : q11EdgeS005G012082P03AtanDown = N3.frac (-52749360537) (1099511627776) := by simp only [q11EdgeS005G012082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-52749360537 : Int) * (-52749360537 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2782495037062412928369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G012082P03AtanDown * q11EdgeS005G012082P03AtanDown) = N3.frac (2782495037062412928369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P03AtanDown ^ 2) = (q11EdgeS005G012082P03AtanDown * q11EdgeS005G012082P03AtanDown) := pow_two q11EdgeS005G012082P03AtanDown
  have hBridge10 : (q11EdgeS005G012082P03AtanDown ^ 2) = N3.frac (2782495037062412928369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21542851867082508825329683637897282690851084131425725606806467409 : Int) * (2782495037062412928369 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (59942878404327816946432743143557406080780661340125369520603475379186210242243850025921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G012082P03AtanP3 * (q11EdgeS005G012082P03AtanDown ^ 2)) = N3.frac (59942878404327816946432743143557406080780661340125369520603475379186210242243850025921) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (59942878404327816946432743143557406080780661340125369520603475379186210242243850025921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (59942878404327816946432743143557406080780661340125369520603475379186210242243850025921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G012082P03AtanP3 * (q11EdgeS005G012082P03AtanDown ^ 2)) = q11EdgeS005G012082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P03AtanDown ^ 2) 3 q11EdgeS005G012082P03AtanP3 q11EdgeS005G012082P03AtanP4 q11EdgeS005G012082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ed41324595f16bd1 : q11EdgeS005G012082P03AtanP5 = N3.frac (166790761667277840550574591709916112052260835534035818092691931720906403676375684494259243403575586166252849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G012082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P03AtanP5_exact : (q11EdgeS005G012082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G012082P03AtanP5 := by
  have hBridge1 : q11EdgeS005G012082P03AtanP5 = N3.frac (166790761667277840550574591709916112052260835534035818092691931720906403676375684494259243403575586166252849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ed41324595f16bd1
  have hBridge2 : q11EdgeS005G012082P03AtanP4 = N3.frac (59942878404327816946432743143557406080780661340125369520603475379186210242243850025921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a8c720aadac5bfe8
  have hBridge3 : q11EdgeS005G012082P03AtanDown = N3.frac (-52749360537) (1099511627776) := by simp only [q11EdgeS005G012082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-52749360537 : Int) * (-52749360537 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2782495037062412928369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G012082P03AtanDown * q11EdgeS005G012082P03AtanDown) = N3.frac (2782495037062412928369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P03AtanDown ^ 2) = (q11EdgeS005G012082P03AtanDown * q11EdgeS005G012082P03AtanDown) := pow_two q11EdgeS005G012082P03AtanDown
  have hBridge10 : (q11EdgeS005G012082P03AtanDown ^ 2) = N3.frac (2782495037062412928369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (59942878404327816946432743143557406080780661340125369520603475379186210242243850025921 : Int) * (2782495037062412928369 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (166790761667277840550574591709916112052260835534035818092691931720906403676375684494259243403575586166252849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G012082P03AtanP4 * (q11EdgeS005G012082P03AtanDown ^ 2)) = N3.frac (166790761667277840550574591709916112052260835534035818092691931720906403676375684494259243403575586166252849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (166790761667277840550574591709916112052260835534035818092691931720906403676375684494259243403575586166252849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (166790761667277840550574591709916112052260835534035818092691931720906403676375684494259243403575586166252849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G012082P03AtanP4 * (q11EdgeS005G012082P03AtanDown ^ 2)) = q11EdgeS005G012082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P03AtanDown ^ 2) 4 q11EdgeS005G012082P03AtanP4 q11EdgeS005G012082P03AtanP5 q11EdgeS005G012082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ad15856a35f6ae5b : q11EdgeS005G012082P03AtanP6 = N3.frac (464094466567060336492601911804646940985934075031444641535839973359464433107915066525161233615697602712227908047481939389779173281) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G012082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P03AtanP6_exact : (q11EdgeS005G012082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G012082P03AtanP6 := by
  have hBridge1 : q11EdgeS005G012082P03AtanP6 = N3.frac (464094466567060336492601911804646940985934075031444641535839973359464433107915066525161233615697602712227908047481939389779173281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ad15856a35f6ae5b
  have hBridge2 : q11EdgeS005G012082P03AtanP5 = N3.frac (166790761667277840550574591709916112052260835534035818092691931720906403676375684494259243403575586166252849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ed41324595f16bd1
  have hBridge3 : q11EdgeS005G012082P03AtanDown = N3.frac (-52749360537) (1099511627776) := by simp only [q11EdgeS005G012082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-52749360537 : Int) * (-52749360537 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2782495037062412928369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G012082P03AtanDown * q11EdgeS005G012082P03AtanDown) = N3.frac (2782495037062412928369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P03AtanDown ^ 2) = (q11EdgeS005G012082P03AtanDown * q11EdgeS005G012082P03AtanDown) := pow_two q11EdgeS005G012082P03AtanDown
  have hBridge10 : (q11EdgeS005G012082P03AtanDown ^ 2) = N3.frac (2782495037062412928369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (166790761667277840550574591709916112052260835534035818092691931720906403676375684494259243403575586166252849 : Int) * (2782495037062412928369 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (464094466567060336492601911804646940985934075031444641535839973359464433107915066525161233615697602712227908047481939389779173281 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G012082P03AtanP5 * (q11EdgeS005G012082P03AtanDown ^ 2)) = N3.frac (464094466567060336492601911804646940985934075031444641535839973359464433107915066525161233615697602712227908047481939389779173281) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (464094466567060336492601911804646940985934075031444641535839973359464433107915066525161233615697602712227908047481939389779173281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (464094466567060336492601911804646940985934075031444641535839973359464433107915066525161233615697602712227908047481939389779173281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G012082P03AtanP5 * (q11EdgeS005G012082P03AtanDown ^ 2)) = q11EdgeS005G012082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P03AtanDown ^ 2) 5 q11EdgeS005G012082P03AtanP5 q11EdgeS005G012082P03AtanP6 q11EdgeS005G012082P03AtanP5_exact hBridge19
def q11EdgeS005G012082P03AtanSeries : QI := ⟨((-823543108064525179167040050114738069455196077305583353718506390407854364706725399616991239228254969209966745718249860359355817455862362202495977731102890654137 : Rat) / (5005 * 2 ^ 520)), ((-823543108048900808822580027063803224351868145116237312427345157246396367709124329420552660206499757331380303984004876428990962623641072466289734018929925162567 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS005G012082P03AtanShifted : QI := ⟨((322817191873270767288379933143858043695887663698145960399593118550914099643615115610390985554860536520089334461466790026612399130712855577656083568102221717542507825471458711 : Rat) / (477313995361328125 * 2 ^ 520)), ((322817191874760823362409696874850222300663316172429981237719754754553629880013846823928413710250368103060893293230588165996308629951408761276730928151617020682378756295455337 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS005G012082P03AtanPositive : QI := ⟨((322817191873270767288379933143858043695887663698145960399593118550914099643615115610390985554860536520089334461466790026612399130712855577656083568102221717542507825471458711 : Rat) / (477313995361328125 * 2 ^ 520)), ((322817191874760823362409696874850222300663316172429981237719754754553629880013846823928413710250368103060893293230588165996308629951408761276730928151617020682378756295455337 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS005G012082P03AtanValue : QI := ⟨((216647942097 : Rat) / 1099511627776), ((216647942099 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_36add3f446b5903f : q11EdgeS005G012082P03AtanSeries.lo = N3.frac (-823543108064525179167040050114738069455196077305583353718506390407854364706725399616991239228254969209966745718249860359355817455862362202495977731102890654137) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G012082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_42a6d5ae4eda95a8 : q11EdgeS005G012082P03AtanSeries.hi = N3.frac (-823543108048900808822580027063803224351868145116237312427345157246396367709124329420552660206499757331380303984004876428990962623641072466289734018929925162567) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G012082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P03AtanSeries_exact : atser q11EdgeS005G012082P03AtanRatio = q11EdgeS005G012082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G012082P03AtanRatio q11EdgeS005G012082P03AtanDown q11EdgeS005G012082P03AtanUp q11EdgeS005G012082P03AtanH0 q11EdgeS005G012082P03AtanP6 q11EdgeS005G012082P03AtanSeries
    q11EdgeS005G012082P03AtanDown_exact q11EdgeS005G012082P03AtanUp_exact q11EdgeS005G012082P03AtanH0_exact q11EdgeS005G012082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G012082P03AtanDown = N3.frac (-52749360537) (1099511627776) := by simp only [q11EdgeS005G012082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G012082P03AtanUp = N3.frac (-6593670067) (137438953472) := by simp only [q11EdgeS005G012082P03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G012082P03AtanH0 = N3.frac (993404521740141607460611828956579380773176753277744092684746050139223957174146419365717756010398045781683615952798669498957) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7354e2d67c122a84
  have hBridge7 : q11EdgeS005G012082P03AtanP6 = N3.frac (464094466567060336492601911804646940985934075031444641535839973359464433107915066525161233615697602712227908047481939389779173281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ad15856a35f6ae5b
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-52749360537 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G012082P03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-52749360537 : Int) * (993404521740141607460611828956579380773176753277744092684746050139223957174146419365717756010398045781683615952798669498957 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (-52401453276356784277374542392237582274664506377474819643049613679080603562366897170349844769575085237818261048760021791574387938459909 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G012082P03AtanDown * q11EdgeS005G012082P03AtanH0) = N3.frac (-52401453276356784277374542392237582274664506377474819643049613679080603562366897170349844769575085237818261048760021791574387938459909) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G012082P03AtanDown) = N3.frac (52749360537) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-52749360537) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (52749360537 : Int) * (464094466567060336492601911804646940985934075031444641535839973359464433107915066525161233615697602712227908047481939389779173281 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (24480686340172558377880796278998797802061198769547283008330748161874864483237731272510069694050116948233898980109908535867443384213266211897 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G012082P03AtanDown) * q11EdgeS005G012082P03AtanP6) = N3.frac (24480686340172558377880796278998797802061198769547283008330748161874864483237731272510069694050116948233898980109908535867443384213266211897) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (24480686340172558377880796278998797802061198769547283008330748161874864483237731272510069694050116948233898980109908535867443384213266211897 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (24480686340172558377880796278998797802061198769547283008330748161874864483237731272510069694050116948233898980109908535867443384213266211897 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G012082P03AtanDown) * q11EdgeS005G012082P03AtanP6) / (13 : Rat)) = N3.frac (24480686340172558377880796278998797802061198769547283008330748161874864483237731272510069694050116948233898980109908535867443384213266211897) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-52401453276356784277374542392237582274664506377474819643049613679080603562366897170349844769575085237818261048760021791574387938459909 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (24480686340172558377880796278998797802061198769547283008330748161874864483237731272510069694050116948233898980109908535867443384213266211897 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-823543108064525179167040050114738069455196077305583353718506390407854364706725399616991239228254969209966745718249860359355817455862362202495977731102890654137 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G012082P03AtanDown * q11EdgeS005G012082P03AtanH0) - (((-q11EdgeS005G012082P03AtanDown) * q11EdgeS005G012082P03AtanP6) / (13 : Rat))) = N3.frac (-823543108064525179167040050114738069455196077305583353718506390407854364706725399616991239228254969209966745718249860359355817455862362202495977731102890654137) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-52401453276356784277374542392237582274664506377474819643049613679080603562366897170349844769575085237818261048760021791574387938459909 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (24480686340172558377880796278998797802061198769547283008330748161874864483237731272510069694050116948233898980109908535867443384213266211897 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-823543108064525160316911568181868118486982942476509046131383337856446448292049314973345587135201889377213081299659810219253602771232789584564571886887907493447 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G012082P03AtanDown * q11EdgeS005G012082P03AtanH0) + (((-q11EdgeS005G012082P03AtanDown) * q11EdgeS005G012082P03AtanP6) / (13 : Rat))) = N3.frac (-823543108064525160316911568181868118486982942476509046131383337856446448292049314973345587135201889377213081299659810219253602771232789584564571886887907493447) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-6593670067 : Int) * 1099511627776 - (-52749360537 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G012082P03AtanUp - q11EdgeS005G012082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-823543108064525160316911568181868118486982942476509046131383337856446448292049314973345587135201889377213081299659810219253602771232789584564571886887907493447 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-823543108048900808822580027063803224351868145116237312427345157246396367709124329420552660206499757331380303984004876428990962623641072466289734018929925162567 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G012082P03AtanDown * q11EdgeS005G012082P03AtanH0) + (((-q11EdgeS005G012082P03AtanDown) * q11EdgeS005G012082P03AtanP6) / (13 : Rat))) + (q11EdgeS005G012082P03AtanUp - q11EdgeS005G012082P03AtanDown)) = N3.frac (-823543108048900808822580027063803224351868145116237312427345157246396367709124329420552660206499757331380303984004876428990962623641072466289734018929925162567) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G012082P03AtanSeries.lo = N3.frac (-823543108064525179167040050114738069455196077305583353718506390407854364706725399616991239228254969209966745718249860359355817455862362202495977731102890654137) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_36add3f446b5903f
  have hBridge53 : q11EdgeS005G012082P03AtanSeries.hi = N3.frac (-823543108048900808822580027063803224351868145116237312427345157246396367709124329420552660206499757331380303984004876428990962623641072466289734018929925162567) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_42a6d5ae4eda95a8
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-823543108064525179167040050114738069455196077305583353718506390407854364706725399616991239228254969209966745718249860359355817455862362202495977731102890654137 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-823543108064525179167040050114738069455196077305583353718506390407854364706725399616991239228254969209966745718249860359355817455862362202495977731102890654137 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G012082P03AtanDown * q11EdgeS005G012082P03AtanH0) - (((-q11EdgeS005G012082P03AtanDown) * q11EdgeS005G012082P03AtanP6) / (13 : Rat))) = q11EdgeS005G012082P03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-823543108048900808822580027063803224351868145116237312427345157246396367709124329420552660206499757331380303984004876428990962623641072466289734018929925162567 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-823543108048900808822580027063803224351868145116237312427345157246396367709124329420552660206499757331380303984004876428990962623641072466289734018929925162567 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G012082P03AtanDown * q11EdgeS005G012082P03AtanH0) + (((-q11EdgeS005G012082P03AtanDown) * q11EdgeS005G012082P03AtanP6) / (13 : Rat))) + (q11EdgeS005G012082P03AtanUp - q11EdgeS005G012082P03AtanDown)) = q11EdgeS005G012082P03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_7f9422c1d5a60bce : q11EdgeS005G012082P03AtanShifted.lo = N3.frac (322817191873270767288379933143858043695887663698145960399593118550914099643615115610390985554860536520089334461466790026612399130712855577656083568102221717542507825471458711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G012082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ca6d7bdee2dbd6ac : q11EdgeS005G012082P03AtanShifted.hi = N3.frac (322817191874760823362409696874850222300663316172429981237719754754553629880013846823928413710250368103060893293230588165996308629951408761276730928151617020682378756295455337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G012082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P03AtanShifted_exact : atanS q11EdgeS005G012082P03AtanReduced = q11EdgeS005G012082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G012082P03AtanReduced q11EdgeS005G012082P03AtanRatio q11EdgeS005G012082P03AtanIndex q11EdgeS005G012082P03AtanSeries q11EdgeS005G012082P03AtanShifted
    q11EdgeS005G012082P03AtanIndex_exact q11EdgeS005G012082P03AtanRatio_exact q11EdgeS005G012082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G012082P03AtanSeries.lo = N3.frac (-823543108064525179167040050114738069455196077305583353718506390407854364706725399616991239228254969209966745718249860359355817455862362202495977731102890654137) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_36add3f446b5903f
  have hBridge9 : q11EdgeS005G012082P03AtanSeries.hi = N3.frac (-823543108048900808822580027063803224351868145116237312427345157246396367709124329420552660206499757331380303984004876428990962623641072466289734018929925162567) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_42a6d5ae4eda95a8
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-823543108064525179167040050114738069455196077305583353718506390407854364706725399616991239228254969209966745718249860359355817455862362202495977731102890654137 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (322817191873270767288379933143858043695887663698145960399593118550914099643615115610390985554860536520089334461466790026612399130712855577656083568102221717542507825471458711 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G012082P03AtanSeries.lo) = N3.frac (322817191873270767288379933143858043695887663698145960399593118550914099643615115610390985554860536520089334461466790026612399130712855577656083568102221717542507825471458711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-823543108048900808822580027063803224351868145116237312427345157246396367709124329420552660206499757331380303984004876428990962623641072466289734018929925162567 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (322817191874760823362409696874850222300663316172429981237719754754553629880013846823928413710250368103060893293230588165996308629951408761276730928151617020682378756295455337 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G012082P03AtanSeries.hi) = N3.frac (322817191874760823362409696874850222300663316172429981237719754754553629880013846823928413710250368103060893293230588165996308629951408761276730928151617020682378756295455337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G012082P03AtanShifted.lo = N3.frac (322817191873270767288379933143858043695887663698145960399593118550914099643615115610390985554860536520089334461466790026612399130712855577656083568102221717542507825471458711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7f9422c1d5a60bce
  have hBridge21 : q11EdgeS005G012082P03AtanShifted.hi = N3.frac (322817191874760823362409696874850222300663316172429981237719754754553629880013846823928413710250368103060893293230588165996308629951408761276730928151617020682378756295455337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ca6d7bdee2dbd6ac
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (322817191873270767288379933143858043695887663698145960399593118550914099643615115610390985554860536520089334461466790026612399130712855577656083568102221717542507825471458711 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (322817191873270767288379933143858043695887663698145960399593118550914099643615115610390985554860536520089334461466790026612399130712855577656083568102221717542507825471458711 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G012082P03AtanSeries.lo) = q11EdgeS005G012082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (322817191874760823362409696874850222300663316172429981237719754754553629880013846823928413710250368103060893293230588165996308629951408761276730928151617020682378756295455337 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (322817191874760823362409696874850222300663316172429981237719754754553629880013846823928413710250368103060893293230588165996308629951408761276730928151617020682378756295455337 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G012082P03AtanSeries.hi) = q11EdgeS005G012082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G012082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_38b71d0f600f57fe : q11EdgeS005G012082P03AtanPositive.lo = N3.frac (322817191873270767288379933143858043695887663698145960399593118550914099643615115610390985554860536520089334461466790026612399130712855577656083568102221717542507825471458711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G012082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4eb02b6dbdb78c18 : q11EdgeS005G012082P03AtanPositive.hi = N3.frac (322817191874760823362409696874850222300663316172429981237719754754553629880013846823928413710250368103060893293230588165996308629951408761276730928151617020682378756295455337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G012082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P03AtanPositive_exact : atanP q11EdgeS005G012082P03AtanMagnitude = q11EdgeS005G012082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G012082P03AtanMagnitude q11EdgeS005G012082P03AtanReduced q11EdgeS005G012082P03AtanShifted q11EdgeS005G012082P03AtanPositive
    q11EdgeS005G012082P03AtanReduced_exact q11EdgeS005G012082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G012082P03AtanMagnitude = N3.frac (44624639637447445359) (223536286853125000000) := by simp only [q11EdgeS005G012082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (223536286853125000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (44624639637447445359 : Int) * 1 ≤ (1 : Int) * 223536286853125000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G012082P03AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G012082P03AtanShifted.lo = N3.frac (322817191873270767288379933143858043695887663698145960399593118550914099643615115610390985554860536520089334461466790026612399130712855577656083568102221717542507825471458711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7f9422c1d5a60bce
  have hBridge10 : q11EdgeS005G012082P03AtanShifted.hi = N3.frac (322817191874760823362409696874850222300663316172429981237719754754553629880013846823928413710250368103060893293230588165996308629951408761276730928151617020682378756295455337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ca6d7bdee2dbd6ac
  have hBridge11 : q11EdgeS005G012082P03AtanPositive.lo = N3.frac (322817191873270767288379933143858043695887663698145960399593118550914099643615115610390985554860536520089334461466790026612399130712855577656083568102221717542507825471458711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_38b71d0f600f57fe
  have hBridge12 : q11EdgeS005G012082P03AtanPositive.hi = N3.frac (322817191874760823362409696874850222300663316172429981237719754754553629880013846823928413710250368103060893293230588165996308629951408761276730928151617020682378756295455337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4eb02b6dbdb78c18
  have hInt13 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt14 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt15 : (322817191873270767288379933143858043695887663698145960399593118550914099643615115610390985554860536520089334461466790026612399130712855577656083568102221717542507825471458711 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (322817191873270767288379933143858043695887663698145960399593118550914099643615115610390985554860536520089334461466790026612399130712855577656083568102221717542507825471458711 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G012082P03AtanShifted.lo = q11EdgeS005G012082P03AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt19 : (322817191874760823362409696874850222300663316172429981237719754754553629880013846823928413710250368103060893293230588165996308629951408761276730928151617020682378756295455337 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (322817191874760823362409696874850222300663316172429981237719754754553629880013846823928413710250368103060893293230588165996308629951408761276730928151617020682378756295455337 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G012082P03AtanShifted.hi = q11EdgeS005G012082P03AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G012082P03AtanValue_exact : atanI q11EdgeS005G012082P03AtanArgument = q11EdgeS005G012082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G012082P03AtanArgument q11EdgeS005G012082P03AtanMagnitude q11EdgeS005G012082P03AtanPositive q11EdgeS005G012082P03AtanValue
    q11EdgeS005G012082P03AtanMagnitude_exact q11EdgeS005G012082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G012082P03AtanArgument = N3.frac (44624639637447445359) (223536286853125000000) := by simp only [q11EdgeS005G012082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (223536286853125000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 223536286853125000000 ≤ (44624639637447445359 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G012082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G012082P03AtanPositive.lo = N3.frac (322817191873270767288379933143858043695887663698145960399593118550914099643615115610390985554860536520089334461466790026612399130712855577656083568102221717542507825471458711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_38b71d0f600f57fe
  have hBridge10 : q11EdgeS005G012082P03AtanPositive.hi = N3.frac (322817191874760823362409696874850222300663316172429981237719754754553629880013846823928413710250368103060893293230588165996308629951408761276730928151617020682378756295455337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4eb02b6dbdb78c18
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (216647942097 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (322817191873270767288379933143858043695887663698145960399593118550914099643615115610390985554860536520089334461466790026612399130712855577656083568102221717542507825471458711 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1043599136863545457613776597397223956933917837757465952436014551451835016906206595326329948123876797708323056166199998236889716101130977083309932316304537657341681960784756736 rfl
  have hInt13 : (322817191873270767288379933143858043695887663698145960399593118550914099643615115610390985554860536520089334461466790026612399130712855577656083568102221717542507825471458711 : Int) * 1099511627776 < ((216647942097 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 594732862388473548327824845864989418750511506287087974700372778280279948194333019392746733085238232945695729239643817303223520800084662139880995742178150342658318039215243263 rfl
  have hBridge14 : (rdn q11EdgeS005G012082P03AtanPositive.lo) = N3.frac (216647942097) 1099511627776 := root129_rdn_cert (216647942097 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((216647942099 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (322817191874760823362409696874850222300663316172429981237719754754553629880013846823928413710250368103060893293230588165996308629951408761276730928151617020682378756295455337 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1043601117045507931408072431396408800541994225587833599986700127482459092583304458840580058546315221279066896142638649987227122657800337990906785777630300614178505175976640511 rfl
  have hInt17 : (322817191874760823362409696874850222300663316172429981237719754754553629880013846823928413710250368103060893293230588165996308629951408761276730928151617020682378756295455337 : Int) * 1099511627776 ≤ (216647942099 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 594730882206511074533529011865804575142435118456720327149687202249655872517235155878496622662799809374951889263205165552886114243415301232284142280852387385821494824023359488 rfl
  have hBridge18 : (rup q11EdgeS005G012082P03AtanPositive.hi) = N3.frac (216647942099) 1099511627776 := root129_rup_cert (216647942099 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G012082P03AtanValue.lo = N3.frac (216647942097) (1099511627776) := by simp only [q11EdgeS005G012082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G012082P03AtanValue.hi = N3.frac (216647942099) (1099511627776) := by simp only [q11EdgeS005G012082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (216647942097 : Int) * 1099511627776 = (216647942097 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G012082P03AtanPositive.lo) = q11EdgeS005G012082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (216647942099 : Int) * 1099511627776 = (216647942099 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G012082P03AtanPositive.hi) = q11EdgeS005G012082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G012082P03 : EV := ⟨⟨((28781231867 : Rat) / 1099511627776), ((112426687 : Rat) / 4294967296)⟩, ⟨((286633983403 : Rat) / 2199023255552), ((286633983417 : Rat) / 2199023255552)⟩, ⟨((216647942097 : Rat) / 1099511627776), ((216647942099 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G012082P03AtU_exact : edge q11EdgeS005G012082P03U q11EdgeS005G012082Y = q11EdgeS005G012082P03 := by
  refine q11Edge082_exact q11EdgeS005G012082P03U q11EdgeS005G012082Y q11EdgeS005G012082P03LogArgument q11EdgeS005G012082P03AtanArgument q11EdgeS005G012082P03LogValue q11EdgeS005G012082P03AtanValue q11EdgeS005G012082P03
    q11EdgeS005G012082P03LogArgument_exact q11EdgeS005G012082P03AtanArgument_exact q11EdgeS005G012082P03LogValue_exact q11EdgeS005G012082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G012082P03U = N3.frac (44624639637447445359) (200089957898029611250) := by simp only [q11EdgeS005G012082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G012082Y = N3.frac (178829029482500000) (160071966318423689) := by simp only [q11EdgeS005G012082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (200089957898029611250 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 200089957898029611250 ≤ (44624639637447445359 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G012082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (160071966318423689 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 160071966318423689 ≤ (178829029482500000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G012082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G012082P03LogValue.lo = N3.frac (286633983403) (1099511627776) := by simp only [q11EdgeS005G012082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G012082P03LogValue.hi = N3.frac (286633983417) (1099511627776) := by simp only [q11EdgeS005G012082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (286633983403 : Int) * (2199023255552 : Int) = (286633983403 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P03LogValue.lo) = N3.frac (286633983403) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (286633983417 : Int) * (2199023255552 : Int) = (286633983417 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P03LogValue.hi) = N3.frac (286633983417) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G012082P03AtanValue.lo = N3.frac (216647942097) (1099511627776) := by simp only [q11EdgeS005G012082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G012082P03AtanValue.hi = N3.frac (216647942099) (1099511627776) := by simp only [q11EdgeS005G012082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((286633983403 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1912389272149 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P03LogValue.lo) - (1 : Rat)) = N3.frac (-1912389272149) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200089957898029611250 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (440002470620187690577071964160000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (44624639637447445359 : Int) * (-1912389272149 : Int) * (440002470620187690577071964160000 : Int) = (-85339682116169535274337458006491 : Int) * 200089957898029611250 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G012082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P03LogValue.lo) - (1 : Rat))) = N3.frac (-85339682116169535274337458006491) (440002470620187690577071964160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (160071966318423689 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (5500030882752346132213399552 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (178829029482500000 : Int) * (216647942097 : Int) * (5500030882752346132213399552 : Int) = (1210716913268355183587578125 : Int) * 160071966318423689 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G012082Y * q11EdgeS005G012082P03AtanValue.lo) = N3.frac (1210716913268355183587578125) (5500030882752346132213399552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (440002470620187690577071964160000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (5500030882752346132213399552 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (440002470620187690577071964160000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-85339682116169535274337458006491 : Int) * 5500030882752346132213399552 + (1210716913268355183587578125 : Int) * 440002470620187690577071964160000) * (440002470620187690577071964160000 : Int) = (11517670945298879412668791993509 : Int) * 440002470620187690577071964160000 * 5500030882752346132213399552 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G012082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G012082Y * q11EdgeS005G012082P03AtanValue.lo)) = N3.frac (11517670945298879412668791993509) (440002470620187690577071964160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((286633983417 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1912389272135 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P03LogValue.hi) - (1 : Rat)) = N3.frac (-1912389272135) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200089957898029611250 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (88000494124037538115414392832000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (44624639637447445359 : Int) * (-1912389272135 : Int) * (88000494124037538115414392832000 : Int) = (-17067936423108958063882638754293 : Int) * 200089957898029611250 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G012082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P03LogValue.hi) - (1 : Rat))) = N3.frac (-17067936423108958063882638754293) (88000494124037538115414392832000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (160071966318423689 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (5500030882752346132213399552 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (178829029482500000 : Int) * (216647942099 : Int) * (5500030882752346132213399552 : Int) = (1210716913279531997930234375 : Int) * 160071966318423689 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G012082Y * q11EdgeS005G012082P03AtanValue.hi) = N3.frac (1210716913279531997930234375) (5500030882752346132213399552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (88000494124037538115414392832000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (5500030882752346132213399552 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (88000494124037538115414392832000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-17067936423108958063882638754293 : Int) * 5500030882752346132213399552 + (1210716913279531997930234375 : Int) * 88000494124037538115414392832000) * (88000494124037538115414392832000 : Int) = (2303534189363553903001111245707 : Int) * 88000494124037538115414392832000 * 5500030882752346132213399552 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G012082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G012082Y * q11EdgeS005G012082P03AtanValue.hi)) = N3.frac (2303534189363553903001111245707) (88000494124037538115414392832000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (440002470620187690577071964160000 : Nat) := by decide +kernel
  have hInt79 : (28781231867 : Int) * 440002470620187690577071964160000 ≤ (11517670945298879412668791993509 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (11517670945298879412668791993509 : Int) * 1099511627776 < ((28781231867 : Int)+1) * 440002470620187690577071964160000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G012082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G012082Y * q11EdgeS005G012082P03AtanValue.lo))) = N3.frac (28781231867) 1099511627776 := root129_rdn_cert (28781231867 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (88000494124037538115414392832000 : Nat) := by decide +kernel
  have hInt83 : ((28781231872 : Int)-1) * 88000494124037538115414392832000 < (2303534189363553903001111245707 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (2303534189363553903001111245707 : Int) * 1099511627776 ≤ (28781231872 : Int) * 88000494124037538115414392832000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G012082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G012082Y * q11EdgeS005G012082P03AtanValue.hi))) = N3.frac (28781231872) 1099511627776 := root129_rup_cert (28781231872 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G012082P03.g.lo = N3.frac (28781231867) (1099511627776) := by simp only [q11EdgeS005G012082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (28781231867 : Int) * 1099511627776 = (28781231867 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G012082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G012082Y * q11EdgeS005G012082P03AtanValue.lo))) = q11EdgeS005G012082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G012082P03.g.hi = N3.frac (112426687) (4294967296) := by simp only [q11EdgeS005G012082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (4294967296 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (28781231872 : Int) * 4294967296 = (112426687 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G012082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G012082Y * q11EdgeS005G012082P03AtanValue.hi))) = q11EdgeS005G012082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G012082P03.l.lo = N3.frac (286633983403) (2199023255552) := by simp only [q11EdgeS005G012082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (286633983403 : Int) * 2199023255552 = (286633983403 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P03LogValue.lo) = q11EdgeS005G012082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G012082P03.l.hi = N3.frac (286633983417) (2199023255552) := by simp only [q11EdgeS005G012082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (286633983417 : Int) * 2199023255552 = (286633983417 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P03LogValue.hi) = q11EdgeS005G012082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G012082P03.a.lo = N3.frac (216647942097) (1099511627776) := by simp only [q11EdgeS005G012082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (216647942097 : Int) * 1099511627776 = (216647942097 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G012082P03AtanValue.lo = q11EdgeS005G012082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G012082P03.a.hi = N3.frac (216647942099) (1099511627776) := by simp only [q11EdgeS005G012082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (216647942099 : Int) * 1099511627776 = (216647942099 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G012082P03AtanValue.hi = q11EdgeS005G012082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G012082P03_exact : edge (q11EdgeS005G012082X - pinnedEdge 3) q11EdgeS005G012082Y = q11EdgeS005G012082P03 := by
  rw [q11EdgeS005G012082P03U_exact]
  exact q11EdgeS005G012082P03AtU_exact

end Li2Lean.P0.Q11Data
end
