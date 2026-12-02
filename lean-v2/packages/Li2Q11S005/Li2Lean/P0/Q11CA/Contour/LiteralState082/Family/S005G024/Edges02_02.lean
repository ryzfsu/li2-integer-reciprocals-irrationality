/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G024.Coordinates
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

def q11EdgeS005G024082P02U : Rat := ((-10796079668924710493131 : Rat) / 36264348921754399405000)
def q11EdgeS005G024082P02LogArgument : Rat := ((936322197120630716131013275017122577198183161 : Rat) / 1315103002718749470738998702472264354025000000)
def q11EdgeS005G024082P02AtanArgument : Rat := ((-10796079668924710493131 : Rat) / 28631571051950000000000)
theorem q11EdgeS005G024082P02U_exact : q11EdgeS005G024082X - pinnedEdge 2 = q11EdgeS005G024082P02U := by
  have hBridge1 : q11EdgeS005G024082X = N3.frac (7336094791952489209369) (36264348921754399405000) := by simp only [q11EdgeS005G024082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((7336094791952489209369 : Int) * 32 - (16 : Int) * 36264348921754399405000) * (36264348921754399405000 : Int) = (-10796079668924710493131 : Int) * 36264348921754399405000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G024082X - pinnedEdge 2) = N3.frac (-10796079668924710493131) (36264348921754399405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G024082P02U = N3.frac (-10796079668924710493131) (36264348921754399405000) := by simp only [q11EdgeS005G024082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-10796079668924710493131 : Int) * 36264348921754399405000 = (-10796079668924710493131 : Int) * 36264348921754399405000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G024082X - pinnedEdge 2) = q11EdgeS005G024082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G024082P02LogArgument_exact : q11EdgeS005G024082P02U ^ 2 + q11EdgeS005G024082Y ^ 2 = q11EdgeS005G024082P02LogArgument := by
  have hBridge1 : q11EdgeS005G024082P02U = N3.frac (-10796079668924710493131) (36264348921754399405000) := by simp only [q11EdgeS005G024082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1315103002718749470738998702472264354025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-10796079668924710493131 : Int) * (-10796079668924710493131 : Int) * (1315103002718749470738998702472264354025000000 : Int) = (116555336217769486532210775017122577198183161 : Int) * 36264348921754399405000 * 36264348921754399405000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082P02U * q11EdgeS005G024082P02U) = N3.frac (116555336217769486532210775017122577198183161) (1315103002718749470738998702472264354025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P02U ^ 2) = (q11EdgeS005G024082P02U * q11EdgeS005G024082P02U) := pow_two q11EdgeS005G024082P02U
  have hBridge8 : (q11EdgeS005G024082P02U ^ 2) = N3.frac (116555336217769486532210775017122577198183161) (1315103002718749470738998702472264354025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082Y = N3.frac (5726314210390000000) (7252869784350879881) := by simp only [q11EdgeS005G024082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (7252869784350879881 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (7252869784350879881 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (52604120108749978829559948098890574161 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5726314210390000000 : Int) * (5726314210390000000 : Int) * (52604120108749978829559948098890574161 : Int) = (32790674436114449183952100000000000000 : Int) * 7252869784350879881 * 7252869784350879881 := by decide +kernel
  have hBridge14 : (q11EdgeS005G024082Y * q11EdgeS005G024082Y) = N3.frac (32790674436114449183952100000000000000) (52604120108749978829559948098890574161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G024082Y ^ 2) = (q11EdgeS005G024082Y * q11EdgeS005G024082Y) := pow_two q11EdgeS005G024082Y
  have hBridge16 : (q11EdgeS005G024082Y ^ 2) = N3.frac (32790674436114449183952100000000000000) (52604120108749978829559948098890574161) := hBridge15.trans hBridge14
  have hInt17 : (1315103002718749470738998702472264354025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (52604120108749978829559948098890574161 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1315103002718749470738998702472264354025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((116555336217769486532210775017122577198183161 : Int) * 52604120108749978829559948098890574161 + (32790674436114449183952100000000000000 : Int) * 1315103002718749470738998702472264354025000000) * (1315103002718749470738998702472264354025000000 : Int) = (936322197120630716131013275017122577198183161 : Int) * 1315103002718749470738998702472264354025000000 * 52604120108749978829559948098890574161 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G024082P02U ^ 2) + (q11EdgeS005G024082Y ^ 2)) = N3.frac (936322197120630716131013275017122577198183161) (1315103002718749470738998702472264354025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G024082P02LogArgument = N3.frac (936322197120630716131013275017122577198183161) (1315103002718749470738998702472264354025000000) := by simp only [q11EdgeS005G024082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1315103002718749470738998702472264354025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1315103002718749470738998702472264354025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (936322197120630716131013275017122577198183161 : Int) * 1315103002718749470738998702472264354025000000 = (936322197120630716131013275017122577198183161 : Int) * 1315103002718749470738998702472264354025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G024082P02U ^ 2) + (q11EdgeS005G024082Y ^ 2)) = q11EdgeS005G024082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G024082P02AtanArgument_exact : q11EdgeS005G024082P02U / q11EdgeS005G024082Y = q11EdgeS005G024082P02AtanArgument := by
  have hBridge1 : q11EdgeS005G024082P02U = N3.frac (-10796079668924710493131) (36264348921754399405000) := by simp only [q11EdgeS005G024082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082Y = N3.frac (5726314210390000000) (7252869784350879881) := by simp only [q11EdgeS005G024082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (7252869784350879881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (28631571051950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5726314210390000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-10796079668924710493131 : Int) * 7252869784350879881 * (28631571051950000000000 : Int) = (-10796079668924710493131 : Int) * 36264348921754399405000 * (5726314210390000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082P02U / q11EdgeS005G024082Y) = N3.frac (-10796079668924710493131) (28631571051950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G024082P02AtanArgument = N3.frac (-10796079668924710493131) (28631571051950000000000) := by simp only [q11EdgeS005G024082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (28631571051950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (28631571051950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-10796079668924710493131 : Int) * 28631571051950000000000 = (-10796079668924710493131 : Int) * 28631571051950000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G024082P02U / q11EdgeS005G024082Y) = q11EdgeS005G024082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G024082P02LogK : Int := 0
def q11EdgeS005G024082P02LogDown : Rat := ((391413121615 : Rat) / 549755813888)
def q11EdgeS005G024082P02LogUp : Rat := ((782826243231 : Rat) / 1099511627776)
def q11EdgeS005G024082P02LogY : Rat := ((-158342692273 : Rat) / 941168935503)
theorem q11EdgeS005G024082P02LogK_exact : logRed q11EdgeS005G024082P02LogArgument = q11EdgeS005G024082P02LogK := by
  have hBridge1 : q11EdgeS005G024082P02LogArgument = N3.frac (936322197120630716131013275017122577198183161) (1315103002718749470738998702472264354025000000) := by simp only [q11EdgeS005G024082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1315103002718749470738998702472264354025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-193346473976964157988347732421894049093333559 : Int) * 936322197120630716131013275017122577198183161 + (137658111148237069330655141592742582649615670 : Int) * 1315103002718749470738998702472264354025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G024082P02LogArgument.num = (936322197120630716131013275017122577198183161 : Int) ∧ q11EdgeS005G024082P02LogArgument.den = (1315103002718749470738998702472264354025000000 : Nat) := N3.canonical hInt2 (-193346473976964157988347732421894049093333559) (137658111148237069330655141592742582649615670) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 936322197120630716131013275017122577198183161 := by decide +kernel
  have hInt6 : (936322197120630716131013275017122577198183161 : Nat) < 2 ^ (149 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 936322197120630716131013275017122577198183161 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 149 ≤ 1315103002718749470738998702472264354025000000 := by decide +kernel
  have hInt9 : (1315103002718749470738998702472264354025000000 : Nat) < 2 ^ (149 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 1315103002718749470738998702472264354025000000 = 149 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (1315103002718749470738998702472264354025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1315103002718749470738998702472264354025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (936322197120630716131013275017122577198183161 : Int) * 1 * (1315103002718749470738998702472264354025000000 : Int) = (936322197120630716131013275017122577198183161 : Int) * 1315103002718749470738998702472264354025000000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G024082P02LogArgument / pow2z (0 : Int)) = N3.frac (936322197120630716131013275017122577198183161) (1315103002718749470738998702472264354025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1315103002718749470738998702472264354025000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (936322197120630716131013275017122577198183161 : Int) * 3 ≤ (4 : Int) * 1315103002718749470738998702472264354025000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G024082P02LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (1315103002718749470738998702472264354025000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 1315103002718749470738998702472264354025000000 ≤ (936322197120630716131013275017122577198183161 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G024082P02LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 149 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G024082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G024082P02LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 936322197120630716131013275017122577198183161 : Int) - (Nat.log2 1315103002718749470738998702472264354025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G024082P02LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G024082P02LogDown_exact : rdn (q11EdgeS005G024082P02LogArgument / pow2z q11EdgeS005G024082P02LogK) = q11EdgeS005G024082P02LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G024082P02LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G024082P02LogK]
  have hBridge8 : pow2z q11EdgeS005G024082P02LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082P02LogArgument = N3.frac (936322197120630716131013275017122577198183161) (1315103002718749470738998702472264354025000000) := by simp only [q11EdgeS005G024082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1315103002718749470738998702472264354025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1315103002718749470738998702472264354025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (936322197120630716131013275017122577198183161 : Int) * 1 * (1315103002718749470738998702472264354025000000 : Int) = (936322197120630716131013275017122577198183161 : Int) * 1315103002718749470738998702472264354025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082P02LogArgument / pow2z q11EdgeS005G024082P02LogK) = N3.frac (936322197120630716131013275017122577198183161) (1315103002718749470738998702472264354025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1315103002718749470738998702472264354025000000 : Nat) := by decide +kernel
  have hInt17 : (782826243230 : Int) * 1315103002718749470738998702472264354025000000 ≤ (936322197120630716131013275017122577198183161 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (936322197120630716131013275017122577198183161 : Int) * 1099511627776 < ((782826243230 : Int)+1) * 1315103002718749470738998702472264354025000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G024082P02LogArgument / pow2z q11EdgeS005G024082P02LogK)) = N3.frac (782826243230) 1099511627776 := root129_rdn_cert (782826243230 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G024082P02LogDown = N3.frac (391413121615) (549755813888) := by simp only [q11EdgeS005G024082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (782826243230 : Int) * 549755813888 = (391413121615 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G024082P02LogArgument / pow2z q11EdgeS005G024082P02LogK)) = q11EdgeS005G024082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G024082P02LogUp_exact : rup (q11EdgeS005G024082P02LogArgument / pow2z q11EdgeS005G024082P02LogK) = q11EdgeS005G024082P02LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G024082P02LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G024082P02LogK]
  have hBridge8 : pow2z q11EdgeS005G024082P02LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082P02LogArgument = N3.frac (936322197120630716131013275017122577198183161) (1315103002718749470738998702472264354025000000) := by simp only [q11EdgeS005G024082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1315103002718749470738998702472264354025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1315103002718749470738998702472264354025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (936322197120630716131013275017122577198183161 : Int) * 1 * (1315103002718749470738998702472264354025000000 : Int) = (936322197120630716131013275017122577198183161 : Int) * 1315103002718749470738998702472264354025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082P02LogArgument / pow2z q11EdgeS005G024082P02LogK) = N3.frac (936322197120630716131013275017122577198183161) (1315103002718749470738998702472264354025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1315103002718749470738998702472264354025000000 : Nat) := by decide +kernel
  have hInt17 : ((782826243231 : Int)-1) * 1315103002718749470738998702472264354025000000 < (936322197120630716131013275017122577198183161 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (936322197120630716131013275017122577198183161 : Int) * 1099511627776 ≤ (782826243231 : Int) * 1315103002718749470738998702472264354025000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G024082P02LogArgument / pow2z q11EdgeS005G024082P02LogK)) = N3.frac (782826243231) 1099511627776 := root129_rup_cert (782826243231 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G024082P02LogUp = N3.frac (782826243231) (1099511627776) := by simp only [q11EdgeS005G024082P02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (782826243231 : Int) * 1099511627776 = (782826243231 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G024082P02LogArgument / pow2z q11EdgeS005G024082P02LogK)) = q11EdgeS005G024082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G024082P02LogY_exact : logCoordinate q11EdgeS005G024082P02LogDown = q11EdgeS005G024082P02LogY := by
  have hBridge1 : q11EdgeS005G024082P02LogDown = N3.frac (391413121615) (549755813888) := by simp only [q11EdgeS005G024082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((391413121615 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-158342692273 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G024082P02LogDown - (1 : Rat)) = N3.frac (-158342692273) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((391413121615 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (941168935503 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G024082P02LogDown + (1 : Rat)) = N3.frac (941168935503) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (941168935503 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (941168935503 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-158342692273 : Int) * 549755813888 * (941168935503 : Int) = (-158342692273 : Int) * 549755813888 * (941168935503 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G024082P02LogDown - (1 : Rat)) / (q11EdgeS005G024082P02LogDown + (1 : Rat))) = N3.frac (-158342692273) (941168935503) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G024082P02LogDown = ((q11EdgeS005G024082P02LogDown - (1 : Rat)) / (q11EdgeS005G024082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G024082P02LogDown = N3.frac (-158342692273) (941168935503) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G024082P02LogY = N3.frac (-158342692273) (941168935503) := by simp only [q11EdgeS005G024082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (941168935503 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (941168935503 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-158342692273 : Int) * 941168935503 = (-158342692273 : Int) * 941168935503 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G024082P02LogDown = q11EdgeS005G024082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G024082P02LogH0 : Rat := ((211975304267365027638474335447373121353701577570192205772529937724773948732045110877159764177106662082696248032489228867468 : Rat) / 209960004018262312888061493001128465996561863754972568345119350792058352474159097511631254954846464593486005431690523008865)
def q11EdgeS005G024082P02LogH1 : Rat := ((80379205432814160934615277362826439649247377461599605946454791687955034349721898857067419182340107 : Rat) / 237028956091996911365273776405221606090961284698119403805874599986935646386519933021484116628105985)
def q11EdgeS005G024082P02LogH2 : Rat := ((54623927284045633812430389752652917364921506165861120918850772547229765728 : Rat) / 267587754576224090858987478800009788323721965168988776272639645194508245665)
def q11EdgeS005G024082P02LogH3 : Rat := ((8825449555067186918647566145666113381065206203511 : Rat) / 60417265113680480423120481599166510290734187124237)
def q11EdgeS005G024082P02LogH4 : Rat := ((1107715587831189964183540 : Rat) / 9743788616714351912493099)
def q11EdgeS005G024082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G024082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G024082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G024082P02LogP1 : Rat := ((25072408196261973906529 : Rat) / 885798965155850173863009)
def q11EdgeS005G024082P02LogP2 : Rat := ((628625652759984607858460305351070065228827841 : Rat) / 784639806671175070430136124664500133645898534081)
def q11EdgeS005G024082P02LogP3 : Rat := ((15761158968639971620902181986355422759709415803959771713814366873889 : Rat) / 695033128769413223010357087792233216425251857581789029279583494011709729)
def q11EdgeS005G024082P02LogP4 : Rat := ((395170211307916743827554470516648702615928918456997303294756051054476445079721510816721281 : Rat) / 615659626212978990559152665987588587249250090124985464430843116849183497107843981873984718514561)
def q11EdgeS005G024082P02LogP5 : Rat := ((9907868844915187931627834477103257078474167468832069340947700892718195149560556045309012464620069479318939143649 : Rat) / 545350659787694319189770111691242768822238607155772904792517794265086629803010642887353908973627180762301312809585774049)
def q11EdgeS005G024082P02LogP6 : Rat := ((248414132034740213928505407405587816264750063880379399058038359324267272412115937501571589755445439159693296284522994409001742429984321 : Rat) / 483071050086999742818896833993598422633427049628117856691273365187619518448723129579307016072044907148452872093600271853322011895363369753253441)
theorem q11EdgeS005G024082P02LogH6_exact : hsum (q11EdgeS005G024082P02LogY ^ 2) 6 0 = q11EdgeS005G024082P02LogH6 := by
  have hBridge1 : q11EdgeS005G024082P02LogY = N3.frac (-158342692273) (941168935503) := by simp only [q11EdgeS005G024082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (941168935503 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (941168935503 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (885798965155850173863009 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-158342692273 : Int) * (-158342692273 : Int) * (885798965155850173863009 : Int) = (25072408196261973906529 : Int) * 941168935503 * 941168935503 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082P02LogY * q11EdgeS005G024082P02LogY) = N3.frac (25072408196261973906529) (885798965155850173863009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P02LogY ^ 2) = (q11EdgeS005G024082P02LogY * q11EdgeS005G024082P02LogY) := pow_two q11EdgeS005G024082P02LogY
  have hBridge8 : (q11EdgeS005G024082P02LogY ^ 2) = N3.frac (25072408196261973906529) (885798965155850173863009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082P02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G024082P02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G024082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G024082P02LogH5_exact : hsum (q11EdgeS005G024082P02LogY ^ 2) 5 1 = q11EdgeS005G024082P02LogH5 := by
  have hBridge1 : q11EdgeS005G024082P02LogY = N3.frac (-158342692273) (941168935503) := by simp only [q11EdgeS005G024082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (941168935503 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (941168935503 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (885798965155850173863009 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-158342692273 : Int) * (-158342692273 : Int) * (885798965155850173863009 : Int) = (25072408196261973906529 : Int) * 941168935503 * 941168935503 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082P02LogY * q11EdgeS005G024082P02LogY) = N3.frac (25072408196261973906529) (885798965155850173863009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P02LogY ^ 2) = (q11EdgeS005G024082P02LogY * q11EdgeS005G024082P02LogY) := pow_two q11EdgeS005G024082P02LogY
  have hBridge8 : (q11EdgeS005G024082P02LogY ^ 2) = N3.frac (25072408196261973906529) (885798965155850173863009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082P02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G024082P02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G024082P02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G024082P02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (885798965155850173863009 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (25072408196261973906529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 885798965155850173863009 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G024082P02LogY ^ 2) * q11EdgeS005G024082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G024082P02LogY ^ 2) * q11EdgeS005G024082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G024082P02LogY ^ 2) * q11EdgeS005G024082P02LogH6)) = q11EdgeS005G024082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G024082P02LogY ^ 2) 5 0 q11EdgeS005G024082P02LogH6 q11EdgeS005G024082P02LogH5 q11EdgeS005G024082P02LogH6_exact hBridge32
theorem q11EdgeS005G024082P02LogH4_exact : hsum (q11EdgeS005G024082P02LogY ^ 2) 4 2 = q11EdgeS005G024082P02LogH4 := by
  have hBridge1 : q11EdgeS005G024082P02LogY = N3.frac (-158342692273) (941168935503) := by simp only [q11EdgeS005G024082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (941168935503 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (941168935503 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (885798965155850173863009 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-158342692273 : Int) * (-158342692273 : Int) * (885798965155850173863009 : Int) = (25072408196261973906529 : Int) * 941168935503 * 941168935503 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082P02LogY * q11EdgeS005G024082P02LogY) = N3.frac (25072408196261973906529) (885798965155850173863009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P02LogY ^ 2) = (q11EdgeS005G024082P02LogY * q11EdgeS005G024082P02LogY) := pow_two q11EdgeS005G024082P02LogY
  have hBridge8 : (q11EdgeS005G024082P02LogY ^ 2) = N3.frac (25072408196261973906529) (885798965155850173863009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082P02LogH4 = N3.frac (1107715587831189964183540) (9743788616714351912493099) := by simp only [q11EdgeS005G024082P02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G024082P02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G024082P02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (885798965155850173863009 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9743788616714351912493099 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (25072408196261973906529 : Int) * (1 : Int) * (9743788616714351912493099 : Int) = (25072408196261973906529 : Int) * 885798965155850173863009 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G024082P02LogY ^ 2) * q11EdgeS005G024082P02LogH5) = N3.frac (25072408196261973906529) (9743788616714351912493099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (9743788616714351912493099 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (9743788616714351912493099 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 9743788616714351912493099 + (25072408196261973906529 : Int) * 9) * (9743788616714351912493099 : Int) = (1107715587831189964183540 : Int) * 9 * 9743788616714351912493099 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G024082P02LogY ^ 2) * q11EdgeS005G024082P02LogH5)) = N3.frac (1107715587831189964183540) (9743788616714351912493099) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9743788616714351912493099 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (9743788616714351912493099 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1107715587831189964183540 : Int) * 9743788616714351912493099 = (1107715587831189964183540 : Int) * 9743788616714351912493099 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G024082P02LogY ^ 2) * q11EdgeS005G024082P02LogH5)) = q11EdgeS005G024082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G024082P02LogY ^ 2) 4 1 q11EdgeS005G024082P02LogH5 q11EdgeS005G024082P02LogH4 q11EdgeS005G024082P02LogH5_exact hBridge32
theorem q11EdgeS005G024082P02LogH3_exact : hsum (q11EdgeS005G024082P02LogY ^ 2) 3 3 = q11EdgeS005G024082P02LogH3 := by
  have hBridge1 : q11EdgeS005G024082P02LogY = N3.frac (-158342692273) (941168935503) := by simp only [q11EdgeS005G024082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (941168935503 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (941168935503 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (885798965155850173863009 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-158342692273 : Int) * (-158342692273 : Int) * (885798965155850173863009 : Int) = (25072408196261973906529 : Int) * 941168935503 * 941168935503 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082P02LogY * q11EdgeS005G024082P02LogY) = N3.frac (25072408196261973906529) (885798965155850173863009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P02LogY ^ 2) = (q11EdgeS005G024082P02LogY * q11EdgeS005G024082P02LogY) := pow_two q11EdgeS005G024082P02LogY
  have hBridge8 : (q11EdgeS005G024082P02LogY ^ 2) = N3.frac (25072408196261973906529) (885798965155850173863009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082P02LogH3 = N3.frac (8825449555067186918647566145666113381065206203511) (60417265113680480423120481599166510290734187124237) := by simp only [q11EdgeS005G024082P02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G024082P02LogH4 = N3.frac (1107715587831189964183540) (9743788616714351912493099) := by simp only [q11EdgeS005G024082P02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (885798965155850173863009 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (9743788616714351912493099 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (8631037873382925774731497371309501470104883874891 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (25072408196261973906529 : Int) * (1107715587831189964183540 : Int) * (8631037873382925774731497371309501470104883874891 : Int) = (27773097383465877702295539193801701565760332660 : Int) * 885798965155850173863009 * 9743788616714351912493099 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G024082P02LogY ^ 2) * q11EdgeS005G024082P02LogH4) = N3.frac (27773097383465877702295539193801701565760332660) (8631037873382925774731497371309501470104883874891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (8631037873382925774731497371309501470104883874891 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (60417265113680480423120481599166510290734187124237 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 8631037873382925774731497371309501470104883874891 + (27773097383465877702295539193801701565760332660 : Int) * 7) * (60417265113680480423120481599166510290734187124237 : Int) = (8825449555067186918647566145666113381065206203511 : Int) * 7 * 8631037873382925774731497371309501470104883874891 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G024082P02LogY ^ 2) * q11EdgeS005G024082P02LogH4)) = N3.frac (8825449555067186918647566145666113381065206203511) (60417265113680480423120481599166510290734187124237) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (60417265113680480423120481599166510290734187124237 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (60417265113680480423120481599166510290734187124237 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8825449555067186918647566145666113381065206203511 : Int) * 60417265113680480423120481599166510290734187124237 = (8825449555067186918647566145666113381065206203511 : Int) * 60417265113680480423120481599166510290734187124237 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G024082P02LogY ^ 2) * q11EdgeS005G024082P02LogH4)) = q11EdgeS005G024082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G024082P02LogY ^ 2) 3 2 q11EdgeS005G024082P02LogH4 q11EdgeS005G024082P02LogH3 q11EdgeS005G024082P02LogH4_exact hBridge32
theorem q11EdgeS005G024082P02LogH2_exact : hsum (q11EdgeS005G024082P02LogY ^ 2) 2 4 = q11EdgeS005G024082P02LogH2 := by
  have hBridge1 : q11EdgeS005G024082P02LogY = N3.frac (-158342692273) (941168935503) := by simp only [q11EdgeS005G024082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (941168935503 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (941168935503 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (885798965155850173863009 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-158342692273 : Int) * (-158342692273 : Int) * (885798965155850173863009 : Int) = (25072408196261973906529 : Int) * 941168935503 * 941168935503 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082P02LogY * q11EdgeS005G024082P02LogY) = N3.frac (25072408196261973906529) (885798965155850173863009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P02LogY ^ 2) = (q11EdgeS005G024082P02LogY * q11EdgeS005G024082P02LogY) := pow_two q11EdgeS005G024082P02LogY
  have hBridge8 : (q11EdgeS005G024082P02LogY ^ 2) = N3.frac (25072408196261973906529) (885798965155850173863009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082P02LogH2 = N3.frac (54623927284045633812430389752652917364921506165861120918850772547229765728) (267587754576224090858987478800009788323721965168988776272639645194508245665) := by simp only [q11EdgeS005G024082P02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G024082P02LogH3 = N3.frac (8825449555067186918647566145666113381065206203511) (60417265113680480423120481599166510290734187124237) := by simp only [q11EdgeS005G024082P02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (885798965155850173863009 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (60417265113680480423120481599166510290734187124237 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (53517550915244818171797495760001957664744393033797755254527929038901649133 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (25072408196261973906529 : Int) * (8825449555067186918647566145666113381065206203511 : Int) * (53517550915244818171797495760001957664744393033797755254527929038901649133 : Int) = (221275273760163128126578798530191940035422626412673132864568701665623319 : Int) * 885798965155850173863009 * 60417265113680480423120481599166510290734187124237 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G024082P02LogY ^ 2) * q11EdgeS005G024082P02LogH3) = N3.frac (221275273760163128126578798530191940035422626412673132864568701665623319) (53517550915244818171797495760001957664744393033797755254527929038901649133) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (53517550915244818171797495760001957664744393033797755254527929038901649133 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (267587754576224090858987478800009788323721965168988776272639645194508245665 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 53517550915244818171797495760001957664744393033797755254527929038901649133 + (221275273760163128126578798530191940035422626412673132864568701665623319 : Int) * 5) * (267587754576224090858987478800009788323721965168988776272639645194508245665 : Int) = (54623927284045633812430389752652917364921506165861120918850772547229765728 : Int) * 5 * 53517550915244818171797495760001957664744393033797755254527929038901649133 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G024082P02LogY ^ 2) * q11EdgeS005G024082P02LogH3)) = N3.frac (54623927284045633812430389752652917364921506165861120918850772547229765728) (267587754576224090858987478800009788323721965168988776272639645194508245665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (267587754576224090858987478800009788323721965168988776272639645194508245665 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (267587754576224090858987478800009788323721965168988776272639645194508245665 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (54623927284045633812430389752652917364921506165861120918850772547229765728 : Int) * 267587754576224090858987478800009788323721965168988776272639645194508245665 = (54623927284045633812430389752652917364921506165861120918850772547229765728 : Int) * 267587754576224090858987478800009788323721965168988776272639645194508245665 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G024082P02LogY ^ 2) * q11EdgeS005G024082P02LogH3)) = q11EdgeS005G024082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G024082P02LogY ^ 2) 2 3 q11EdgeS005G024082P02LogH3 q11EdgeS005G024082P02LogH2 q11EdgeS005G024082P02LogH3_exact hBridge32
theorem q11EdgeS005G024082P02LogH1_exact : hsum (q11EdgeS005G024082P02LogY ^ 2) 1 5 = q11EdgeS005G024082P02LogH1 := by
  have hBridge1 : q11EdgeS005G024082P02LogY = N3.frac (-158342692273) (941168935503) := by simp only [q11EdgeS005G024082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (941168935503 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (941168935503 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (885798965155850173863009 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-158342692273 : Int) * (-158342692273 : Int) * (885798965155850173863009 : Int) = (25072408196261973906529 : Int) * 941168935503 * 941168935503 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082P02LogY * q11EdgeS005G024082P02LogY) = N3.frac (25072408196261973906529) (885798965155850173863009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P02LogY ^ 2) = (q11EdgeS005G024082P02LogY * q11EdgeS005G024082P02LogY) := pow_two q11EdgeS005G024082P02LogY
  have hBridge8 : (q11EdgeS005G024082P02LogY ^ 2) = N3.frac (25072408196261973906529) (885798965155850173863009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082P02LogH1 = N3.frac (80379205432814160934615277362826439649247377461599605946454791687955034349721898857067419182340107) (237028956091996911365273776405221606090961284698119403805874599986935646386519933021484116628105985) := by simp only [q11EdgeS005G024082P02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G024082P02LogH2 = N3.frac (54623927284045633812430389752652917364921506165861120918850772547229765728) (267587754576224090858987478800009788323721965168988776272639645194508245665) := by simp only [q11EdgeS005G024082P02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (885798965155850173863009 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (267587754576224090858987478800009788323721965168988776272639645194508245665 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (237028956091996911365273776405221606090961284698119403805874599986935646386519933021484116628105985 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (25072408196261973906529 : Int) * (54623927284045633812430389752652917364921506165861120918850772547229765728 : Int) * (237028956091996911365273776405221606090961284698119403805874599986935646386519933021484116628105985 : Int) = (1369553402148523812857351894419237618926949228893138011163258358976485554215254516572713639638112 : Int) * 885798965155850173863009 * 267587754576224090858987478800009788323721965168988776272639645194508245665 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G024082P02LogY ^ 2) * q11EdgeS005G024082P02LogH2) = N3.frac (1369553402148523812857351894419237618926949228893138011163258358976485554215254516572713639638112) (237028956091996911365273776405221606090961284698119403805874599986935646386519933021484116628105985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (237028956091996911365273776405221606090961284698119403805874599986935646386519933021484116628105985 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (237028956091996911365273776405221606090961284698119403805874599986935646386519933021484116628105985 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 237028956091996911365273776405221606090961284698119403805874599986935646386519933021484116628105985 + (1369553402148523812857351894419237618926949228893138011163258358976485554215254516572713639638112 : Int) * 3) * (237028956091996911365273776405221606090961284698119403805874599986935646386519933021484116628105985 : Int) = (80379205432814160934615277362826439649247377461599605946454791687955034349721898857067419182340107 : Int) * 3 * 237028956091996911365273776405221606090961284698119403805874599986935646386519933021484116628105985 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G024082P02LogY ^ 2) * q11EdgeS005G024082P02LogH2)) = N3.frac (80379205432814160934615277362826439649247377461599605946454791687955034349721898857067419182340107) (237028956091996911365273776405221606090961284698119403805874599986935646386519933021484116628105985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (237028956091996911365273776405221606090961284698119403805874599986935646386519933021484116628105985 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (237028956091996911365273776405221606090961284698119403805874599986935646386519933021484116628105985 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (80379205432814160934615277362826439649247377461599605946454791687955034349721898857067419182340107 : Int) * 237028956091996911365273776405221606090961284698119403805874599986935646386519933021484116628105985 = (80379205432814160934615277362826439649247377461599605946454791687955034349721898857067419182340107 : Int) * 237028956091996911365273776405221606090961284698119403805874599986935646386519933021484116628105985 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G024082P02LogY ^ 2) * q11EdgeS005G024082P02LogH2)) = q11EdgeS005G024082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G024082P02LogY ^ 2) 1 4 q11EdgeS005G024082P02LogH2 q11EdgeS005G024082P02LogH1 q11EdgeS005G024082P02LogH2_exact hBridge32
theorem q11EdgeS005G024082P02LogH0_exact : hsum (q11EdgeS005G024082P02LogY ^ 2) 0 6 = q11EdgeS005G024082P02LogH0 := by
  have hBridge1 : q11EdgeS005G024082P02LogY = N3.frac (-158342692273) (941168935503) := by simp only [q11EdgeS005G024082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (941168935503 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (941168935503 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (885798965155850173863009 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-158342692273 : Int) * (-158342692273 : Int) * (885798965155850173863009 : Int) = (25072408196261973906529 : Int) * 941168935503 * 941168935503 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082P02LogY * q11EdgeS005G024082P02LogY) = N3.frac (25072408196261973906529) (885798965155850173863009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P02LogY ^ 2) = (q11EdgeS005G024082P02LogY * q11EdgeS005G024082P02LogY) := pow_two q11EdgeS005G024082P02LogY
  have hBridge8 : (q11EdgeS005G024082P02LogY ^ 2) = N3.frac (25072408196261973906529) (885798965155850173863009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082P02LogH0 = N3.frac (211975304267365027638474335447373121353701577570192205772529937724773948732045110877159764177106662082696248032489228867468) (209960004018262312888061493001128465996561863754972568345119350792058352474159097511631254954846464593486005431690523008865) := by simp only [q11EdgeS005G024082P02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G024082P02LogH1 = N3.frac (80379205432814160934615277362826439649247377461599605946454791687955034349721898857067419182340107) (237028956091996911365273776405221606090961284698119403805874599986935646386519933021484116628105985) := by simp only [q11EdgeS005G024082P02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (885798965155850173863009 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (237028956091996911365273776405221606090961284698119403805874599986935646386519933021484116628105985 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (209960004018262312888061493001128465996561863754972568345119350792058352474159097511631254954846464593486005431690523008865 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (25072408196261973906529 : Int) * (80379205432814160934615277362826439649247377461599605946454791687955034349721898857067419182340107 : Int) * (209960004018262312888061493001128465996561863754972568345119350792058352474159097511631254954846464593486005431690523008865 : Int) = (2015300249102714750412842446244655357139713815219637427410586932715596257886013365528509222260197489210242600798705858603 : Int) * 885798965155850173863009 * 237028956091996911365273776405221606090961284698119403805874599986935646386519933021484116628105985 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G024082P02LogY ^ 2) * q11EdgeS005G024082P02LogH1) = N3.frac (2015300249102714750412842446244655357139713815219637427410586932715596257886013365528509222260197489210242600798705858603) (209960004018262312888061493001128465996561863754972568345119350792058352474159097511631254954846464593486005431690523008865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (209960004018262312888061493001128465996561863754972568345119350792058352474159097511631254954846464593486005431690523008865 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (209960004018262312888061493001128465996561863754972568345119350792058352474159097511631254954846464593486005431690523008865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 209960004018262312888061493001128465996561863754972568345119350792058352474159097511631254954846464593486005431690523008865 + (2015300249102714750412842446244655357139713815219637427410586932715596257886013365528509222260197489210242600798705858603 : Int) * 1) * (209960004018262312888061493001128465996561863754972568345119350792058352474159097511631254954846464593486005431690523008865 : Int) = (211975304267365027638474335447373121353701577570192205772529937724773948732045110877159764177106662082696248032489228867468 : Int) * 1 * 209960004018262312888061493001128465996561863754972568345119350792058352474159097511631254954846464593486005431690523008865 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G024082P02LogY ^ 2) * q11EdgeS005G024082P02LogH1)) = N3.frac (211975304267365027638474335447373121353701577570192205772529937724773948732045110877159764177106662082696248032489228867468) (209960004018262312888061493001128465996561863754972568345119350792058352474159097511631254954846464593486005431690523008865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (209960004018262312888061493001128465996561863754972568345119350792058352474159097511631254954846464593486005431690523008865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (209960004018262312888061493001128465996561863754972568345119350792058352474159097511631254954846464593486005431690523008865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (211975304267365027638474335447373121353701577570192205772529937724773948732045110877159764177106662082696248032489228867468 : Int) * 209960004018262312888061493001128465996561863754972568345119350792058352474159097511631254954846464593486005431690523008865 = (211975304267365027638474335447373121353701577570192205772529937724773948732045110877159764177106662082696248032489228867468 : Int) * 209960004018262312888061493001128465996561863754972568345119350792058352474159097511631254954846464593486005431690523008865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G024082P02LogY ^ 2) * q11EdgeS005G024082P02LogH1)) = q11EdgeS005G024082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G024082P02LogY ^ 2) 0 5 q11EdgeS005G024082P02LogH1 q11EdgeS005G024082P02LogH0 q11EdgeS005G024082P02LogH1_exact hBridge32
theorem q11EdgeS005G024082P02LogP0_exact : (q11EdgeS005G024082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G024082P02LogP0 := by
  have hBridge1 : q11EdgeS005G024082P02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G024082P02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G024082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G024082P02LogP1_exact : (q11EdgeS005G024082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G024082P02LogP1 := by
  have hBridge1 : q11EdgeS005G024082P02LogP1 = N3.frac (25072408196261973906529) (885798965155850173863009) := by simp only [q11EdgeS005G024082P02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082P02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G024082P02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082P02LogY = N3.frac (-158342692273) (941168935503) := by simp only [q11EdgeS005G024082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (941168935503 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (941168935503 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (885798965155850173863009 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-158342692273 : Int) * (-158342692273 : Int) * (885798965155850173863009 : Int) = (25072408196261973906529 : Int) * 941168935503 * 941168935503 := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082P02LogY * q11EdgeS005G024082P02LogY) = N3.frac (25072408196261973906529) (885798965155850173863009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P02LogY ^ 2) = (q11EdgeS005G024082P02LogY * q11EdgeS005G024082P02LogY) := pow_two q11EdgeS005G024082P02LogY
  have hBridge10 : (q11EdgeS005G024082P02LogY ^ 2) = N3.frac (25072408196261973906529) (885798965155850173863009) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (885798965155850173863009 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (885798965155850173863009 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (25072408196261973906529 : Int) * (885798965155850173863009 : Int) = (25072408196261973906529 : Int) * 1 * 885798965155850173863009 := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082P02LogP0 * (q11EdgeS005G024082P02LogY ^ 2)) = N3.frac (25072408196261973906529) (885798965155850173863009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (885798965155850173863009 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (885798965155850173863009 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (25072408196261973906529 : Int) * 885798965155850173863009 = (25072408196261973906529 : Int) * 885798965155850173863009 := by decide +kernel
  have hBridge19 : (q11EdgeS005G024082P02LogP0 * (q11EdgeS005G024082P02LogY ^ 2)) = q11EdgeS005G024082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P02LogY ^ 2) 0 q11EdgeS005G024082P02LogP0 q11EdgeS005G024082P02LogP1 q11EdgeS005G024082P02LogP0_exact hBridge19
theorem q11EdgeS005G024082P02LogP2_exact : (q11EdgeS005G024082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G024082P02LogP2 := by
  have hBridge1 : q11EdgeS005G024082P02LogP2 = N3.frac (628625652759984607858460305351070065228827841) (784639806671175070430136124664500133645898534081) := by simp only [q11EdgeS005G024082P02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082P02LogP1 = N3.frac (25072408196261973906529) (885798965155850173863009) := by simp only [q11EdgeS005G024082P02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082P02LogY = N3.frac (-158342692273) (941168935503) := by simp only [q11EdgeS005G024082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (941168935503 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (941168935503 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (885798965155850173863009 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-158342692273 : Int) * (-158342692273 : Int) * (885798965155850173863009 : Int) = (25072408196261973906529 : Int) * 941168935503 * 941168935503 := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082P02LogY * q11EdgeS005G024082P02LogY) = N3.frac (25072408196261973906529) (885798965155850173863009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P02LogY ^ 2) = (q11EdgeS005G024082P02LogY * q11EdgeS005G024082P02LogY) := pow_two q11EdgeS005G024082P02LogY
  have hBridge10 : (q11EdgeS005G024082P02LogY ^ 2) = N3.frac (25072408196261973906529) (885798965155850173863009) := hBridge9.trans hBridge8
  have hInt11 : (885798965155850173863009 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (885798965155850173863009 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (784639806671175070430136124664500133645898534081 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (25072408196261973906529 : Int) * (25072408196261973906529 : Int) * (784639806671175070430136124664500133645898534081 : Int) = (628625652759984607858460305351070065228827841 : Int) * 885798965155850173863009 * 885798965155850173863009 := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082P02LogP1 * (q11EdgeS005G024082P02LogY ^ 2)) = N3.frac (628625652759984607858460305351070065228827841) (784639806671175070430136124664500133645898534081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (784639806671175070430136124664500133645898534081 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (784639806671175070430136124664500133645898534081 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (628625652759984607858460305351070065228827841 : Int) * 784639806671175070430136124664500133645898534081 = (628625652759984607858460305351070065228827841 : Int) * 784639806671175070430136124664500133645898534081 := by decide +kernel
  have hBridge19 : (q11EdgeS005G024082P02LogP1 * (q11EdgeS005G024082P02LogY ^ 2)) = q11EdgeS005G024082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P02LogY ^ 2) 1 q11EdgeS005G024082P02LogP1 q11EdgeS005G024082P02LogP2 q11EdgeS005G024082P02LogP1_exact hBridge19
theorem q11EdgeS005G024082P02LogP3_exact : (q11EdgeS005G024082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G024082P02LogP3 := by
  have hBridge1 : q11EdgeS005G024082P02LogP3 = N3.frac (15761158968639971620902181986355422759709415803959771713814366873889) (695033128769413223010357087792233216425251857581789029279583494011709729) := by simp only [q11EdgeS005G024082P02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082P02LogP2 = N3.frac (628625652759984607858460305351070065228827841) (784639806671175070430136124664500133645898534081) := by simp only [q11EdgeS005G024082P02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082P02LogY = N3.frac (-158342692273) (941168935503) := by simp only [q11EdgeS005G024082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (941168935503 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (941168935503 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (885798965155850173863009 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-158342692273 : Int) * (-158342692273 : Int) * (885798965155850173863009 : Int) = (25072408196261973906529 : Int) * 941168935503 * 941168935503 := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082P02LogY * q11EdgeS005G024082P02LogY) = N3.frac (25072408196261973906529) (885798965155850173863009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P02LogY ^ 2) = (q11EdgeS005G024082P02LogY * q11EdgeS005G024082P02LogY) := pow_two q11EdgeS005G024082P02LogY
  have hBridge10 : (q11EdgeS005G024082P02LogY ^ 2) = N3.frac (25072408196261973906529) (885798965155850173863009) := hBridge9.trans hBridge8
  have hInt11 : (784639806671175070430136124664500133645898534081 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (885798965155850173863009 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (695033128769413223010357087792233216425251857581789029279583494011709729 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (628625652759984607858460305351070065228827841 : Int) * (25072408196261973906529 : Int) * (695033128769413223010357087792233216425251857581789029279583494011709729 : Int) = (15761158968639971620902181986355422759709415803959771713814366873889 : Int) * 784639806671175070430136124664500133645898534081 * 885798965155850173863009 := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082P02LogP2 * (q11EdgeS005G024082P02LogY ^ 2)) = N3.frac (15761158968639971620902181986355422759709415803959771713814366873889) (695033128769413223010357087792233216425251857581789029279583494011709729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (695033128769413223010357087792233216425251857581789029279583494011709729 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (695033128769413223010357087792233216425251857581789029279583494011709729 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (15761158968639971620902181986355422759709415803959771713814366873889 : Int) * 695033128769413223010357087792233216425251857581789029279583494011709729 = (15761158968639971620902181986355422759709415803959771713814366873889 : Int) * 695033128769413223010357087792233216425251857581789029279583494011709729 := by decide +kernel
  have hBridge19 : (q11EdgeS005G024082P02LogP2 * (q11EdgeS005G024082P02LogY ^ 2)) = q11EdgeS005G024082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P02LogY ^ 2) 2 q11EdgeS005G024082P02LogP2 q11EdgeS005G024082P02LogP3 q11EdgeS005G024082P02LogP2_exact hBridge19
theorem q11EdgeS005G024082P02LogP4_exact : (q11EdgeS005G024082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G024082P02LogP4 := by
  have hBridge1 : q11EdgeS005G024082P02LogP4 = N3.frac (395170211307916743827554470516648702615928918456997303294756051054476445079721510816721281) (615659626212978990559152665987588587249250090124985464430843116849183497107843981873984718514561) := by simp only [q11EdgeS005G024082P02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082P02LogP3 = N3.frac (15761158968639971620902181986355422759709415803959771713814366873889) (695033128769413223010357087792233216425251857581789029279583494011709729) := by simp only [q11EdgeS005G024082P02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082P02LogY = N3.frac (-158342692273) (941168935503) := by simp only [q11EdgeS005G024082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (941168935503 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (941168935503 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (885798965155850173863009 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-158342692273 : Int) * (-158342692273 : Int) * (885798965155850173863009 : Int) = (25072408196261973906529 : Int) * 941168935503 * 941168935503 := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082P02LogY * q11EdgeS005G024082P02LogY) = N3.frac (25072408196261973906529) (885798965155850173863009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P02LogY ^ 2) = (q11EdgeS005G024082P02LogY * q11EdgeS005G024082P02LogY) := pow_two q11EdgeS005G024082P02LogY
  have hBridge10 : (q11EdgeS005G024082P02LogY ^ 2) = N3.frac (25072408196261973906529) (885798965155850173863009) := hBridge9.trans hBridge8
  have hInt11 : (695033128769413223010357087792233216425251857581789029279583494011709729 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (885798965155850173863009 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (615659626212978990559152665987588587249250090124985464430843116849183497107843981873984718514561 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (15761158968639971620902181986355422759709415803959771713814366873889 : Int) * (25072408196261973906529 : Int) * (615659626212978990559152665987588587249250090124985464430843116849183497107843981873984718514561 : Int) = (395170211307916743827554470516648702615928918456997303294756051054476445079721510816721281 : Int) * 695033128769413223010357087792233216425251857581789029279583494011709729 * 885798965155850173863009 := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082P02LogP3 * (q11EdgeS005G024082P02LogY ^ 2)) = N3.frac (395170211307916743827554470516648702615928918456997303294756051054476445079721510816721281) (615659626212978990559152665987588587249250090124985464430843116849183497107843981873984718514561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (615659626212978990559152665987588587249250090124985464430843116849183497107843981873984718514561 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (615659626212978990559152665987588587249250090124985464430843116849183497107843981873984718514561 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (395170211307916743827554470516648702615928918456997303294756051054476445079721510816721281 : Int) * 615659626212978990559152665987588587249250090124985464430843116849183497107843981873984718514561 = (395170211307916743827554470516648702615928918456997303294756051054476445079721510816721281 : Int) * 615659626212978990559152665987588587249250090124985464430843116849183497107843981873984718514561 := by decide +kernel
  have hBridge19 : (q11EdgeS005G024082P02LogP3 * (q11EdgeS005G024082P02LogY ^ 2)) = q11EdgeS005G024082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P02LogY ^ 2) 3 q11EdgeS005G024082P02LogP3 q11EdgeS005G024082P02LogP4 q11EdgeS005G024082P02LogP3_exact hBridge19
theorem q11EdgeS005G024082P02LogP5_exact : (q11EdgeS005G024082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G024082P02LogP5 := by
  have hBridge1 : q11EdgeS005G024082P02LogP5 = N3.frac (9907868844915187931627834477103257078474167468832069340947700892718195149560556045309012464620069479318939143649) (545350659787694319189770111691242768822238607155772904792517794265086629803010642887353908973627180762301312809585774049) := by simp only [q11EdgeS005G024082P02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082P02LogP4 = N3.frac (395170211307916743827554470516648702615928918456997303294756051054476445079721510816721281) (615659626212978990559152665987588587249250090124985464430843116849183497107843981873984718514561) := by simp only [q11EdgeS005G024082P02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082P02LogY = N3.frac (-158342692273) (941168935503) := by simp only [q11EdgeS005G024082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (941168935503 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (941168935503 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (885798965155850173863009 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-158342692273 : Int) * (-158342692273 : Int) * (885798965155850173863009 : Int) = (25072408196261973906529 : Int) * 941168935503 * 941168935503 := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082P02LogY * q11EdgeS005G024082P02LogY) = N3.frac (25072408196261973906529) (885798965155850173863009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P02LogY ^ 2) = (q11EdgeS005G024082P02LogY * q11EdgeS005G024082P02LogY) := pow_two q11EdgeS005G024082P02LogY
  have hBridge10 : (q11EdgeS005G024082P02LogY ^ 2) = N3.frac (25072408196261973906529) (885798965155850173863009) := hBridge9.trans hBridge8
  have hInt11 : (615659626212978990559152665987588587249250090124985464430843116849183497107843981873984718514561 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (885798965155850173863009 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (545350659787694319189770111691242768822238607155772904792517794265086629803010642887353908973627180762301312809585774049 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (395170211307916743827554470516648702615928918456997303294756051054476445079721510816721281 : Int) * (25072408196261973906529 : Int) * (545350659787694319189770111691242768822238607155772904792517794265086629803010642887353908973627180762301312809585774049 : Int) = (9907868844915187931627834477103257078474167468832069340947700892718195149560556045309012464620069479318939143649 : Int) * 615659626212978990559152665987588587249250090124985464430843116849183497107843981873984718514561 * 885798965155850173863009 := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082P02LogP4 * (q11EdgeS005G024082P02LogY ^ 2)) = N3.frac (9907868844915187931627834477103257078474167468832069340947700892718195149560556045309012464620069479318939143649) (545350659787694319189770111691242768822238607155772904792517794265086629803010642887353908973627180762301312809585774049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (545350659787694319189770111691242768822238607155772904792517794265086629803010642887353908973627180762301312809585774049 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (545350659787694319189770111691242768822238607155772904792517794265086629803010642887353908973627180762301312809585774049 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (9907868844915187931627834477103257078474167468832069340947700892718195149560556045309012464620069479318939143649 : Int) * 545350659787694319189770111691242768822238607155772904792517794265086629803010642887353908973627180762301312809585774049 = (9907868844915187931627834477103257078474167468832069340947700892718195149560556045309012464620069479318939143649 : Int) * 545350659787694319189770111691242768822238607155772904792517794265086629803010642887353908973627180762301312809585774049 := by decide +kernel
  have hBridge19 : (q11EdgeS005G024082P02LogP4 * (q11EdgeS005G024082P02LogY ^ 2)) = q11EdgeS005G024082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P02LogY ^ 2) 4 q11EdgeS005G024082P02LogP4 q11EdgeS005G024082P02LogP5 q11EdgeS005G024082P02LogP4_exact hBridge19
theorem q11EdgeS005G024082P02LogP6_exact : (q11EdgeS005G024082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G024082P02LogP6 := by
  have hBridge1 : q11EdgeS005G024082P02LogP6 = N3.frac (248414132034740213928505407405587816264750063880379399058038359324267272412115937501571589755445439159693296284522994409001742429984321) (483071050086999742818896833993598422633427049628117856691273365187619518448723129579307016072044907148452872093600271853322011895363369753253441) := by simp only [q11EdgeS005G024082P02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082P02LogP5 = N3.frac (9907868844915187931627834477103257078474167468832069340947700892718195149560556045309012464620069479318939143649) (545350659787694319189770111691242768822238607155772904792517794265086629803010642887353908973627180762301312809585774049) := by simp only [q11EdgeS005G024082P02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082P02LogY = N3.frac (-158342692273) (941168935503) := by simp only [q11EdgeS005G024082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (941168935503 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (941168935503 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (885798965155850173863009 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-158342692273 : Int) * (-158342692273 : Int) * (885798965155850173863009 : Int) = (25072408196261973906529 : Int) * 941168935503 * 941168935503 := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082P02LogY * q11EdgeS005G024082P02LogY) = N3.frac (25072408196261973906529) (885798965155850173863009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P02LogY ^ 2) = (q11EdgeS005G024082P02LogY * q11EdgeS005G024082P02LogY) := pow_two q11EdgeS005G024082P02LogY
  have hBridge10 : (q11EdgeS005G024082P02LogY ^ 2) = N3.frac (25072408196261973906529) (885798965155850173863009) := hBridge9.trans hBridge8
  have hInt11 : (545350659787694319189770111691242768822238607155772904792517794265086629803010642887353908973627180762301312809585774049 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (885798965155850173863009 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (483071050086999742818896833993598422633427049628117856691273365187619518448723129579307016072044907148452872093600271853322011895363369753253441 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9907868844915187931627834477103257078474167468832069340947700892718195149560556045309012464620069479318939143649 : Int) * (25072408196261973906529 : Int) * (483071050086999742818896833993598422633427049628117856691273365187619518448723129579307016072044907148452872093600271853322011895363369753253441 : Int) = (248414132034740213928505407405587816264750063880379399058038359324267272412115937501571589755445439159693296284522994409001742429984321 : Int) * 545350659787694319189770111691242768822238607155772904792517794265086629803010642887353908973627180762301312809585774049 * 885798965155850173863009 := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082P02LogP5 * (q11EdgeS005G024082P02LogY ^ 2)) = N3.frac (248414132034740213928505407405587816264750063880379399058038359324267272412115937501571589755445439159693296284522994409001742429984321) (483071050086999742818896833993598422633427049628117856691273365187619518448723129579307016072044907148452872093600271853322011895363369753253441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (483071050086999742818896833993598422633427049628117856691273365187619518448723129579307016072044907148452872093600271853322011895363369753253441 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (483071050086999742818896833993598422633427049628117856691273365187619518448723129579307016072044907148452872093600271853322011895363369753253441 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (248414132034740213928505407405587816264750063880379399058038359324267272412115937501571589755445439159693296284522994409001742429984321 : Int) * 483071050086999742818896833993598422633427049628117856691273365187619518448723129579307016072044907148452872093600271853322011895363369753253441 = (248414132034740213928505407405587816264750063880379399058038359324267272412115937501571589755445439159693296284522994409001742429984321 : Int) * 483071050086999742818896833993598422633427049628117856691273365187619518448723129579307016072044907148452872093600271853322011895363369753253441 := by decide +kernel
  have hBridge19 : (q11EdgeS005G024082P02LogP5 * (q11EdgeS005G024082P02LogY ^ 2)) = q11EdgeS005G024082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P02LogY ^ 2) 5 q11EdgeS005G024082P02LogP5 q11EdgeS005G024082P02LogP6 q11EdgeS005G024082P02LogP5_exact hBridge19
def q11EdgeS005G024082P02LogPositive : QI := ⟨((-373515783185 : Rat) / 1099511627776), ((-373515782791 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G024082P02LogPositive_exact : logPos q11EdgeS005G024082P02LogArgument q11EdgeS005G024082P02LogK = q11EdgeS005G024082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G024082P02LogArgument q11EdgeS005G024082P02LogK q11EdgeS005G024082P02LogDown q11EdgeS005G024082P02LogUp q11EdgeS005G024082P02LogY q11EdgeS005G024082P02LogH0 q11EdgeS005G024082P02LogP6 q11EdgeS005G024082P02LogPositive
    q11EdgeS005G024082P02LogDown_exact q11EdgeS005G024082P02LogUp_exact q11EdgeS005G024082P02LogY_exact q11EdgeS005G024082P02LogH0_exact q11EdgeS005G024082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G024082P02LogDown = N3.frac (391413121615) (549755813888) := by simp only [q11EdgeS005G024082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G024082P02LogUp = N3.frac (782826243231) (1099511627776) := by simp only [q11EdgeS005G024082P02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G024082P02LogY = N3.frac (-158342692273) (941168935503) := by simp only [q11EdgeS005G024082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G024082P02LogH0 = N3.frac (211975304267365027638474335447373121353701577570192205772529937724773948732045110877159764177106662082696248032489228867468) (209960004018262312888061493001128465996561863754972568345119350792058352474159097511631254954846464593486005431690523008865) := by simp only [q11EdgeS005G024082P02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G024082P02LogP6 = N3.frac (248414132034740213928505407405587816264750063880379399058038359324267272412115937501571589755445439159693296284522994409001742429984321) (483071050086999742818896833993598422633427049628117856691273365187619518448723129579307016072044907148452872093600271853322011895363369753253441) := by simp only [q11EdgeS005G024082P02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (391413121615 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G024082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (941168935503 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-158342692273 : Int) * 1 < (0 : Int) * 941168935503 := by decide +kernel
  have hBridge16 : q11EdgeS005G024082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G024082P02LogY) = N3.frac (158342692273) (941168935503) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-158342692273) (941168935503))
  have hInt18 : (941168935503 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (209960004018262312888061493001128465996561863754972568345119350792058352474159097511631254954846464593486005431690523008865 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (197607833480073543592679552965076963119735461368153250572341893710447999504364284120085164386916841412254203360071845521986800682234095 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-158342692273 : Int) * (211975304267365027638474335447373121353701577570192205772529937724773948732045110877159764177106662082696248032489228867468 : Int) * (197607833480073543592679552965076963119735461368153250572341893710447999504364284120085164386916841412254203360071845521986800682234095 : Int) = (-33564740373082924287921081592951577940720654086671583496102802165833735132565297525576273643352849265658569280340123672748553824674764 : Int) * 941168935503 * 209960004018262312888061493001128465996561863754972568345119350792058352474159097511631254954846464593486005431690523008865 := by decide +kernel
  have hBridge22 : (q11EdgeS005G024082P02LogY * q11EdgeS005G024082P02LogH0) = N3.frac (-33564740373082924287921081592951577940720654086671583496102802165833735132565297525576273643352849265658569280340123672748553824674764) (197607833480073543592679552965076963119735461368153250572341893710447999504364284120085164386916841412254203360071845521986800682234095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (197607833480073543592679552965076963119735461368153250572341893710447999504364284120085164386916841412254203360071845521986800682234095 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (197607833480073543592679552965076963119735461368153250572341893710447999504364284120085164386916841412254203360071845521986800682234095 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-33564740373082924287921081592951577940720654086671583496102802165833735132565297525576273643352849265658569280340123672748553824674764 : Int) * (197607833480073543592679552965076963119735461368153250572341893710447999504364284120085164386916841412254203360071845521986800682234095 : Int) = (-67129480746165848575842163185903155881441308173343166992205604331667470265130595051152547286705698531317138560680247345497107649349528 : Int) * 1 * 197607833480073543592679552965076963119735461368153250572341893710447999504364284120085164386916841412254203360071845521986800682234095 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G024082P02LogY * q11EdgeS005G024082P02LogH0)) = N3.frac (-67129480746165848575842163185903155881441308173343166992205604331667470265130595051152547286705698531317138560680247345497107649349528) (197607833480073543592679552965076963119735461368153250572341893710447999504364284120085164386916841412254203360071845521986800682234095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (941168935503 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (483071050086999742818896833993598422633427049628117856691273365187619518448723129579307016072044907148452872093600271853322011895363369753253441 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (454651465982697943487895901762531931746362438283301635199551658823208440052970217755731116532945817617321864821696782838982490889837446132048528836941815823 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (158342692273 : Int) * (248414132034740213928505407405587816264750063880379399058038359324267272412115937501571589755445439159693296284522994409001742429984321 : Int) * (454651465982697943487895901762531931746362438283301635199551658823208440052970217755731116532945817617321864821696782838982490889837446132048528836941815823 : Int) = (39334562465041261039579520147639486891487383662268007467535633997512252936756736328610250690525896498904659318641238756297062402711814588317851633 : Int) * 941168935503 * 483071050086999742818896833993598422633427049628117856691273365187619518448723129579307016072044907148452872093600271853322011895363369753253441 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G024082P02LogY) * q11EdgeS005G024082P02LogP6) = N3.frac (39334562465041261039579520147639486891487383662268007467535633997512252936756736328610250690525896498904659318641238756297062402711814588317851633) (454651465982697943487895901762531931746362438283301635199551658823208440052970217755731116532945817617321864821696782838982490889837446132048528836941815823) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (941168935503 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (941168935503 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (885798965155850173863009 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-158342692273 : Int) * (-158342692273 : Int) * (885798965155850173863009 : Int) = (25072408196261973906529 : Int) * 941168935503 * 941168935503 := by decide +kernel
  have hBridge37 : (q11EdgeS005G024082P02LogY * q11EdgeS005G024082P02LogY) = N3.frac (25072408196261973906529) (885798965155850173863009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G024082P02LogY ^ 2) = (q11EdgeS005G024082P02LogY * q11EdgeS005G024082P02LogY) := pow_two q11EdgeS005G024082P02LogY
  have hBridge39 : (q11EdgeS005G024082P02LogY ^ 2) = N3.frac (25072408196261973906529) (885798965155850173863009) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (885798965155850173863009 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (885798965155850173863009 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 885798965155850173863009 - (25072408196261973906529 : Int) * 1) * (885798965155850173863009 : Int) = (860726556959588199956480 : Int) * 1 * 885798965155850173863009 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G024082P02LogY ^ 2)) = N3.frac (860726556959588199956480) (885798965155850173863009) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (454651465982697943487895901762531931746362438283301635199551658823208440052970217755731116532945817617321864821696782838982490889837446132048528836941815823 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (885798965155850173863009 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (441782623739084002674510527495891915663372392340194238599484921532551859573436298867016915776872616787031858963610689649786266009269742203724004244125122560 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (860726556959588199956480 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (39334562465041261039579520147639486891487383662268007467535633997512252936756736328610250690525896498904659318641238756297062402711814588317851633 : Int) * 885798965155850173863009 * (441782623739084002674510527495891915663372392340194238599484921532551859573436298867016915776872616787031858963610689649786266009269742203724004244125122560 : Int) = (39334562465041261039579520147639486891487383662268007467535633997512252936756736328610250690525896498904659318641238756297062402711814588317851633 : Int) * 454651465982697943487895901762531931746362438283301635199551658823208440052970217755731116532945817617321864821696782838982490889837446132048528836941815823 * (860726556959588199956480 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G024082P02LogY) * q11EdgeS005G024082P02LogP6) / ((1 : Rat) - (q11EdgeS005G024082P02LogY ^ 2))) = N3.frac (39334562465041261039579520147639486891487383662268007467535633997512252936756736328610250690525896498904659318641238756297062402711814588317851633) (441782623739084002674510527495891915663372392340194238599484921532551859573436298867016915776872616787031858963610689649786266009269742203724004244125122560) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (441782623739084002674510527495891915663372392340194238599484921532551859573436298867016915776872616787031858963610689649786266009269742203724004244125122560 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (220891311869542001337255263747945957831686196170097119299742460766275929786718149433508457888436308393515929481805344824893133004634871101862002122062561280 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (39334562465041261039579520147639486891487383662268007467535633997512252936756736328610250690525896498904659318641238756297062402711814588317851633 : Int) * (220891311869542001337255263747945957831686196170097119299742460766275929786718149433508457888436308393515929481805344824893133004634871101862002122062561280 : Int) = (39334562465041261039579520147639486891487383662268007467535633997512252936756736328610250690525896498904659318641238756297062402711814588317851633 : Int) * 1 * 441782623739084002674510527495891915663372392340194238599484921532551859573436298867016915776872616787031858963610689649786266009269742203724004244125122560 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G024082P02LogY) * q11EdgeS005G024082P02LogP6) / ((1 : Rat) - (q11EdgeS005G024082P02LogY ^ 2)))) = N3.frac (39334562465041261039579520147639486891487383662268007467535633997512252936756736328610250690525896498904659318641238756297062402711814588317851633) (220891311869542001337255263747945957831686196170097119299742460766275929786718149433508457888436308393515929481805344824893133004634871101862002122062561280) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge61 : (q11EdgeS005G024082P02LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G024082P02LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge62 : (q11EdgeS005G024082P02LogK : Rat) = N3.frac (0) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G024082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((782826243231 : Int) * 549755813888 - (391413121615 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge71 : (q11EdgeS005G024082P02LogUp - q11EdgeS005G024082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (782826243230 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (391413121615 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 549755813888 * (782826243230 : Int) = (1 : Int) * 1099511627776 * (391413121615 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G024082P02LogUp - q11EdgeS005G024082P02LogDown) / q11EdgeS005G024082P02LogDown) = N3.frac (1) (782826243230) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (197607833480073543592679552965076963119735461368153250572341893710447999504364284120085164386916841412254203360071845521986800682234095 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (220891311869542001337255263747945957831686196170097119299742460766275929786718149433508457888436308393515929481805344824893133004634871101862002122062561280 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (3401726202790946820593731061718367750607967421019495637216033895800649318715459501276030251481919149260145314019802310303354248271377014968674832679763443712 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-67129480746165848575842163185903155881441308173343166992205604331667470265130595051152547286705698531317138560680247345497107649349528 : Int) * 220891311869542001337255263747945957831686196170097119299742460766275929786718149433508457888436308393515929481805344824893133004634871101862002122062561280 - (39334562465041261039579520147639486891487383662268007467535633997512252936756736328610250690525896498904659318641238756297062402711814588317851633 : Int) * 197607833480073543592679552965076963119735461368153250572341893710447999504364284120085164386916841412254203360071845521986800682234095) * (3401726202790946820593731061718367750607967421019495637216033895800649318715459501276030251481919149260145314019802310303354248271377014968674832679763443712 : Int) = (-1155602537268398234816207389067208975013859003827255470460474125498867137193178032393357699877382615875568908935150372215648977459883123914463517049493085977 : Int) * 197607833480073543592679552965076963119735461368153250572341893710447999504364284120085164386916841412254203360071845521986800682234095 * 220891311869542001337255263747945957831686196170097119299742460766275929786718149433508457888436308393515929481805344824893133004634871101862002122062561280 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G024082P02LogY * q11EdgeS005G024082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G024082P02LogY) * q11EdgeS005G024082P02LogP6) / ((1 : Rat) - (q11EdgeS005G024082P02LogY ^ 2))))) = N3.frac (-1155602537268398234816207389067208975013859003827255470460474125498867137193178032393357699877382615875568908935150372215648977459883123914463517049493085977) (3401726202790946820593731061718367750607967421019495637216033895800649318715459501276030251481919149260145314019802310303354248271377014968674832679763443712) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G024082P02LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (3401726202790946820593731061718367750607967421019495637216033895800649318715459501276030251481919149260145314019802310303354248271377014968674832679763443712 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (3401726202790946820593731061718367750607967421019495637216033895800649318715459501276030251481919149260145314019802310303354248271377014968674832679763443712 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-1155602537268398234816207389067208975013859003827255470460474125498867137193178032393357699877382615875568908935150372215648977459883123914463517049493085977 : Int) * 1 + (0 : Int) * 3401726202790946820593731061718367750607967421019495637216033895800649318715459501276030251481919149260145314019802310303354248271377014968674832679763443712) * (3401726202790946820593731061718367750607967421019495637216033895800649318715459501276030251481919149260145314019802310303354248271377014968674832679763443712 : Int) = (-1155602537268398234816207389067208975013859003827255470460474125498867137193178032393357699877382615875568908935150372215648977459883123914463517049493085977 : Int) * 3401726202790946820593731061718367750607967421019495637216033895800649318715459501276030251481919149260145314019802310303354248271377014968674832679763443712 * 1 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G024082P02LogY * q11EdgeS005G024082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G024082P02LogY) * q11EdgeS005G024082P02LogP6) / ((1 : Rat) - (q11EdgeS005G024082P02LogY ^ 2))))) + ((q11EdgeS005G024082P02LogK : Rat) * L2.lo)) = N3.frac (-1155602537268398234816207389067208975013859003827255470460474125498867137193178032393357699877382615875568908935150372215648977459883123914463517049493085977) (3401726202790946820593731061718367750607967421019495637216033895800649318715459501276030251481919149260145314019802310303354248271377014968674832679763443712) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (197607833480073543592679552965076963119735461368153250572341893710447999504364284120085164386916841412254203360071845521986800682234095 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (220891311869542001337255263747945957831686196170097119299742460766275929786718149433508457888436308393515929481805344824893133004634871101862002122062561280 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (5669543671318244700989551769530612917679945701699159395360056493001082197859099168793383752469865248766908856699670517172257080452295024947791387799605739520 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-67129480746165848575842163185903155881441308173343166992205604331667470265130595051152547286705698531317138560680247345497107649349528 : Int) * 220891311869542001337255263747945957831686196170097119299742460766275929786718149433508457888436308393515929481805344824893133004634871101862002122062561280 + (39334562465041261039579520147639486891487383662268007467535633997512252936756736328610250690525896498904659318641238756297062402711814588317851633 : Int) * 197607833480073543592679552965076963119735461368153250572341893710447999504364284120085164386916841412254203360071845521986800682234095) * (5669543671318244700989551769530612917679945701699159395360056493001082197859099168793383752469865248766908856699670517172257080452295024947791387799605739520 : Int) = (-1926004226761489518154894248413599590777604679282406756104365825831282683449667736568750368260311491012285494614811442002498039609889336518232712882172092801 : Int) * 197607833480073543592679552965076963119735461368153250572341893710447999504364284120085164386916841412254203360071845521986800682234095 * 220891311869542001337255263747945957831686196170097119299742460766275929786718149433508457888436308393515929481805344824893133004634871101862002122062561280 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G024082P02LogY * q11EdgeS005G024082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G024082P02LogY) * q11EdgeS005G024082P02LogP6) / ((1 : Rat) - (q11EdgeS005G024082P02LogY ^ 2))))) = N3.frac (-1926004226761489518154894248413599590777604679282406756104365825831282683449667736568750368260311491012285494614811442002498039609889336518232712882172092801) (5669543671318244700989551769530612917679945701699159395360056493001082197859099168793383752469865248766908856699670517172257080452295024947791387799605739520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (5669543671318244700989551769530612917679945701699159395360056493001082197859099168793383752469865248766908856699670517172257080452295024947791387799605739520 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (782826243230 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (5669543671318244700989551769530612917679945701699159395360056493001082197859099168793383752469865248766908856699670517172257080452295024947791387799605739520 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-1926004226761489518154894248413599590777604679282406756104365825831282683449667736568750368260311491012285494614811442002498039609889336518232712882172092801 : Int) * 782826243230 + (1 : Int) * 5669543671318244700989551769530612917679945701699159395360056493001082197859099168793383752469865248766908856699670517172257080452295024947791387799605739520) * (5669543671318244700989551769530612917679945701699159395360056493001082197859099168793383752469865248766908856699670517172257080452295024947791387799605739520 : Int) = (-1926004226754247114466528767987740271097665219982376787560385541013155308809735301356975487752013098113925245235506906475500348826083065731042390311580885377 : Int) * 5669543671318244700989551769530612917679945701699159395360056493001082197859099168793383752469865248766908856699670517172257080452295024947791387799605739520 * 782826243230 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G024082P02LogY * q11EdgeS005G024082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G024082P02LogY) * q11EdgeS005G024082P02LogP6) / ((1 : Rat) - (q11EdgeS005G024082P02LogY ^ 2))))) + ((q11EdgeS005G024082P02LogUp - q11EdgeS005G024082P02LogDown) / q11EdgeS005G024082P02LogDown)) = N3.frac (-1926004226754247114466528767987740271097665219982376787560385541013155308809735301356975487752013098113925245235506906475500348826083065731042390311580885377) (5669543671318244700989551769530612917679945701699159395360056493001082197859099168793383752469865248766908856699670517172257080452295024947791387799605739520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G024082P02LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (5669543671318244700989551769530612917679945701699159395360056493001082197859099168793383752469865248766908856699670517172257080452295024947791387799605739520 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (5669543671318244700989551769530612917679945701699159395360056493001082197859099168793383752469865248766908856699670517172257080452295024947791387799605739520 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-1926004226754247114466528767987740271097665219982376787560385541013155308809735301356975487752013098113925245235506906475500348826083065731042390311580885377 : Int) * 1 + (0 : Int) * 5669543671318244700989551769530612917679945701699159395360056493001082197859099168793383752469865248766908856699670517172257080452295024947791387799605739520) * (5669543671318244700989551769530612917679945701699159395360056493001082197859099168793383752469865248766908856699670517172257080452295024947791387799605739520 : Int) = (-1926004226754247114466528767987740271097665219982376787560385541013155308809735301356975487752013098113925245235506906475500348826083065731042390311580885377 : Int) * 5669543671318244700989551769530612917679945701699159395360056493001082197859099168793383752469865248766908856699670517172257080452295024947791387799605739520 * 1 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G024082P02LogY * q11EdgeS005G024082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G024082P02LogY) * q11EdgeS005G024082P02LogP6) / ((1 : Rat) - (q11EdgeS005G024082P02LogY ^ 2))))) + ((q11EdgeS005G024082P02LogUp - q11EdgeS005G024082P02LogDown) / q11EdgeS005G024082P02LogDown)) + ((q11EdgeS005G024082P02LogK : Rat) * L2.hi)) = N3.frac (-1926004226754247114466528767987740271097665219982376787560385541013155308809735301356975487752013098113925245235506906475500348826083065731042390311580885377) (5669543671318244700989551769530612917679945701699159395360056493001082197859099168793383752469865248766908856699670517172257080452295024947791387799605739520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (3401726202790946820593731061718367750607967421019495637216033895800649318715459501276030251481919149260145314019802310303354248271377014968674832679763443712 : Nat) := by decide +kernel
  have hInt114 : (-373515783185 : Int) * 3401726202790946820593731061718367750607967421019495637216033895800649318715459501276030251481919149260145314019802310303354248271377014968674832679763443712 ≤ (-1155602537268398234816207389067208975013859003827255470460474125498867137193178032393357699877382615875568908935150372215648977459883123914463517049493085977 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (-1155602537268398234816207389067208975013859003827255470460474125498867137193178032393357699877382615875568908935150372215648977459883123914463517049493085977 : Int) * 1099511627776 < ((-373515783185 : Int)+1) * 3401726202790946820593731061718367750607967421019495637216033895800649318715459501276030251481919149260145314019802310303354248271377014968674832679763443712 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G024082P02LogY * q11EdgeS005G024082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G024082P02LogY) * q11EdgeS005G024082P02LogP6) / ((1 : Rat) - (q11EdgeS005G024082P02LogY ^ 2))))) + ((q11EdgeS005G024082P02LogK : Rat) * L2.lo))) = N3.frac (-373515783185) 1099511627776 := root129_rdn_cert (-373515783185 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (5669543671318244700989551769530612917679945701699159395360056493001082197859099168793383752469865248766908856699670517172257080452295024947791387799605739520 : Nat) := by decide +kernel
  have hInt118 : ((-373515782791 : Int)-1) * 5669543671318244700989551769530612917679945701699159395360056493001082197859099168793383752469865248766908856699670517172257080452295024947791387799605739520 < (-1926004226754247114466528767987740271097665219982376787560385541013155308809735301356975487752013098113925245235506906475500348826083065731042390311580885377 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (-1926004226754247114466528767987740271097665219982376787560385541013155308809735301356975487752013098113925245235506906475500348826083065731042390311580885377 : Int) * 1099511627776 ≤ (-373515782791 : Int) * 5669543671318244700989551769530612917679945701699159395360056493001082197859099168793383752469865248766908856699670517172257080452295024947791387799605739520 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G024082P02LogY * q11EdgeS005G024082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G024082P02LogY) * q11EdgeS005G024082P02LogP6) / ((1 : Rat) - (q11EdgeS005G024082P02LogY ^ 2))))) + ((q11EdgeS005G024082P02LogUp - q11EdgeS005G024082P02LogDown) / q11EdgeS005G024082P02LogDown)) + ((q11EdgeS005G024082P02LogK : Rat) * L2.hi))) = N3.frac (-373515782791) 1099511627776 := root129_rup_cert (-373515782791 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G024082P02LogPositive.lo = N3.frac (-373515783185) (1099511627776) := by simp only [q11EdgeS005G024082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G024082P02LogPositive.hi = N3.frac (-373515782791) (1099511627776) := by simp only [q11EdgeS005G024082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (-373515783185 : Int) * 1099511627776 = (-373515783185 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G024082P02LogY * q11EdgeS005G024082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G024082P02LogY) * q11EdgeS005G024082P02LogP6) / ((1 : Rat) - (q11EdgeS005G024082P02LogY ^ 2))))) + ((q11EdgeS005G024082P02LogK : Rat) * L2.lo))) = q11EdgeS005G024082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (-373515782791 : Int) * 1099511627776 = (-373515782791 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G024082P02LogY * q11EdgeS005G024082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G024082P02LogY) * q11EdgeS005G024082P02LogP6) / ((1 : Rat) - (q11EdgeS005G024082P02LogY ^ 2))))) + ((q11EdgeS005G024082P02LogUp - q11EdgeS005G024082P02LogDown) / q11EdgeS005G024082P02LogDown)) + ((q11EdgeS005G024082P02LogK : Rat) * L2.hi))) = q11EdgeS005G024082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G024082P02LogValue : QI := ⟨((-373515783185 : Rat) / 1099511627776), ((-373515782791 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G024082P02LogValue_exact : logI q11EdgeS005G024082P02LogArgument = q11EdgeS005G024082P02LogValue := by
  refine q11LogI082_exact q11EdgeS005G024082P02LogArgument q11EdgeS005G024082P02LogK q11EdgeS005G024082P02LogPositive q11EdgeS005G024082P02LogValue q11EdgeS005G024082P02LogK_exact q11EdgeS005G024082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G024082P02LogArgument = N3.frac (936322197120630716131013275017122577198183161) (1315103002718749470738998702472264354025000000) := by simp only [q11EdgeS005G024082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1315103002718749470738998702472264354025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1315103002718749470738998702472264354025000000 < (936322197120630716131013275017122577198183161 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G024082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G024082P02LogPositive.lo = N3.frac (-373515783185) (1099511627776) := by simp only [q11EdgeS005G024082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G024082P02LogPositive.hi = N3.frac (-373515782791) (1099511627776) := by simp only [q11EdgeS005G024082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G024082P02LogValue.lo = N3.frac (-373515783185) (1099511627776) := by simp only [q11EdgeS005G024082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G024082P02LogValue.hi = N3.frac (-373515782791) (1099511627776) := by simp only [q11EdgeS005G024082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-373515783185 : Int) * 1099511627776 = (-373515783185 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G024082P02LogPositive.lo = q11EdgeS005G024082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-373515782791 : Int) * 1099511627776 = (-373515782791 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G024082P02LogPositive.hi = q11EdgeS005G024082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G024082P02AtanMagnitude : Rat := ((10796079668924710493131 : Rat) / 28631571051950000000000)
def q11EdgeS005G024082P02AtanReduced : Rat := ((10796079668924710493131 : Rat) / 28631571051950000000000)
def q11EdgeS005G024082P02AtanRatio : Rat := ((-7039411714100579013738 : Rat) / 68059221772824710493131)
def q11EdgeS005G024082P02AtanDown : Rat := ((-113723237363 : Rat) / 1099511627776)
def q11EdgeS005G024082P02AtanUp : Rat := ((-56861618681 : Rat) / 549755813888)
def q11EdgeS005G024082P02AtanIndex : Nat := 2
theorem q11EdgeS005G024082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G024082P02AtanArgument = q11EdgeS005G024082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS005G024082P02AtanArgument = N3.frac (-10796079668924710493131) (28631571051950000000000) := by simp only [q11EdgeS005G024082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (28631571051950000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-10796079668924710493131 : Int) * 1 < (0 : Int) * 28631571051950000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G024082P02AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G024082P02AtanArgument) = N3.frac (10796079668924710493131) (28631571051950000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-10796079668924710493131) (28631571051950000000000))
  have hBridge8 : q11EdgeS005G024082P02AtanMagnitude = N3.frac (10796079668924710493131) (28631571051950000000000) := by simp only [q11EdgeS005G024082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (28631571051950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (28631571051950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (10796079668924710493131 : Int) * 28631571051950000000000 = (10796079668924710493131 : Int) * 28631571051950000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G024082P02AtanArgument) = q11EdgeS005G024082P02AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G024082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS005G024082P02AtanMagnitude = q11EdgeS005G024082P02AtanReduced := by
  have hBridge1 : q11EdgeS005G024082P02AtanMagnitude = N3.frac (10796079668924710493131) (28631571051950000000000) := by simp only [q11EdgeS005G024082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (28631571051950000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (10796079668924710493131 : Int) * 1 ≤ (1 : Int) * 28631571051950000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G024082P02AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G024082P02AtanReduced = N3.frac (10796079668924710493131) (28631571051950000000000) := by simp only [q11EdgeS005G024082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (28631571051950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (28631571051950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (10796079668924710493131 : Int) * 28631571051950000000000 = (10796079668924710493131 : Int) * 28631571051950000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G024082P02AtanMagnitude = q11EdgeS005G024082P02AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G024082P02AtanIndex_exact : atIdx q11EdgeS005G024082P02AtanReduced = q11EdgeS005G024082P02AtanIndex := by
  have hBridge1 : q11EdgeS005G024082P02AtanReduced = N3.frac (10796079668924710493131) (28631571051950000000000) := by simp only [q11EdgeS005G024082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (28631571051950000000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 28631571051950000000000 ≤ (10796079668924710493131 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G024082P02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (28631571051950000000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 28631571051950000000000 ≤ (10796079668924710493131 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G024082P02AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (28631571051950000000000 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (10796079668924710493131 : Int) * 8 < (5 : Int) * 28631571051950000000000 := by decide +kernel
  have hBridge37 : q11EdgeS005G024082P02AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G024082P02AtanIndex]
theorem q11EdgeS005G024082P02AtanRatio_exact : (q11EdgeS005G024082P02AtanReduced - (q11EdgeS005G024082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS005G024082P02AtanReduced * ((q11EdgeS005G024082P02AtanIndex : Rat) / 4)) = q11EdgeS005G024082P02AtanRatio := by
  have hBridge1 : q11EdgeS005G024082P02AtanReduced = N3.frac (10796079668924710493131) (28631571051950000000000) := by simp only [q11EdgeS005G024082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G024082P02AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G024082P02AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G024082P02AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G024082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (28631571051950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (28631571051950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((10796079668924710493131 : Int) * 2 - (1 : Int) * 28631571051950000000000) * (28631571051950000000000 : Int) = (-3519705857050289506869 : Int) * 28631571051950000000000 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G024082P02AtanReduced - ((q11EdgeS005G024082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (-3519705857050289506869) (28631571051950000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (28631571051950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (57263142103900000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (10796079668924710493131 : Int) * (1 : Int) * (57263142103900000000000 : Int) = (10796079668924710493131 : Int) * 28631571051950000000000 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G024082P02AtanReduced * ((q11EdgeS005G024082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (10796079668924710493131) (57263142103900000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (57263142103900000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (57263142103900000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 57263142103900000000000 + (10796079668924710493131 : Int) * 1) * (57263142103900000000000 : Int) = (68059221772824710493131 : Int) * 1 * 57263142103900000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G024082P02AtanReduced * ((q11EdgeS005G024082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (68059221772824710493131) (57263142103900000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (28631571051950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (57263142103900000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (68059221772824710493131 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (68059221772824710493131 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-3519705857050289506869 : Int) * 57263142103900000000000 * (68059221772824710493131 : Int) = (-7039411714100579013738 : Int) * 28631571051950000000000 * (68059221772824710493131 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G024082P02AtanReduced - ((q11EdgeS005G024082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G024082P02AtanReduced * ((q11EdgeS005G024082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-7039411714100579013738) (68059221772824710493131) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G024082P02AtanRatio = N3.frac (-7039411714100579013738) (68059221772824710493131) := by simp only [q11EdgeS005G024082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (68059221772824710493131 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (68059221772824710493131 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-7039411714100579013738 : Int) * 68059221772824710493131 = (-7039411714100579013738 : Int) * 68059221772824710493131 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G024082P02AtanReduced - ((q11EdgeS005G024082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G024082P02AtanReduced * ((q11EdgeS005G024082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G024082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G024082P02AtanDown_exact : rdn q11EdgeS005G024082P02AtanRatio = q11EdgeS005G024082P02AtanDown := by
  have hBridge1 : q11EdgeS005G024082P02AtanRatio = N3.frac (-7039411714100579013738) (68059221772824710493131) := by simp only [q11EdgeS005G024082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (68059221772824710493131 : Nat) := by decide +kernel
  have hInt3 : (-113723237363 : Int) * 68059221772824710493131 ≤ (-7039411714100579013738 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-7039411714100579013738 : Int) * 1099511627776 < ((-113723237363 : Int)+1) * 68059221772824710493131 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G024082P02AtanRatio) = N3.frac (-113723237363) 1099511627776 := root129_rdn_cert (-113723237363 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G024082P02AtanDown = N3.frac (-113723237363) (1099511627776) := by simp only [q11EdgeS005G024082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-113723237363 : Int) * 1099511627776 = (-113723237363 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G024082P02AtanRatio) = q11EdgeS005G024082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G024082P02AtanUp_exact : rup q11EdgeS005G024082P02AtanRatio = q11EdgeS005G024082P02AtanUp := by
  have hBridge1 : q11EdgeS005G024082P02AtanRatio = N3.frac (-7039411714100579013738) (68059221772824710493131) := by simp only [q11EdgeS005G024082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (68059221772824710493131 : Nat) := by decide +kernel
  have hInt3 : ((-113723237362 : Int)-1) * 68059221772824710493131 < (-7039411714100579013738 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-7039411714100579013738 : Int) * 1099511627776 ≤ (-113723237362 : Int) * 68059221772824710493131 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G024082P02AtanRatio) = N3.frac (-113723237362) 1099511627776 := root129_rup_cert (-113723237362 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G024082P02AtanUp = N3.frac (-56861618681) (549755813888) := by simp only [q11EdgeS005G024082P02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-113723237362 : Int) * 549755813888 = (-56861618681 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G024082P02AtanRatio) = q11EdgeS005G024082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G024082P02AtanH0 : Rat := ((8915792585494788015500529907807702946618301929648861998480090448421021621030287330585724911643453756330967145551519194487213 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G024082P02AtanH1 : Rat := ((2451349575155450114162359251241374083847155414270793836680676998176810965944517892954079322635696283 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G024082P02AtanH2 : Rat := ((1215145910195613693441932092345795159830690459848176441010203765080788370013 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G024082P02AtanH3 : Rat := ((143495304047823445545863449281258571586857126216879 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G024082P02AtanH4 : Rat := ((13181787243314029769024015 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G024082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G024082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G024082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G024082P02AtanP1 : Rat := ((12932974716321239193769 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G024082P02AtanP2 : Rat := ((167261835013004437397708598108821357128425361 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G024082P02AtanP3 : Rat := ((2163193083228680977088271176777251370767208569596956259960132775609 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G024082P02AtanP4 : Rat := ((27976521451917517124735845221948901736082615058541069796502314309180049130962827347980321 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G024082P02AtanP5 : Rat := ((361819644588268013887380820934592948322918601495886699203538608194913742447203650005593132910537778728517819849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G024082P02AtanP6 : Rat := ((4679404315328407104754354369347687200892302872273829511009613798136565187799019237455487460091563372615547608705525120260642345320881 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G024082P02AtanH6_exact : hsum (-q11EdgeS005G024082P02AtanDown ^ 2) 6 0 = q11EdgeS005G024082P02AtanH6 := by
  have hBridge1 : q11EdgeS005G024082P02AtanDown = N3.frac (-113723237363) (1099511627776) := by simp only [q11EdgeS005G024082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-113723237363 : Int) * (-113723237363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12932974716321239193769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G024082P02AtanDown * q11EdgeS005G024082P02AtanDown) = N3.frac (12932974716321239193769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P02AtanDown ^ 2) = (q11EdgeS005G024082P02AtanDown * q11EdgeS005G024082P02AtanDown) := pow_two q11EdgeS005G024082P02AtanDown
  have hBridge8 : (q11EdgeS005G024082P02AtanDown ^ 2) = N3.frac (12932974716321239193769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082P02AtanDown ^ 2)) = N3.frac (-12932974716321239193769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12932974716321239193769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082P02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G024082P02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G024082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G024082P02AtanH5_exact : hsum (-q11EdgeS005G024082P02AtanDown ^ 2) 5 1 = q11EdgeS005G024082P02AtanH5 := by
  have hBridge1 : q11EdgeS005G024082P02AtanDown = N3.frac (-113723237363) (1099511627776) := by simp only [q11EdgeS005G024082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-113723237363 : Int) * (-113723237363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12932974716321239193769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G024082P02AtanDown * q11EdgeS005G024082P02AtanDown) = N3.frac (12932974716321239193769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P02AtanDown ^ 2) = (q11EdgeS005G024082P02AtanDown * q11EdgeS005G024082P02AtanDown) := pow_two q11EdgeS005G024082P02AtanDown
  have hBridge8 : (q11EdgeS005G024082P02AtanDown ^ 2) = N3.frac (12932974716321239193769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082P02AtanDown ^ 2)) = N3.frac (-12932974716321239193769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12932974716321239193769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082P02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G024082P02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G024082P02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G024082P02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-12932974716321239193769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G024082P02AtanDown ^ 2)) * q11EdgeS005G024082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G024082P02AtanDown ^ 2)) * q11EdgeS005G024082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G024082P02AtanDown ^ 2)) * q11EdgeS005G024082P02AtanH6)) = q11EdgeS005G024082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G024082P02AtanDown ^ 2) 5 0 q11EdgeS005G024082P02AtanH6 q11EdgeS005G024082P02AtanH5 q11EdgeS005G024082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_74972870cc360698 : q11EdgeS005G024082P02AtanH4 = N3.frac (13181787243314029769024015) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G024082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P02AtanH4_exact : hsum (-q11EdgeS005G024082P02AtanDown ^ 2) 4 2 = q11EdgeS005G024082P02AtanH4 := by
  have hBridge1 : q11EdgeS005G024082P02AtanDown = N3.frac (-113723237363) (1099511627776) := by simp only [q11EdgeS005G024082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-113723237363 : Int) * (-113723237363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12932974716321239193769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G024082P02AtanDown * q11EdgeS005G024082P02AtanDown) = N3.frac (12932974716321239193769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P02AtanDown ^ 2) = (q11EdgeS005G024082P02AtanDown * q11EdgeS005G024082P02AtanDown) := pow_two q11EdgeS005G024082P02AtanDown
  have hBridge8 : (q11EdgeS005G024082P02AtanDown ^ 2) = N3.frac (12932974716321239193769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082P02AtanDown ^ 2)) = N3.frac (-12932974716321239193769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12932974716321239193769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082P02AtanH4 = N3.frac (13181787243314029769024015) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_74972870cc360698
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G024082P02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G024082P02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-12932974716321239193769 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-12932974716321239193769 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G024082P02AtanDown ^ 2)) * q11EdgeS005G024082P02AtanH5) = N3.frac (-12932974716321239193769) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-12932974716321239193769 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13181787243314029769024015 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G024082P02AtanDown ^ 2)) * q11EdgeS005G024082P02AtanH5)) = N3.frac (13181787243314029769024015) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13181787243314029769024015 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13181787243314029769024015 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G024082P02AtanDown ^ 2)) * q11EdgeS005G024082P02AtanH5)) = q11EdgeS005G024082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G024082P02AtanDown ^ 2) 4 1 q11EdgeS005G024082P02AtanH5 q11EdgeS005G024082P02AtanH4 q11EdgeS005G024082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4b81824bcc2732a7 : q11EdgeS005G024082P02AtanH3 = N3.frac (143495304047823445545863449281258571586857126216879) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G024082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P02AtanH3_exact : hsum (-q11EdgeS005G024082P02AtanDown ^ 2) 3 3 = q11EdgeS005G024082P02AtanH3 := by
  have hBridge1 : q11EdgeS005G024082P02AtanDown = N3.frac (-113723237363) (1099511627776) := by simp only [q11EdgeS005G024082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-113723237363 : Int) * (-113723237363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12932974716321239193769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G024082P02AtanDown * q11EdgeS005G024082P02AtanDown) = N3.frac (12932974716321239193769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P02AtanDown ^ 2) = (q11EdgeS005G024082P02AtanDown * q11EdgeS005G024082P02AtanDown) := pow_two q11EdgeS005G024082P02AtanDown
  have hBridge8 : (q11EdgeS005G024082P02AtanDown ^ 2) = N3.frac (12932974716321239193769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082P02AtanDown ^ 2)) = N3.frac (-12932974716321239193769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12932974716321239193769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082P02AtanH3 = N3.frac (143495304047823445545863449281258571586857126216879) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4b81824bcc2732a7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G024082P02AtanH4 = N3.frac (13181787243314029769024015) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_74972870cc360698
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-12932974716321239193769 : Int) * (13181787243314029769024015 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-170479721133706193757335593950492479868599362535 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G024082P02AtanDown ^ 2)) * q11EdgeS005G024082P02AtanH4) = N3.frac (-170479721133706193757335593950492479868599362535) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-170479721133706193757335593950492479868599362535 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143495304047823445545863449281258571586857126216879 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G024082P02AtanDown ^ 2)) * q11EdgeS005G024082P02AtanH4)) = N3.frac (143495304047823445545863449281258571586857126216879) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143495304047823445545863449281258571586857126216879 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143495304047823445545863449281258571586857126216879 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G024082P02AtanDown ^ 2)) * q11EdgeS005G024082P02AtanH4)) = q11EdgeS005G024082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G024082P02AtanDown ^ 2) 3 2 q11EdgeS005G024082P02AtanH4 q11EdgeS005G024082P02AtanH3 q11EdgeS005G024082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_dc9c838939320578 : q11EdgeS005G024082P02AtanH2 = N3.frac (1215145910195613693441932092345795159830690459848176441010203765080788370013) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G024082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P02AtanH2_exact : hsum (-q11EdgeS005G024082P02AtanDown ^ 2) 2 4 = q11EdgeS005G024082P02AtanH2 := by
  have hBridge1 : q11EdgeS005G024082P02AtanDown = N3.frac (-113723237363) (1099511627776) := by simp only [q11EdgeS005G024082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-113723237363 : Int) * (-113723237363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12932974716321239193769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G024082P02AtanDown * q11EdgeS005G024082P02AtanDown) = N3.frac (12932974716321239193769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P02AtanDown ^ 2) = (q11EdgeS005G024082P02AtanDown * q11EdgeS005G024082P02AtanDown) := pow_two q11EdgeS005G024082P02AtanDown
  have hBridge8 : (q11EdgeS005G024082P02AtanDown ^ 2) = N3.frac (12932974716321239193769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082P02AtanDown ^ 2)) = N3.frac (-12932974716321239193769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12932974716321239193769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082P02AtanH2 = N3.frac (1215145910195613693441932092345795159830690459848176441010203765080788370013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_dc9c838939320578
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G024082P02AtanH3 = N3.frac (143495304047823445545863449281258571586857126216879) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4b81824bcc2732a7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-12932974716321239193769 : Int) * (143495304047823445545863449281258571586857126216879 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1855821139161329391858615133809474327551176137325499393613866482999426951 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G024082P02AtanDown ^ 2)) * q11EdgeS005G024082P02AtanH3) = N3.frac (-1855821139161329391858615133809474327551176137325499393613866482999426951) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1855821139161329391858615133809474327551176137325499393613866482999426951 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1215145910195613693441932092345795159830690459848176441010203765080788370013 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G024082P02AtanDown ^ 2)) * q11EdgeS005G024082P02AtanH3)) = N3.frac (1215145910195613693441932092345795159830690459848176441010203765080788370013) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1215145910195613693441932092345795159830690459848176441010203765080788370013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1215145910195613693441932092345795159830690459848176441010203765080788370013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G024082P02AtanDown ^ 2)) * q11EdgeS005G024082P02AtanH3)) = q11EdgeS005G024082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G024082P02AtanDown ^ 2) 2 3 q11EdgeS005G024082P02AtanH3 q11EdgeS005G024082P02AtanH2 q11EdgeS005G024082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b0e035154d32fce7 : q11EdgeS005G024082P02AtanH1 = N3.frac (2451349575155450114162359251241374083847155414270793836680676998176810965944517892954079322635696283) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G024082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P02AtanH1_exact : hsum (-q11EdgeS005G024082P02AtanDown ^ 2) 1 5 = q11EdgeS005G024082P02AtanH1 := by
  have hBridge1 : q11EdgeS005G024082P02AtanDown = N3.frac (-113723237363) (1099511627776) := by simp only [q11EdgeS005G024082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-113723237363 : Int) * (-113723237363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12932974716321239193769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G024082P02AtanDown * q11EdgeS005G024082P02AtanDown) = N3.frac (12932974716321239193769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P02AtanDown ^ 2) = (q11EdgeS005G024082P02AtanDown * q11EdgeS005G024082P02AtanDown) := pow_two q11EdgeS005G024082P02AtanDown
  have hBridge8 : (q11EdgeS005G024082P02AtanDown ^ 2) = N3.frac (12932974716321239193769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082P02AtanDown ^ 2)) = N3.frac (-12932974716321239193769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12932974716321239193769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082P02AtanH1 = N3.frac (2451349575155450114162359251241374083847155414270793836680676998176810965944517892954079322635696283) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b0e035154d32fce7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G024082P02AtanH2 = N3.frac (1215145910195613693441932092345795159830690459848176441010203765080788370013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_dc9c838939320578
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-12932974716321239193769 : Int) * (1215145910195613693441932092345795159830690459848176441010203765080788370013 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-15715451333201031003890819384458608518968309051140112608156058857852817332121942322441887776048997 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G024082P02AtanDown ^ 2)) * q11EdgeS005G024082P02AtanH2) = N3.frac (-15715451333201031003890819384458608518968309051140112608156058857852817332121942322441887776048997) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-15715451333201031003890819384458608518968309051140112608156058857852817332121942322441887776048997 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2451349575155450114162359251241374083847155414270793836680676998176810965944517892954079322635696283 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G024082P02AtanDown ^ 2)) * q11EdgeS005G024082P02AtanH2)) = N3.frac (2451349575155450114162359251241374083847155414270793836680676998176810965944517892954079322635696283) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2451349575155450114162359251241374083847155414270793836680676998176810965944517892954079322635696283 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2451349575155450114162359251241374083847155414270793836680676998176810965944517892954079322635696283 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G024082P02AtanDown ^ 2)) * q11EdgeS005G024082P02AtanH2)) = q11EdgeS005G024082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G024082P02AtanDown ^ 2) 1 4 q11EdgeS005G024082P02AtanH2 q11EdgeS005G024082P02AtanH1 q11EdgeS005G024082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1509de6e790338a6 : q11EdgeS005G024082P02AtanH0 = N3.frac (8915792585494788015500529907807702946618301929648861998480090448421021621030287330585724911643453756330967145551519194487213) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G024082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P02AtanH0_exact : hsum (-q11EdgeS005G024082P02AtanDown ^ 2) 0 6 = q11EdgeS005G024082P02AtanH0 := by
  have hBridge1 : q11EdgeS005G024082P02AtanDown = N3.frac (-113723237363) (1099511627776) := by simp only [q11EdgeS005G024082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-113723237363 : Int) * (-113723237363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12932974716321239193769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G024082P02AtanDown * q11EdgeS005G024082P02AtanDown) = N3.frac (12932974716321239193769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P02AtanDown ^ 2) = (q11EdgeS005G024082P02AtanDown * q11EdgeS005G024082P02AtanDown) := pow_two q11EdgeS005G024082P02AtanDown
  have hBridge8 : (q11EdgeS005G024082P02AtanDown ^ 2) = N3.frac (12932974716321239193769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082P02AtanDown ^ 2)) = N3.frac (-12932974716321239193769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12932974716321239193769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082P02AtanH0 = N3.frac (8915792585494788015500529907807702946618301929648861998480090448421021621030287330585724911643453756330967145551519194487213) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1509de6e790338a6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G024082P02AtanH1 = N3.frac (2451349575155450114162359251241374083847155414270793836680676998176810965944517892954079322635696283) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b0e035154d32fce7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-12932974716321239193769 : Int) * (2451349575155450114162359251241374083847155414270793836680676998176810965944517892954079322635696283 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-31703242076350247657230023182733197934128642504397473478144221992322389258067408805996237472223829594437345334050870060627 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G024082P02AtanDown ^ 2)) * q11EdgeS005G024082P02AtanH1) = N3.frac (-31703242076350247657230023182733197934128642504397473478144221992322389258067408805996237472223829594437345334050870060627) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-31703242076350247657230023182733197934128642504397473478144221992322389258067408805996237472223829594437345334050870060627 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8915792585494788015500529907807702946618301929648861998480090448421021621030287330585724911643453756330967145551519194487213 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G024082P02AtanDown ^ 2)) * q11EdgeS005G024082P02AtanH1)) = N3.frac (8915792585494788015500529907807702946618301929648861998480090448421021621030287330585724911643453756330967145551519194487213) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8915792585494788015500529907807702946618301929648861998480090448421021621030287330585724911643453756330967145551519194487213 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8915792585494788015500529907807702946618301929648861998480090448421021621030287330585724911643453756330967145551519194487213 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G024082P02AtanDown ^ 2)) * q11EdgeS005G024082P02AtanH1)) = q11EdgeS005G024082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G024082P02AtanDown ^ 2) 0 5 q11EdgeS005G024082P02AtanH1 q11EdgeS005G024082P02AtanH0 q11EdgeS005G024082P02AtanH1_exact hBridge33
theorem q11EdgeS005G024082P02AtanP0_exact : (q11EdgeS005G024082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G024082P02AtanP0 := by
  have hBridge1 : q11EdgeS005G024082P02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G024082P02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G024082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_89b628a290349df1 : q11EdgeS005G024082P02AtanP1 = N3.frac (12932974716321239193769) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G024082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P02AtanP1_exact : (q11EdgeS005G024082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G024082P02AtanP1 := by
  have hBridge1 : q11EdgeS005G024082P02AtanP1 = N3.frac (12932974716321239193769) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_89b628a290349df1
  have hBridge2 : q11EdgeS005G024082P02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G024082P02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082P02AtanDown = N3.frac (-113723237363) (1099511627776) := by simp only [q11EdgeS005G024082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-113723237363 : Int) * (-113723237363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12932974716321239193769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G024082P02AtanDown * q11EdgeS005G024082P02AtanDown) = N3.frac (12932974716321239193769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P02AtanDown ^ 2) = (q11EdgeS005G024082P02AtanDown * q11EdgeS005G024082P02AtanDown) := pow_two q11EdgeS005G024082P02AtanDown
  have hBridge10 : (q11EdgeS005G024082P02AtanDown ^ 2) = N3.frac (12932974716321239193769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (12932974716321239193769 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12932974716321239193769 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G024082P02AtanP0 * (q11EdgeS005G024082P02AtanDown ^ 2)) = N3.frac (12932974716321239193769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12932974716321239193769 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (12932974716321239193769 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G024082P02AtanP0 * (q11EdgeS005G024082P02AtanDown ^ 2)) = q11EdgeS005G024082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P02AtanDown ^ 2) 0 q11EdgeS005G024082P02AtanP0 q11EdgeS005G024082P02AtanP1 q11EdgeS005G024082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1a9f8954b658072d : q11EdgeS005G024082P02AtanP2 = N3.frac (167261835013004437397708598108821357128425361) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G024082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P02AtanP2_exact : (q11EdgeS005G024082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G024082P02AtanP2 := by
  have hBridge1 : q11EdgeS005G024082P02AtanP2 = N3.frac (167261835013004437397708598108821357128425361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1a9f8954b658072d
  have hBridge2 : q11EdgeS005G024082P02AtanP1 = N3.frac (12932974716321239193769) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_89b628a290349df1
  have hBridge3 : q11EdgeS005G024082P02AtanDown = N3.frac (-113723237363) (1099511627776) := by simp only [q11EdgeS005G024082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-113723237363 : Int) * (-113723237363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12932974716321239193769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G024082P02AtanDown * q11EdgeS005G024082P02AtanDown) = N3.frac (12932974716321239193769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P02AtanDown ^ 2) = (q11EdgeS005G024082P02AtanDown * q11EdgeS005G024082P02AtanDown) := pow_two q11EdgeS005G024082P02AtanDown
  have hBridge10 : (q11EdgeS005G024082P02AtanDown ^ 2) = N3.frac (12932974716321239193769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12932974716321239193769 : Int) * (12932974716321239193769 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (167261835013004437397708598108821357128425361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G024082P02AtanP1 * (q11EdgeS005G024082P02AtanDown ^ 2)) = N3.frac (167261835013004437397708598108821357128425361) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (167261835013004437397708598108821357128425361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (167261835013004437397708598108821357128425361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G024082P02AtanP1 * (q11EdgeS005G024082P02AtanDown ^ 2)) = q11EdgeS005G024082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P02AtanDown ^ 2) 1 q11EdgeS005G024082P02AtanP1 q11EdgeS005G024082P02AtanP2 q11EdgeS005G024082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_19e8266fb52fa598 : q11EdgeS005G024082P02AtanP3 = N3.frac (2163193083228680977088271176777251370767208569596956259960132775609) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G024082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P02AtanP3_exact : (q11EdgeS005G024082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G024082P02AtanP3 := by
  have hBridge1 : q11EdgeS005G024082P02AtanP3 = N3.frac (2163193083228680977088271176777251370767208569596956259960132775609) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_19e8266fb52fa598
  have hBridge2 : q11EdgeS005G024082P02AtanP2 = N3.frac (167261835013004437397708598108821357128425361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1a9f8954b658072d
  have hBridge3 : q11EdgeS005G024082P02AtanDown = N3.frac (-113723237363) (1099511627776) := by simp only [q11EdgeS005G024082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-113723237363 : Int) * (-113723237363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12932974716321239193769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G024082P02AtanDown * q11EdgeS005G024082P02AtanDown) = N3.frac (12932974716321239193769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P02AtanDown ^ 2) = (q11EdgeS005G024082P02AtanDown * q11EdgeS005G024082P02AtanDown) := pow_two q11EdgeS005G024082P02AtanDown
  have hBridge10 : (q11EdgeS005G024082P02AtanDown ^ 2) = N3.frac (12932974716321239193769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (167261835013004437397708598108821357128425361 : Int) * (12932974716321239193769 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2163193083228680977088271176777251370767208569596956259960132775609 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G024082P02AtanP2 * (q11EdgeS005G024082P02AtanDown ^ 2)) = N3.frac (2163193083228680977088271176777251370767208569596956259960132775609) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2163193083228680977088271176777251370767208569596956259960132775609 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2163193083228680977088271176777251370767208569596956259960132775609 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G024082P02AtanP2 * (q11EdgeS005G024082P02AtanDown ^ 2)) = q11EdgeS005G024082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P02AtanDown ^ 2) 2 q11EdgeS005G024082P02AtanP2 q11EdgeS005G024082P02AtanP3 q11EdgeS005G024082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_93e0fc238c84d9bb : q11EdgeS005G024082P02AtanP4 = N3.frac (27976521451917517124735845221948901736082615058541069796502314309180049130962827347980321) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G024082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P02AtanP4_exact : (q11EdgeS005G024082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G024082P02AtanP4 := by
  have hBridge1 : q11EdgeS005G024082P02AtanP4 = N3.frac (27976521451917517124735845221948901736082615058541069796502314309180049130962827347980321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_93e0fc238c84d9bb
  have hBridge2 : q11EdgeS005G024082P02AtanP3 = N3.frac (2163193083228680977088271176777251370767208569596956259960132775609) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_19e8266fb52fa598
  have hBridge3 : q11EdgeS005G024082P02AtanDown = N3.frac (-113723237363) (1099511627776) := by simp only [q11EdgeS005G024082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-113723237363 : Int) * (-113723237363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12932974716321239193769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G024082P02AtanDown * q11EdgeS005G024082P02AtanDown) = N3.frac (12932974716321239193769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P02AtanDown ^ 2) = (q11EdgeS005G024082P02AtanDown * q11EdgeS005G024082P02AtanDown) := pow_two q11EdgeS005G024082P02AtanDown
  have hBridge10 : (q11EdgeS005G024082P02AtanDown ^ 2) = N3.frac (12932974716321239193769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2163193083228680977088271176777251370767208569596956259960132775609 : Int) * (12932974716321239193769 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (27976521451917517124735845221948901736082615058541069796502314309180049130962827347980321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G024082P02AtanP3 * (q11EdgeS005G024082P02AtanDown ^ 2)) = N3.frac (27976521451917517124735845221948901736082615058541069796502314309180049130962827347980321) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (27976521451917517124735845221948901736082615058541069796502314309180049130962827347980321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (27976521451917517124735845221948901736082615058541069796502314309180049130962827347980321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G024082P02AtanP3 * (q11EdgeS005G024082P02AtanDown ^ 2)) = q11EdgeS005G024082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P02AtanDown ^ 2) 3 q11EdgeS005G024082P02AtanP3 q11EdgeS005G024082P02AtanP4 q11EdgeS005G024082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5c25748c56617523 : q11EdgeS005G024082P02AtanP5 = N3.frac (361819644588268013887380820934592948322918601495886699203538608194913742447203650005593132910537778728517819849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G024082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P02AtanP5_exact : (q11EdgeS005G024082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G024082P02AtanP5 := by
  have hBridge1 : q11EdgeS005G024082P02AtanP5 = N3.frac (361819644588268013887380820934592948322918601495886699203538608194913742447203650005593132910537778728517819849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5c25748c56617523
  have hBridge2 : q11EdgeS005G024082P02AtanP4 = N3.frac (27976521451917517124735845221948901736082615058541069796502314309180049130962827347980321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_93e0fc238c84d9bb
  have hBridge3 : q11EdgeS005G024082P02AtanDown = N3.frac (-113723237363) (1099511627776) := by simp only [q11EdgeS005G024082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-113723237363 : Int) * (-113723237363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12932974716321239193769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G024082P02AtanDown * q11EdgeS005G024082P02AtanDown) = N3.frac (12932974716321239193769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P02AtanDown ^ 2) = (q11EdgeS005G024082P02AtanDown * q11EdgeS005G024082P02AtanDown) := pow_two q11EdgeS005G024082P02AtanDown
  have hBridge10 : (q11EdgeS005G024082P02AtanDown ^ 2) = N3.frac (12932974716321239193769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (27976521451917517124735845221948901736082615058541069796502314309180049130962827347980321 : Int) * (12932974716321239193769 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (361819644588268013887380820934592948322918601495886699203538608194913742447203650005593132910537778728517819849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G024082P02AtanP4 * (q11EdgeS005G024082P02AtanDown ^ 2)) = N3.frac (361819644588268013887380820934592948322918601495886699203538608194913742447203650005593132910537778728517819849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (361819644588268013887380820934592948322918601495886699203538608194913742447203650005593132910537778728517819849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (361819644588268013887380820934592948322918601495886699203538608194913742447203650005593132910537778728517819849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G024082P02AtanP4 * (q11EdgeS005G024082P02AtanDown ^ 2)) = q11EdgeS005G024082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P02AtanDown ^ 2) 4 q11EdgeS005G024082P02AtanP4 q11EdgeS005G024082P02AtanP5 q11EdgeS005G024082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f345d87f71b7a5d4 : q11EdgeS005G024082P02AtanP6 = N3.frac (4679404315328407104754354369347687200892302872273829511009613798136565187799019237455487460091563372615547608705525120260642345320881) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G024082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P02AtanP6_exact : (q11EdgeS005G024082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G024082P02AtanP6 := by
  have hBridge1 : q11EdgeS005G024082P02AtanP6 = N3.frac (4679404315328407104754354369347687200892302872273829511009613798136565187799019237455487460091563372615547608705525120260642345320881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f345d87f71b7a5d4
  have hBridge2 : q11EdgeS005G024082P02AtanP5 = N3.frac (361819644588268013887380820934592948322918601495886699203538608194913742447203650005593132910537778728517819849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5c25748c56617523
  have hBridge3 : q11EdgeS005G024082P02AtanDown = N3.frac (-113723237363) (1099511627776) := by simp only [q11EdgeS005G024082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-113723237363 : Int) * (-113723237363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12932974716321239193769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G024082P02AtanDown * q11EdgeS005G024082P02AtanDown) = N3.frac (12932974716321239193769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P02AtanDown ^ 2) = (q11EdgeS005G024082P02AtanDown * q11EdgeS005G024082P02AtanDown) := pow_two q11EdgeS005G024082P02AtanDown
  have hBridge10 : (q11EdgeS005G024082P02AtanDown ^ 2) = N3.frac (12932974716321239193769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (361819644588268013887380820934592948322918601495886699203538608194913742447203650005593132910537778728517819849 : Int) * (12932974716321239193769 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (4679404315328407104754354369347687200892302872273829511009613798136565187799019237455487460091563372615547608705525120260642345320881 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G024082P02AtanP5 * (q11EdgeS005G024082P02AtanDown ^ 2)) = N3.frac (4679404315328407104754354369347687200892302872273829511009613798136565187799019237455487460091563372615547608705525120260642345320881) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4679404315328407104754354369347687200892302872273829511009613798136565187799019237455487460091563372615547608705525120260642345320881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (4679404315328407104754354369347687200892302872273829511009613798136565187799019237455487460091563372615547608705525120260642345320881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G024082P02AtanP5 * (q11EdgeS005G024082P02AtanDown ^ 2)) = q11EdgeS005G024082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P02AtanDown ^ 2) 5 q11EdgeS005G024082P02AtanP5 q11EdgeS005G024082P02AtanP6 q11EdgeS005G024082P02AtanP5_exact hBridge19
def q11EdgeS005G024082P02AtanSeries : QI := ⟨((-15935003981237555027606524775706693945378160963403304619219717180702848163860343831978944638079062707902087327829926000351235803888077676711952197359665674266267 : Rat) / (45045 * 2 ^ 520)), ((-15935003981093248016094391000786648120081198504763915499578516601354253602729057681134113073304324826621836252430647233126368157394294968808922691900866325043557 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G024082P02AtanShifted : QI := ⟨((5316798024950622029458754484474172164988924533020121841043601440527440851822593593111885927898185569518840420365174479463432248069983180479843487990461616471975265588411632213 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1063359604992876843705829155031971607272279884924846126448030580080434615013535536747231043785867498534241820357406775040012800830638965035943875085151400887873803318949314031 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS005G024082P02AtanPositive : QI := ⟨((5316798024950622029458754484474172164988924533020121841043601440527440851822593593111885927898185569518840420365174479463432248069983180479843487990461616471975265588411632213 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1063359604992876843705829155031971607272279884924846126448030580080434615013535536747231043785867498534241820357406775040012800830638965035943875085151400887873803318949314031 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS005G024082P02AtanValue : QI := ⟨((-49558206267 : Rat) / 137438953472), ((-198232825067 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_acab6e6ceb803d40 : q11EdgeS005G024082P02AtanSeries.lo = N3.frac (-15935003981237555027606524775706693945378160963403304619219717180702848163860343831978944638079062707902087327829926000351235803888077676711952197359665674266267) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G024082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_79feac399dbf5633 : q11EdgeS005G024082P02AtanSeries.hi = N3.frac (-15935003981093248016094391000786648120081198504763915499578516601354253602729057681134113073304324826621836252430647233126368157394294968808922691900866325043557) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G024082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P02AtanSeries_exact : atser q11EdgeS005G024082P02AtanRatio = q11EdgeS005G024082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G024082P02AtanRatio q11EdgeS005G024082P02AtanDown q11EdgeS005G024082P02AtanUp q11EdgeS005G024082P02AtanH0 q11EdgeS005G024082P02AtanP6 q11EdgeS005G024082P02AtanSeries
    q11EdgeS005G024082P02AtanDown_exact q11EdgeS005G024082P02AtanUp_exact q11EdgeS005G024082P02AtanH0_exact q11EdgeS005G024082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G024082P02AtanDown = N3.frac (-113723237363) (1099511627776) := by simp only [q11EdgeS005G024082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G024082P02AtanUp = N3.frac (-56861618681) (549755813888) := by simp only [q11EdgeS005G024082P02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G024082P02AtanH0 = N3.frac (8915792585494788015500529907807702946618301929648861998480090448421021621030287330585724911643453756330967145551519194487213) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1509de6e790338a6
  have hBridge7 : q11EdgeS005G024082P02AtanP6 = N3.frac (4679404315328407104754354369347687200892302872273829511009613798136565187799019237455487460091563372615547608705525120260642345320881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f345d87f71b7a5d4
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-113723237363 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G024082P02AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-113723237363 : Int) * (8915792585494788015500529907807702946618301929648861998480090448421021621030287330585724911643453756330967145551519194487213 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-1013932796479499248286134485957895909158067668505458460295981871295492950367382398708292043946250693956340540680909986899919885067339319 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G024082P02AtanDown * q11EdgeS005G024082P02AtanH0) = N3.frac (-1013932796479499248286134485957895909158067668505458460295981871295492950367382398708292043946250693956340540680909986899919885067339319) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G024082P02AtanDown) = N3.frac (113723237363) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-113723237363) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (113723237363 : Int) * (4679404315328407104754354369347687200892302872273829511009613798136565187799019237455487460091563372615547608705525120260642345320881 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (532157007669538940470675047753143203022152424943283385013540531740444569941590536279753660570862851137714734849045478420960149863775562363276803 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G024082P02AtanDown) * q11EdgeS005G024082P02AtanP6) = N3.frac (532157007669538940470675047753143203022152424943283385013540531740444569941590536279753660570862851137714734849045478420960149863775562363276803) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (532157007669538940470675047753143203022152424943283385013540531740444569941590536279753660570862851137714734849045478420960149863775562363276803 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (532157007669538940470675047753143203022152424943283385013540531740444569941590536279753660570862851137714734849045478420960149863775562363276803 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G024082P02AtanDown) * q11EdgeS005G024082P02AtanP6) / (13 : Rat)) = N3.frac (532157007669538940470675047753143203022152424943283385013540531740444569941590536279753660570862851137714734849045478420960149863775562363276803) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-1013932796479499248286134485957895909158067668505458460295981871295492950367382398708292043946250693956340540680909986899919885067339319 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (532157007669538940470675047753143203022152424943283385013540531740444569941590536279753660570862851137714734849045478420960149863775562363276803 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-15935003981237555027606524775706693945378160963403304619219717180702848163860343831978944638079062707902087327829926000351235803888077676711952197359665674266267 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G024082P02AtanDown * q11EdgeS005G024082P02AtanH0) - (((-q11EdgeS005G024082P02AtanDown) * q11EdgeS005G024082P02AtanP6) / (13 : Rat))) = N3.frac (-15935003981237555027606524775706693945378160963403304619219717180702848163860343831978944638079062707902087327829926000351235803888077676711952197359665674266267) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-1013932796479499248286134485957895909158067668505458460295981871295492950367382398708292043946250693956340540680909986899919885067339319 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (532157007669538940470675047753143203022152424943283385013540531740444569941590536279753660570862851137714734849045478420960149863775562363276803 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-15935003981233867179543374870849232167297231681006361102914860226844704327975382551109249415662644015034331248271541637238731918722620422873396232712488166021477 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G024082P02AtanDown * q11EdgeS005G024082P02AtanH0) + (((-q11EdgeS005G024082P02AtanDown) * q11EdgeS005G024082P02AtanP6) / (13 : Rat))) = N3.frac (-15935003981233867179543374870849232167297231681006361102914860226844704327975382551109249415662644015034331248271541637238731918722620422873396232712488166021477) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-56861618681 : Int) * 1099511627776 - (-113723237363 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G024082P02AtanUp - q11EdgeS005G024082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-15935003981233867179543374870849232167297231681006361102914860226844704327975382551109249415662644015034331248271541637238731918722620422873396232712488166021477 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-15935003981093248016094391000786648120081198504763915499578516601354253602729057681134113073304324826621836252430647233126368157394294968808922691900866325043557 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G024082P02AtanDown * q11EdgeS005G024082P02AtanH0) + (((-q11EdgeS005G024082P02AtanDown) * q11EdgeS005G024082P02AtanP6) / (13 : Rat))) + (q11EdgeS005G024082P02AtanUp - q11EdgeS005G024082P02AtanDown)) = N3.frac (-15935003981093248016094391000786648120081198504763915499578516601354253602729057681134113073304324826621836252430647233126368157394294968808922691900866325043557) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G024082P02AtanSeries.lo = N3.frac (-15935003981237555027606524775706693945378160963403304619219717180702848163860343831978944638079062707902087327829926000351235803888077676711952197359665674266267) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_acab6e6ceb803d40
  have hBridge53 : q11EdgeS005G024082P02AtanSeries.hi = N3.frac (-15935003981093248016094391000786648120081198504763915499578516601354253602729057681134113073304324826621836252430647233126368157394294968808922691900866325043557) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_79feac399dbf5633
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-15935003981237555027606524775706693945378160963403304619219717180702848163860343831978944638079062707902087327829926000351235803888077676711952197359665674266267 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-15935003981237555027606524775706693945378160963403304619219717180702848163860343831978944638079062707902087327829926000351235803888077676711952197359665674266267 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G024082P02AtanDown * q11EdgeS005G024082P02AtanH0) - (((-q11EdgeS005G024082P02AtanDown) * q11EdgeS005G024082P02AtanP6) / (13 : Rat))) = q11EdgeS005G024082P02AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-15935003981093248016094391000786648120081198504763915499578516601354253602729057681134113073304324826621836252430647233126368157394294968808922691900866325043557 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-15935003981093248016094391000786648120081198504763915499578516601354253602729057681134113073304324826621836252430647233126368157394294968808922691900866325043557 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G024082P02AtanDown * q11EdgeS005G024082P02AtanH0) + (((-q11EdgeS005G024082P02AtanDown) * q11EdgeS005G024082P02AtanP6) / (13 : Rat))) + (q11EdgeS005G024082P02AtanUp - q11EdgeS005G024082P02AtanDown)) = q11EdgeS005G024082P02AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_edd3175b31bb623f : q11EdgeS005G024082P02AtanShifted.lo = N3.frac (5316798024950622029458754484474172164988924533020121841043601440527440851822593593111885927898185569518840420365174479463432248069983180479843487990461616471975265588411632213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G024082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f70a116a8b025fed : q11EdgeS005G024082P02AtanShifted.hi = N3.frac (1063359604992876843705829155031971607272279884924846126448030580080434615013535536747231043785867498534241820357406775040012800830638965035943875085151400887873803318949314031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G024082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P02AtanShifted_exact : atanS q11EdgeS005G024082P02AtanReduced = q11EdgeS005G024082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G024082P02AtanReduced q11EdgeS005G024082P02AtanRatio q11EdgeS005G024082P02AtanIndex q11EdgeS005G024082P02AtanSeries q11EdgeS005G024082P02AtanShifted
    q11EdgeS005G024082P02AtanIndex_exact q11EdgeS005G024082P02AtanRatio_exact q11EdgeS005G024082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G024082P02AtanSeries.lo = N3.frac (-15935003981237555027606524775706693945378160963403304619219717180702848163860343831978944638079062707902087327829926000351235803888077676711952197359665674266267) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_acab6e6ceb803d40
  have hBridge9 : q11EdgeS005G024082P02AtanSeries.hi = N3.frac (-15935003981093248016094391000786648120081198504763915499578516601354253602729057681134113073304324826621836252430647233126368157394294968808922691900866325043557) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_79feac399dbf5633
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-15935003981237555027606524775706693945378160963403304619219717180702848163860343831978944638079062707902087327829926000351235803888077676711952197359665674266267 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (5316798024950622029458754484474172164988924533020121841043601440527440851822593593111885927898185569518840420365174479463432248069983180479843487990461616471975265588411632213 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G024082P02AtanSeries.lo) = N3.frac (5316798024950622029458754484474172164988924533020121841043601440527440851822593593111885927898185569518840420365174479463432248069983180479843487990461616471975265588411632213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-15935003981093248016094391000786648120081198504763915499578516601354253602729057681134113073304324826621836252430647233126368157394294968808922691900866325043557 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1063359604992876843705829155031971607272279884924846126448030580080434615013535536747231043785867498534241820357406775040012800830638965035943875085151400887873803318949314031 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G024082P02AtanSeries.hi) = N3.frac (1063359604992876843705829155031971607272279884924846126448030580080434615013535536747231043785867498534241820357406775040012800830638965035943875085151400887873803318949314031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G024082P02AtanShifted.lo = N3.frac (5316798024950622029458754484474172164988924533020121841043601440527440851822593593111885927898185569518840420365174479463432248069983180479843487990461616471975265588411632213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_edd3175b31bb623f
  have hBridge21 : q11EdgeS005G024082P02AtanShifted.hi = N3.frac (1063359604992876843705829155031971607272279884924846126448030580080434615013535536747231043785867498534241820357406775040012800830638965035943875085151400887873803318949314031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f70a116a8b025fed
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (5316798024950622029458754484474172164988924533020121841043601440527440851822593593111885927898185569518840420365174479463432248069983180479843487990461616471975265588411632213 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (5316798024950622029458754484474172164988924533020121841043601440527440851822593593111885927898185569518840420365174479463432248069983180479843487990461616471975265588411632213 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G024082P02AtanSeries.lo) = q11EdgeS005G024082P02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (1063359604992876843705829155031971607272279884924846126448030580080434615013535536747231043785867498534241820357406775040012800830638965035943875085151400887873803318949314031 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1063359604992876843705829155031971607272279884924846126448030580080434615013535536747231043785867498534241820357406775040012800830638965035943875085151400887873803318949314031 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G024082P02AtanSeries.hi) = q11EdgeS005G024082P02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G024082P02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_f984430ac57b7467 : q11EdgeS005G024082P02AtanPositive.lo = N3.frac (5316798024950622029458754484474172164988924533020121841043601440527440851822593593111885927898185569518840420365174479463432248069983180479843487990461616471975265588411632213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G024082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8d0b3fa453e2385c : q11EdgeS005G024082P02AtanPositive.hi = N3.frac (1063359604992876843705829155031971607272279884924846126448030580080434615013535536747231043785867498534241820357406775040012800830638965035943875085151400887873803318949314031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G024082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P02AtanPositive_exact : atanP q11EdgeS005G024082P02AtanMagnitude = q11EdgeS005G024082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G024082P02AtanMagnitude q11EdgeS005G024082P02AtanReduced q11EdgeS005G024082P02AtanShifted q11EdgeS005G024082P02AtanPositive
    q11EdgeS005G024082P02AtanReduced_exact q11EdgeS005G024082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G024082P02AtanMagnitude = N3.frac (10796079668924710493131) (28631571051950000000000) := by simp only [q11EdgeS005G024082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (28631571051950000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (10796079668924710493131 : Int) * 1 ≤ (1 : Int) * 28631571051950000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G024082P02AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G024082P02AtanShifted.lo = N3.frac (5316798024950622029458754484474172164988924533020121841043601440527440851822593593111885927898185569518840420365174479463432248069983180479843487990461616471975265588411632213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_edd3175b31bb623f
  have hBridge10 : q11EdgeS005G024082P02AtanShifted.hi = N3.frac (1063359604992876843705829155031971607272279884924846126448030580080434615013535536747231043785867498534241820357406775040012800830638965035943875085151400887873803318949314031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f70a116a8b025fed
  have hBridge11 : q11EdgeS005G024082P02AtanPositive.lo = N3.frac (5316798024950622029458754484474172164988924533020121841043601440527440851822593593111885927898185569518840420365174479463432248069983180479843487990461616471975265588411632213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f984430ac57b7467
  have hBridge12 : q11EdgeS005G024082P02AtanPositive.hi = N3.frac (1063359604992876843705829155031971607272279884924846126448030580080434615013535536747231043785867498534241820357406775040012800830638965035943875085151400887873803318949314031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8d0b3fa453e2385c
  have hInt13 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (5316798024950622029458754484474172164988924533020121841043601440527440851822593593111885927898185569518840420365174479463432248069983180479843487990461616471975265588411632213 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (5316798024950622029458754484474172164988924533020121841043601440527440851822593593111885927898185569518840420365174479463432248069983180479843487990461616471975265588411632213 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G024082P02AtanShifted.lo = q11EdgeS005G024082P02AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt19 : (1063359604992876843705829155031971607272279884924846126448030580080434615013535536747231043785867498534241820357406775040012800830638965035943875085151400887873803318949314031 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1063359604992876843705829155031971607272279884924846126448030580080434615013535536747231043785867498534241820357406775040012800830638965035943875085151400887873803318949314031 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G024082P02AtanShifted.hi = q11EdgeS005G024082P02AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G024082P02AtanValue_exact : atanI q11EdgeS005G024082P02AtanArgument = q11EdgeS005G024082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G024082P02AtanArgument q11EdgeS005G024082P02AtanMagnitude q11EdgeS005G024082P02AtanPositive q11EdgeS005G024082P02AtanValue
    q11EdgeS005G024082P02AtanMagnitude_exact q11EdgeS005G024082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G024082P02AtanArgument = N3.frac (-10796079668924710493131) (28631571051950000000000) := by simp only [q11EdgeS005G024082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (28631571051950000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-10796079668924710493131 : Int) * 1 < (0 : Int) * 28631571051950000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G024082P02AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G024082P02AtanPositive.lo = N3.frac (5316798024950622029458754484474172164988924533020121841043601440527440851822593593111885927898185569518840420365174479463432248069983180479843487990461616471975265588411632213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f984430ac57b7467
  have hBridge10 : q11EdgeS005G024082P02AtanPositive.hi = N3.frac (1063359604992876843705829155031971607272279884924846126448030580080434615013535536747231043785867498534241820357406775040012800830638965035943875085151400887873803318949314031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8d0b3fa453e2385c
  have hBridge11 : (-q11EdgeS005G024082P02AtanPositive.hi) = N3.frac (-1063359604992876843705829155031971607272279884924846126448030580080434615013535536747231043785867498534241820357406775040012800830638965035943875085151400887873803318949314031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (1063359604992876843705829155031971607272279884924846126448030580080434615013535536747231043785867498534241820357406775040012800830638965035943875085151400887873803318949314031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt13 : (-396465650136 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (-1063359604992876843705829155031971607272279884924846126448030580080434615013535536747231043785867498534241820357406775040012800830638965035943875085151400887873803318949314031 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2753490314184479144547053648989033429424638532829167590536547679316353835469175337217506457781710691567189172799415846006986603193183498642350232084664875513968423736593874944 rfl
  have hInt14 : (-1063359604992876843705829155031971607272279884924846126448030580080434615013535536747231043785867498534241820357406775040012800830638965035943875085151400887873803318949314031 : Int) * 1099511627776 < ((-396465650136 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 195507284469155066147828948882950646807334286451029478308949514201453101711795969276831568394696363610044640931103021965217223229004651959393438420603962886031576263406125055 rfl
  have hBridge15 : (rdn (-q11EdgeS005G024082P02AtanPositive.hi)) = N3.frac (-396465650136) 1099511627776 := root129_rdn_cert (-396465650136 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G024082P02AtanPositive.lo) = N3.frac (-5316798024950622029458754484474172164988924533020121841043601440527440851822593593111885927898185569518840420365174479463432248069983180479843487990461616471975265588411632213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (5316798024950622029458754484474172164988924533020121841043601440527440851822593593111885927898185569518840420365174479463432248069983180479843487990461616471975265588411632213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-396465650134 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (-5316798024950622029458754484474172164988924533020121841043601440527440851822593593111885927898185569518840420365174479463432248069983180479843487990461616471975265588411632213 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 14154150484201228936332914871340074035286141346056847013071228261314567963732048345847170707640268362181171150328221612719339453733676719357210707311527366875607823151332851711 rfl
  have hInt19 : (-5316798024950622029458754484474172164988924533020121841043601440527440851822593593111885927898185569518840420365174479463432248069983180479843487990461616471975265588411632213 : Int) * 1099511627776 ≤ (-396465650134 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 590837509066942117141498118019846345873722750344138331156257706274466722172808186624519423241766913704997918324372727141679678377264033651507645214816825124392176848667148288 rfl
  have hBridge20 : (rup (-q11EdgeS005G024082P02AtanPositive.lo)) = N3.frac (-396465650134) 1099511627776 := root129_rup_cert (-396465650134 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G024082P02AtanValue.lo = N3.frac (-49558206267) (137438953472) := by simp only [q11EdgeS005G024082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G024082P02AtanValue.hi = N3.frac (-198232825067) (549755813888) := by simp only [q11EdgeS005G024082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-396465650136 : Int) * 137438953472 = (-49558206267 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G024082P02AtanPositive.hi)) = q11EdgeS005G024082P02AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-396465650134 : Int) * 549755813888 = (-198232825067 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G024082P02AtanPositive.lo)) = q11EdgeS005G024082P02AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G024082P02 : EV := ⟨⟨((34954905417 : Rat) / 549755813888), ((69909810895 : Rat) / 1099511627776)⟩, ⟨((-373515783185 : Rat) / 2199023255552), ((-373515782791 : Rat) / 2199023255552)⟩, ⟨((-49558206267 : Rat) / 137438953472), ((-198232825067 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G024082P02AtU_exact : edge q11EdgeS005G024082P02U q11EdgeS005G024082Y = q11EdgeS005G024082P02 := by
  refine q11Edge082_exact q11EdgeS005G024082P02U q11EdgeS005G024082Y q11EdgeS005G024082P02LogArgument q11EdgeS005G024082P02AtanArgument q11EdgeS005G024082P02LogValue q11EdgeS005G024082P02AtanValue q11EdgeS005G024082P02
    q11EdgeS005G024082P02LogArgument_exact q11EdgeS005G024082P02AtanArgument_exact q11EdgeS005G024082P02LogValue_exact q11EdgeS005G024082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G024082P02U = N3.frac (-10796079668924710493131) (36264348921754399405000) := by simp only [q11EdgeS005G024082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G024082Y = N3.frac (5726314210390000000) (7252869784350879881) := by simp only [q11EdgeS005G024082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (36264348921754399405000 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-10796079668924710493131 : Int) * 1 < (0 : Int) * 36264348921754399405000 := by decide +kernel
  have hBridge19 : q11EdgeS005G024082P02U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (7252869784350879881 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 7252869784350879881 ≤ (5726314210390000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G024082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G024082P02LogValue.lo = N3.frac (-373515783185) (1099511627776) := by simp only [q11EdgeS005G024082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G024082P02LogValue.hi = N3.frac (-373515782791) (1099511627776) := by simp only [q11EdgeS005G024082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-373515783185 : Int) * (2199023255552 : Int) = (-373515783185 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P02LogValue.lo) = N3.frac (-373515783185) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-373515782791 : Int) * (2199023255552 : Int) = (-373515782791 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P02LogValue.hi) = N3.frac (-373515782791) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G024082P02AtanValue.lo = N3.frac (-49558206267) (137438953472) := by simp only [q11EdgeS005G024082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G024082P02AtanValue.hi = N3.frac (-198232825067) (549755813888) := by simp only [q11EdgeS005G024082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-373515782791 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2572539038343 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P02LogValue.hi) - (1 : Rat)) = N3.frac (-2572539038343) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (79746146626390020294961591746560000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-10796079668924710493131 : Int) * (-2572539038343 : Int) * (79746146626390020294961591746560000 : Int) = (27773336409369988552868904047121933 : Int) * 36264348921754399405000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G024082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P02LogValue.hi) - (1 : Rat))) = N3.frac (27773336409369988552868904047121933) (79746146626390020294961591746560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (7252869784350879881 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (7787709631483400419429842944 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (5726314210390000000 : Int) * (-49558206267 : Int) * (7787709631483400419429842944 : Int) = (-2217077037407506675891640625 : Int) * 7252869784350879881 * 137438953472 := by decide +kernel
  have hBridge52 : (q11EdgeS005G024082Y * q11EdgeS005G024082P02AtanValue.lo) = N3.frac (-2217077037407506675891640625) (7787709631483400419429842944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (79746146626390020294961591746560000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (7787709631483400419429842944 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (79746146626390020294961591746560000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((27773336409369988552868904047121933 : Int) * 7787709631483400419429842944 + (-2217077037407506675891640625 : Int) * 79746146626390020294961591746560000) * (79746146626390020294961591746560000 : Int) = (5070467546317120191738504047121933 : Int) * 79746146626390020294961591746560000 * 7787709631483400419429842944 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G024082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G024082Y * q11EdgeS005G024082P02AtanValue.lo)) = N3.frac (5070467546317120191738504047121933) (79746146626390020294961591746560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-373515783185 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2572539038737 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P02LogValue.lo) - (1 : Rat)) = N3.frac (-2572539038737) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (79746146626390020294961591746560000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-10796079668924710493131 : Int) * (-2572539038737 : Int) * (79746146626390020294961591746560000 : Int) = (27773336413623643942425239981415547 : Int) * 36264348921754399405000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G024082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P02LogValue.lo) - (1 : Rat))) = N3.frac (27773336413623643942425239981415547) (79746146626390020294961591746560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (7252869784350879881 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (31150838525933601677719371776 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (5726314210390000000 : Int) * (-198232825067 : Int) * (31150838525933601677719371776 : Int) = (-8868308149585289873797890625 : Int) * 7252869784350879881 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G024082Y * q11EdgeS005G024082P02AtanValue.hi) = N3.frac (-8868308149585289873797890625) (31150838525933601677719371776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (79746146626390020294961591746560000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (31150838525933601677719371776 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (79746146626390020294961591746560000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((27773336413623643942425239981415547 : Int) * 31150838525933601677719371776 + (-8868308149585289873797890625 : Int) * 79746146626390020294961591746560000) * (79746146626390020294961591746560000 : Int) = (5070467550685301865502639981415547 : Int) * 79746146626390020294961591746560000 * 31150838525933601677719371776 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G024082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G024082Y * q11EdgeS005G024082P02AtanValue.hi)) = N3.frac (5070467550685301865502639981415547) (79746146626390020294961591746560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (79746146626390020294961591746560000 : Nat) := by decide +kernel
  have hInt79 : (69909810834 : Int) * 79746146626390020294961591746560000 ≤ (5070467546317120191738504047121933 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (5070467546317120191738504047121933 : Int) * 1099511627776 < ((69909810834 : Int)+1) * 79746146626390020294961591746560000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G024082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G024082Y * q11EdgeS005G024082P02AtanValue.lo))) = N3.frac (69909810834) 1099511627776 := root129_rdn_cert (69909810834 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (79746146626390020294961591746560000 : Nat) := by decide +kernel
  have hInt83 : ((69909810895 : Int)-1) * 79746146626390020294961591746560000 < (5070467550685301865502639981415547 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (5070467550685301865502639981415547 : Int) * 1099511627776 ≤ (69909810895 : Int) * 79746146626390020294961591746560000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G024082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G024082Y * q11EdgeS005G024082P02AtanValue.hi))) = N3.frac (69909810895) 1099511627776 := root129_rup_cert (69909810895 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G024082P02.g.lo = N3.frac (34954905417) (549755813888) := by simp only [q11EdgeS005G024082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (69909810834 : Int) * 549755813888 = (34954905417 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G024082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G024082Y * q11EdgeS005G024082P02AtanValue.lo))) = q11EdgeS005G024082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G024082P02.g.hi = N3.frac (69909810895) (1099511627776) := by simp only [q11EdgeS005G024082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (69909810895 : Int) * 1099511627776 = (69909810895 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G024082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G024082Y * q11EdgeS005G024082P02AtanValue.hi))) = q11EdgeS005G024082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G024082P02.l.lo = N3.frac (-373515783185) (2199023255552) := by simp only [q11EdgeS005G024082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-373515783185 : Int) * 2199023255552 = (-373515783185 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P02LogValue.lo) = q11EdgeS005G024082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G024082P02.l.hi = N3.frac (-373515782791) (2199023255552) := by simp only [q11EdgeS005G024082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-373515782791 : Int) * 2199023255552 = (-373515782791 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P02LogValue.hi) = q11EdgeS005G024082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G024082P02.a.lo = N3.frac (-49558206267) (137438953472) := by simp only [q11EdgeS005G024082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-49558206267 : Int) * 137438953472 = (-49558206267 : Int) * 137438953472 := by decide +kernel
  have hBridge110 : q11EdgeS005G024082P02AtanValue.lo = q11EdgeS005G024082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G024082P02.a.hi = N3.frac (-198232825067) (549755813888) := by simp only [q11EdgeS005G024082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-198232825067 : Int) * 549755813888 = (-198232825067 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G024082P02AtanValue.hi = q11EdgeS005G024082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G024082P02_exact : edge (q11EdgeS005G024082X - pinnedEdge 2) q11EdgeS005G024082Y = q11EdgeS005G024082P02 := by
  rw [q11EdgeS005G024082P02U_exact]
  exact q11EdgeS005G024082P02AtU_exact

end Li2Lean.P0.Q11Data
end
