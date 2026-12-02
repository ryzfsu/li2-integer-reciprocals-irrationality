/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G035.Coordinates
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

def q11EdgeS005G035082P07U : Rat := ((-40002864534858919357 : Rat) / 32153024160805300625)
def q11EdgeS005G035082P07LogArgument : Rat := ((1665293701243952833480219613300329293449 : Rat) / 1033816962685329406504024709096625390625)
def q11EdgeS005G035082P07AtanArgument : Rat := ((-40002864534858919357 : Rat) / 8066258751718750000)
theorem q11EdgeS005G035082P07U_exact : q11EdgeS005G035082X - pinnedEdge 7 = q11EdgeS005G035082P07U := by
  have hBridge1 : q11EdgeS005G035082X = N3.frac (-30645698831623649231) (257224193286442405000) := by simp only [q11EdgeS005G035082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (32153024160805300625 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-30645698831623649231 : Int) * 32 - (36 : Int) * 257224193286442405000) * (32153024160805300625 : Int) = (-40002864534858919357 : Int) * 257224193286442405000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G035082X - pinnedEdge 7) = N3.frac (-40002864534858919357) (32153024160805300625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G035082P07U = N3.frac (-40002864534858919357) (32153024160805300625) := by simp only [q11EdgeS005G035082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (32153024160805300625 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (32153024160805300625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-40002864534858919357 : Int) * 32153024160805300625 = (-40002864534858919357 : Int) * 32153024160805300625 := by decide +kernel
  have hBridge12 : (q11EdgeS005G035082X - pinnedEdge 7) = q11EdgeS005G035082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G035082P07LogArgument_exact : q11EdgeS005G035082P07U ^ 2 + q11EdgeS005G035082Y ^ 2 = q11EdgeS005G035082P07LogArgument := by
  have hBridge1 : q11EdgeS005G035082P07U = N3.frac (-40002864534858919357) (32153024160805300625) := by simp only [q11EdgeS005G035082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (32153024160805300625 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (32153024160805300625 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1033816962685329406504024709096625390625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-40002864534858919357 : Int) * (-40002864534858919357 : Int) * (1033816962685329406504024709096625390625 : Int) = (1600229170994273506524140511737829293449 : Int) * 32153024160805300625 * 32153024160805300625 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082P07U * q11EdgeS005G035082P07U) = N3.frac (1600229170994273506524140511737829293449) (1033816962685329406504024709096625390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P07U ^ 2) = (q11EdgeS005G035082P07U * q11EdgeS005G035082P07U) := pow_two q11EdgeS005G035082P07U
  have hBridge8 : (q11EdgeS005G035082P07U ^ 2) = N3.frac (1600229170994273506524140511737829293449) (1033816962685329406504024709096625390625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082Y = N3.frac (12906014002750000) (51444838657288481) := by simp only [q11EdgeS005G035082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2646571424474443280650303255287361 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (12906014002750000 : Int) * (12906014002750000 : Int) * (2646571424474443280650303255287361 : Int) = (166565197439179077007562500000000 : Int) * 51444838657288481 * 51444838657288481 := by decide +kernel
  have hBridge14 : (q11EdgeS005G035082Y * q11EdgeS005G035082Y) = N3.frac (166565197439179077007562500000000) (2646571424474443280650303255287361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G035082Y ^ 2) = (q11EdgeS005G035082Y * q11EdgeS005G035082Y) := pow_two q11EdgeS005G035082Y
  have hBridge16 : (q11EdgeS005G035082Y ^ 2) = N3.frac (166565197439179077007562500000000) (2646571424474443280650303255287361) := hBridge15.trans hBridge14
  have hInt17 : (1033816962685329406504024709096625390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2646571424474443280650303255287361 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1033816962685329406504024709096625390625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((1600229170994273506524140511737829293449 : Int) * 2646571424474443280650303255287361 + (166565197439179077007562500000000 : Int) * 1033816962685329406504024709096625390625) * (1033816962685329406504024709096625390625 : Int) = (1665293701243952833480219613300329293449 : Int) * 1033816962685329406504024709096625390625 * 2646571424474443280650303255287361 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G035082P07U ^ 2) + (q11EdgeS005G035082Y ^ 2)) = N3.frac (1665293701243952833480219613300329293449) (1033816962685329406504024709096625390625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G035082P07LogArgument = N3.frac (1665293701243952833480219613300329293449) (1033816962685329406504024709096625390625) := by simp only [q11EdgeS005G035082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1033816962685329406504024709096625390625 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1033816962685329406504024709096625390625 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1665293701243952833480219613300329293449 : Int) * 1033816962685329406504024709096625390625 = (1665293701243952833480219613300329293449 : Int) * 1033816962685329406504024709096625390625 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G035082P07U ^ 2) + (q11EdgeS005G035082Y ^ 2)) = q11EdgeS005G035082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G035082P07AtanArgument_exact : q11EdgeS005G035082P07U / q11EdgeS005G035082Y = q11EdgeS005G035082P07AtanArgument := by
  have hBridge1 : q11EdgeS005G035082P07U = N3.frac (-40002864534858919357) (32153024160805300625) := by simp only [q11EdgeS005G035082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082Y = N3.frac (12906014002750000) (51444838657288481) := by simp only [q11EdgeS005G035082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (32153024160805300625 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8066258751718750000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (12906014002750000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-40002864534858919357 : Int) * 51444838657288481 * (8066258751718750000 : Int) = (-40002864534858919357 : Int) * 32153024160805300625 * (12906014002750000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082P07U / q11EdgeS005G035082Y) = N3.frac (-40002864534858919357) (8066258751718750000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G035082P07AtanArgument = N3.frac (-40002864534858919357) (8066258751718750000) := by simp only [q11EdgeS005G035082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (8066258751718750000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (8066258751718750000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-40002864534858919357 : Int) * 8066258751718750000 = (-40002864534858919357 : Int) * 8066258751718750000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G035082P07U / q11EdgeS005G035082Y) = q11EdgeS005G035082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G035082P07LogK : Int := 1
def q11EdgeS005G035082P07LogDown : Rat := ((885558011847 : Rat) / 1099511627776)
def q11EdgeS005G035082P07LogUp : Rat := ((110694751481 : Rat) / 137438953472)
def q11EdgeS005G035082P07LogY : Rat := ((-213953615929 : Rat) / 1985069639623)
theorem q11EdgeS005G035082P07LogK_exact : logRed q11EdgeS005G035082P07LogArgument = q11EdgeS005G035082P07LogK := by
  have hBridge1 : q11EdgeS005G035082P07LogArgument = N3.frac (1665293701243952833480219613300329293449) (1033816962685329406504024709096625390625) := by simp only [q11EdgeS005G035082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1033816962685329406504024709096625390625 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (127945074431380734149167037580175038424 : Int) * 1665293701243952833480219613300329293449 + (-206096566651730965740131120782077132727 : Int) * 1033816962685329406504024709096625390625 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G035082P07LogArgument.num = (1665293701243952833480219613300329293449 : Int) ∧ q11EdgeS005G035082P07LogArgument.den = (1033816962685329406504024709096625390625 : Nat) := N3.canonical hInt2 (127945074431380734149167037580175038424) (-206096566651730965740131120782077132727) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 130 ≤ 1665293701243952833480219613300329293449 := by decide +kernel
  have hInt6 : (1665293701243952833480219613300329293449 : Nat) < 2 ^ (130 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 1665293701243952833480219613300329293449 = 130 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 129 ≤ 1033816962685329406504024709096625390625 := by decide +kernel
  have hInt9 : (1033816962685329406504024709096625390625 : Nat) < 2 ^ (129 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 1033816962685329406504024709096625390625 = 129 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1033816962685329406504024709096625390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2067633925370658813008049418193250781250 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1665293701243952833480219613300329293449 : Int) * 1 * (2067633925370658813008049418193250781250 : Int) = (1665293701243952833480219613300329293449 : Int) * 1033816962685329406504024709096625390625 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G035082P07LogArgument / pow2z (1 : Int)) = N3.frac (1665293701243952833480219613300329293449) (2067633925370658813008049418193250781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (2067633925370658813008049418193250781250 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (1665293701243952833480219613300329293449 : Int) * 3 ≤ (4 : Int) * 2067633925370658813008049418193250781250 := by decide +kernel
  have hBridge42 : (q11EdgeS005G035082P07LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (2067633925370658813008049418193250781250 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 2067633925370658813008049418193250781250 ≤ (1665293701243952833480219613300329293449 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G035082P07LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (130 : Int) - 129 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G035082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G035082P07LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1665293701243952833480219613300329293449 : Int) - (Nat.log2 1033816962685329406504024709096625390625 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G035082P07LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G035082P07LogDown_exact : rdn (q11EdgeS005G035082P07LogArgument / pow2z q11EdgeS005G035082P07LogK) = q11EdgeS005G035082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G035082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G035082P07LogK]
  have hBridge8 : pow2z q11EdgeS005G035082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082P07LogArgument = N3.frac (1665293701243952833480219613300329293449) (1033816962685329406504024709096625390625) := by simp only [q11EdgeS005G035082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1033816962685329406504024709096625390625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2067633925370658813008049418193250781250 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1665293701243952833480219613300329293449 : Int) * 1 * (2067633925370658813008049418193250781250 : Int) = (1665293701243952833480219613300329293449 : Int) * 1033816962685329406504024709096625390625 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082P07LogArgument / pow2z q11EdgeS005G035082P07LogK) = N3.frac (1665293701243952833480219613300329293449) (2067633925370658813008049418193250781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2067633925370658813008049418193250781250 : Nat) := by decide +kernel
  have hInt17 : (885558011847 : Int) * 2067633925370658813008049418193250781250 ≤ (1665293701243952833480219613300329293449 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1665293701243952833480219613300329293449 : Int) * 1099511627776 < ((885558011847 : Int)+1) * 2067633925370658813008049418193250781250 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G035082P07LogArgument / pow2z q11EdgeS005G035082P07LogK)) = N3.frac (885558011847) 1099511627776 := root129_rdn_cert (885558011847 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G035082P07LogDown = N3.frac (885558011847) (1099511627776) := by simp only [q11EdgeS005G035082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (885558011847 : Int) * 1099511627776 = (885558011847 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G035082P07LogArgument / pow2z q11EdgeS005G035082P07LogK)) = q11EdgeS005G035082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G035082P07LogUp_exact : rup (q11EdgeS005G035082P07LogArgument / pow2z q11EdgeS005G035082P07LogK) = q11EdgeS005G035082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G035082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G035082P07LogK]
  have hBridge8 : pow2z q11EdgeS005G035082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082P07LogArgument = N3.frac (1665293701243952833480219613300329293449) (1033816962685329406504024709096625390625) := by simp only [q11EdgeS005G035082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1033816962685329406504024709096625390625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2067633925370658813008049418193250781250 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1665293701243952833480219613300329293449 : Int) * 1 * (2067633925370658813008049418193250781250 : Int) = (1665293701243952833480219613300329293449 : Int) * 1033816962685329406504024709096625390625 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082P07LogArgument / pow2z q11EdgeS005G035082P07LogK) = N3.frac (1665293701243952833480219613300329293449) (2067633925370658813008049418193250781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2067633925370658813008049418193250781250 : Nat) := by decide +kernel
  have hInt17 : ((885558011848 : Int)-1) * 2067633925370658813008049418193250781250 < (1665293701243952833480219613300329293449 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1665293701243952833480219613300329293449 : Int) * 1099511627776 ≤ (885558011848 : Int) * 2067633925370658813008049418193250781250 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G035082P07LogArgument / pow2z q11EdgeS005G035082P07LogK)) = N3.frac (885558011848) 1099511627776 := root129_rup_cert (885558011848 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G035082P07LogUp = N3.frac (110694751481) (137438953472) := by simp only [q11EdgeS005G035082P07LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (885558011848 : Int) * 137438953472 = (110694751481 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G035082P07LogArgument / pow2z q11EdgeS005G035082P07LogK)) = q11EdgeS005G035082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G035082P07LogY_exact : logCoordinate q11EdgeS005G035082P07LogDown = q11EdgeS005G035082P07LogY := by
  have hBridge1 : q11EdgeS005G035082P07LogDown = N3.frac (885558011847) (1099511627776) := by simp only [q11EdgeS005G035082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((885558011847 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-213953615929 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G035082P07LogDown - (1 : Rat)) = N3.frac (-213953615929) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((885558011847 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1985069639623 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G035082P07LogDown + (1 : Rat)) = N3.frac (1985069639623) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1985069639623 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1985069639623 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-213953615929 : Int) * 1099511627776 * (1985069639623 : Int) = (-213953615929 : Int) * 1099511627776 * (1985069639623 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G035082P07LogDown - (1 : Rat)) / (q11EdgeS005G035082P07LogDown + (1 : Rat))) = N3.frac (-213953615929) (1985069639623) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G035082P07LogDown = ((q11EdgeS005G035082P07LogDown - (1 : Rat)) / (q11EdgeS005G035082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G035082P07LogDown = N3.frac (-213953615929) (1985069639623) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G035082P07LogY = N3.frac (-213953615929) (1985069639623) := by simp only [q11EdgeS005G035082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1985069639623 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1985069639623 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-213953615929 : Int) * 1985069639623 = (-213953615929 : Int) * 1985069639623 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G035082P07LogDown = q11EdgeS005G035082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G035082P07LogH0 : Rat := ((472120551576740100201319164823973980255669443772043438373129818648930092303884088467757640789596556428244400751493519289979636 : Rat) / 470286671514479612270782154224811601284405690945632348722351578388951173244751276973044401397904789254681386465559683272016255)
def q11EdgeS005G035082P07LogH1 : Rat := ((40061911530590099221199737875974307055026600166045962158975978653069556828712605093956475938969780741 : Rat) / 119346909168602198002314762877010974447514570474438107229901163871151579486239360656622804569112866095)
def q11EdgeS005G035082P07LogH2 : Rat := ((6108169337084469596313653967997534794736757676102297670334939275036807339936 : Rat) / 30287238807404806321642429680950992657652393520317507753642324554542974681055)
def q11EdgeS005G035082P07LogH3 : Rat := ((221606997789723303577254369798816642448405380677945 : Rat) / 1537227634912384575183022858647398021867302865091459)
def q11EdgeS005G035082P07LogH4 : Rat := ((43757501563604704390200788 : Rat) / 390109645941145722066630771)
def q11EdgeS005G035082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G035082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G035082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G035082P07LogP1 : Rat := ((45776149769094042533041 : Rat) / 3940501474152987091582129)
def q11EdgeS005G035082P07LogP2 : Rat := ((2095455887682528563515290738033078767576707681 : Rat) / 15527551867801864395788109683307050725932352172641)
def q11EdgeS005G035082P07LogP3 : Rat := ((95921902549085331827649720123133571137105509086739463780592440987921 : Rat) / 61186341025060214791196827638284833651823017212762641926550150615238332689)
def q11EdgeS005G035082P07LogP4 : Rat := ((4390935377223373762393384023070225671686011608561693674682543355969911003346410403324397761 : Rat) / 241104867007277167681443965408102978681847617120076984302830634083134504012604769003278393068914881)
def q11EdgeS005G035082P07LogP5 : Rat := ((201000115454190603400077991860681773851956873339785550493443740828602780135526058191251361661187648021680268921201 : Rat) / 950074083867635580345014452979417376332132708981075451964346623007982168171214700955645255349302604554911891849615521761649)
def q11EdgeS005G035082P07LogP6 : Rat := ((9201011388636223079913296316237495423787300962517245729833556367397875079344367475033691244713077655129451029205472980326928810467902241 : Rat) / 3743768328034966696122840153369561233362921919081901347410536452603856144790605410479589915936013428417120234974352045817382554003912709940645970721)
theorem q11EdgeS005G035082P07LogH6_exact : hsum (q11EdgeS005G035082P07LogY ^ 2) 6 0 = q11EdgeS005G035082P07LogH6 := by
  have hBridge1 : q11EdgeS005G035082P07LogY = N3.frac (-213953615929) (1985069639623) := by simp only [q11EdgeS005G035082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1985069639623 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1985069639623 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3940501474152987091582129 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-213953615929 : Int) * (-213953615929 : Int) * (3940501474152987091582129 : Int) = (45776149769094042533041 : Int) * 1985069639623 * 1985069639623 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082P07LogY * q11EdgeS005G035082P07LogY) = N3.frac (45776149769094042533041) (3940501474152987091582129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P07LogY ^ 2) = (q11EdgeS005G035082P07LogY * q11EdgeS005G035082P07LogY) := pow_two q11EdgeS005G035082P07LogY
  have hBridge8 : (q11EdgeS005G035082P07LogY ^ 2) = N3.frac (45776149769094042533041) (3940501474152987091582129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082P07LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G035082P07LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G035082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G035082P07LogH5_exact : hsum (q11EdgeS005G035082P07LogY ^ 2) 5 1 = q11EdgeS005G035082P07LogH5 := by
  have hBridge1 : q11EdgeS005G035082P07LogY = N3.frac (-213953615929) (1985069639623) := by simp only [q11EdgeS005G035082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1985069639623 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1985069639623 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3940501474152987091582129 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-213953615929 : Int) * (-213953615929 : Int) * (3940501474152987091582129 : Int) = (45776149769094042533041 : Int) * 1985069639623 * 1985069639623 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082P07LogY * q11EdgeS005G035082P07LogY) = N3.frac (45776149769094042533041) (3940501474152987091582129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P07LogY ^ 2) = (q11EdgeS005G035082P07LogY * q11EdgeS005G035082P07LogY) := pow_two q11EdgeS005G035082P07LogY
  have hBridge8 : (q11EdgeS005G035082P07LogY ^ 2) = N3.frac (45776149769094042533041) (3940501474152987091582129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082P07LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G035082P07LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G035082P07LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G035082P07LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3940501474152987091582129 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (45776149769094042533041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3940501474152987091582129 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G035082P07LogY ^ 2) * q11EdgeS005G035082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G035082P07LogY ^ 2) * q11EdgeS005G035082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G035082P07LogY ^ 2) * q11EdgeS005G035082P07LogH6)) = q11EdgeS005G035082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G035082P07LogY ^ 2) 5 0 q11EdgeS005G035082P07LogH6 q11EdgeS005G035082P07LogH5 q11EdgeS005G035082P07LogH6_exact hBridge32
theorem q11EdgeS005G035082P07LogH4_exact : hsum (q11EdgeS005G035082P07LogY ^ 2) 4 2 = q11EdgeS005G035082P07LogH4 := by
  have hBridge1 : q11EdgeS005G035082P07LogY = N3.frac (-213953615929) (1985069639623) := by simp only [q11EdgeS005G035082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1985069639623 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1985069639623 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3940501474152987091582129 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-213953615929 : Int) * (-213953615929 : Int) * (3940501474152987091582129 : Int) = (45776149769094042533041 : Int) * 1985069639623 * 1985069639623 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082P07LogY * q11EdgeS005G035082P07LogY) = N3.frac (45776149769094042533041) (3940501474152987091582129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P07LogY ^ 2) = (q11EdgeS005G035082P07LogY * q11EdgeS005G035082P07LogY) := pow_two q11EdgeS005G035082P07LogY
  have hBridge8 : (q11EdgeS005G035082P07LogY ^ 2) = N3.frac (45776149769094042533041) (3940501474152987091582129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082P07LogH4 = N3.frac (43757501563604704390200788) (390109645941145722066630771) := by simp only [q11EdgeS005G035082P07LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G035082P07LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G035082P07LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3940501474152987091582129 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (43345516215682858007403419 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (45776149769094042533041 : Int) * (1 : Int) * (43345516215682858007403419 : Int) = (45776149769094042533041 : Int) * 3940501474152987091582129 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G035082P07LogY ^ 2) * q11EdgeS005G035082P07LogH5) = N3.frac (45776149769094042533041) (43345516215682858007403419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (43345516215682858007403419 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (390109645941145722066630771 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 43345516215682858007403419 + (45776149769094042533041 : Int) * 9) * (390109645941145722066630771 : Int) = (43757501563604704390200788 : Int) * 9 * 43345516215682858007403419 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G035082P07LogY ^ 2) * q11EdgeS005G035082P07LogH5)) = N3.frac (43757501563604704390200788) (390109645941145722066630771) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (390109645941145722066630771 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (390109645941145722066630771 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (43757501563604704390200788 : Int) * 390109645941145722066630771 = (43757501563604704390200788 : Int) * 390109645941145722066630771 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G035082P07LogY ^ 2) * q11EdgeS005G035082P07LogH5)) = q11EdgeS005G035082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G035082P07LogY ^ 2) 4 1 q11EdgeS005G035082P07LogH5 q11EdgeS005G035082P07LogH4 q11EdgeS005G035082P07LogH5_exact hBridge32
theorem q11EdgeS005G035082P07LogH3_exact : hsum (q11EdgeS005G035082P07LogY ^ 2) 3 3 = q11EdgeS005G035082P07LogH3 := by
  have hBridge1 : q11EdgeS005G035082P07LogY = N3.frac (-213953615929) (1985069639623) := by simp only [q11EdgeS005G035082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1985069639623 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1985069639623 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3940501474152987091582129 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-213953615929 : Int) * (-213953615929 : Int) * (3940501474152987091582129 : Int) = (45776149769094042533041 : Int) * 1985069639623 * 1985069639623 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082P07LogY * q11EdgeS005G035082P07LogY) = N3.frac (45776149769094042533041) (3940501474152987091582129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P07LogY ^ 2) = (q11EdgeS005G035082P07LogY * q11EdgeS005G035082P07LogY) := pow_two q11EdgeS005G035082P07LogY
  have hBridge8 : (q11EdgeS005G035082P07LogY ^ 2) = N3.frac (45776149769094042533041) (3940501474152987091582129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082P07LogH3 = N3.frac (221606997789723303577254369798816642448405380677945) (1537227634912384575183022858647398021867302865091459) := by simp only [q11EdgeS005G035082P07LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G035082P07LogH4 = N3.frac (43757501563604704390200788) (390109645941145722066630771) := by simp only [q11EdgeS005G035082P07LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3940501474152987091582129 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (390109645941145722066630771 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1537227634912384575183022858647398021867302865091459 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (45776149769094042533041 : Int) * (43757501563604704390200788 : Int) * (1537227634912384575183022858647398021867302865091459 : Int) = (2003049945096935693965389992045496467362114236308 : Int) * 3940501474152987091582129 * 390109645941145722066630771 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G035082P07LogY ^ 2) * q11EdgeS005G035082P07LogH4) = N3.frac (2003049945096935693965389992045496467362114236308) (1537227634912384575183022858647398021867302865091459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1537227634912384575183022858647398021867302865091459 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1537227634912384575183022858647398021867302865091459 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1537227634912384575183022858647398021867302865091459 + (2003049945096935693965389992045496467362114236308 : Int) * 7) * (1537227634912384575183022858647398021867302865091459 : Int) = (221606997789723303577254369798816642448405380677945 : Int) * 7 * 1537227634912384575183022858647398021867302865091459 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G035082P07LogY ^ 2) * q11EdgeS005G035082P07LogH4)) = N3.frac (221606997789723303577254369798816642448405380677945) (1537227634912384575183022858647398021867302865091459) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1537227634912384575183022858647398021867302865091459 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1537227634912384575183022858647398021867302865091459 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (221606997789723303577254369798816642448405380677945 : Int) * 1537227634912384575183022858647398021867302865091459 = (221606997789723303577254369798816642448405380677945 : Int) * 1537227634912384575183022858647398021867302865091459 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G035082P07LogY ^ 2) * q11EdgeS005G035082P07LogH4)) = q11EdgeS005G035082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G035082P07LogY ^ 2) 3 2 q11EdgeS005G035082P07LogH4 q11EdgeS005G035082P07LogH3 q11EdgeS005G035082P07LogH4_exact hBridge32
theorem q11EdgeS005G035082P07LogH2_exact : hsum (q11EdgeS005G035082P07LogY ^ 2) 2 4 = q11EdgeS005G035082P07LogH2 := by
  have hBridge1 : q11EdgeS005G035082P07LogY = N3.frac (-213953615929) (1985069639623) := by simp only [q11EdgeS005G035082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1985069639623 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1985069639623 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3940501474152987091582129 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-213953615929 : Int) * (-213953615929 : Int) * (3940501474152987091582129 : Int) = (45776149769094042533041 : Int) * 1985069639623 * 1985069639623 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082P07LogY * q11EdgeS005G035082P07LogY) = N3.frac (45776149769094042533041) (3940501474152987091582129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P07LogY ^ 2) = (q11EdgeS005G035082P07LogY * q11EdgeS005G035082P07LogY) := pow_two q11EdgeS005G035082P07LogY
  have hBridge8 : (q11EdgeS005G035082P07LogY ^ 2) = N3.frac (45776149769094042533041) (3940501474152987091582129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082P07LogH2 = N3.frac (6108169337084469596313653967997534794736757676102297670334939275036807339936) (30287238807404806321642429680950992657652393520317507753642324554542974681055) := by simp only [q11EdgeS005G035082P07LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G035082P07LogH3 = N3.frac (221606997789723303577254369798816642448405380677945) (1537227634912384575183022858647398021867302865091459) := by simp only [q11EdgeS005G035082P07LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3940501474152987091582129 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1537227634912384575183022858647398021867302865091459 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (6057447761480961264328485936190198531530478704063501550728464910908594936211 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (45776149769094042533041 : Int) * (221606997789723303577254369798816642448405380677945 : Int) * (6057447761480961264328485936190198531530478704063501550728464910908594936211 : Int) = (10144315120701666397033606361467252641255794407759223921294872825642480745 : Int) * 3940501474152987091582129 * 1537227634912384575183022858647398021867302865091459 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G035082P07LogY ^ 2) * q11EdgeS005G035082P07LogH3) = N3.frac (10144315120701666397033606361467252641255794407759223921294872825642480745) (6057447761480961264328485936190198531530478704063501550728464910908594936211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (6057447761480961264328485936190198531530478704063501550728464910908594936211 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (30287238807404806321642429680950992657652393520317507753642324554542974681055 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 6057447761480961264328485936190198531530478704063501550728464910908594936211 + (10144315120701666397033606361467252641255794407759223921294872825642480745 : Int) * 5) * (30287238807404806321642429680950992657652393520317507753642324554542974681055 : Int) = (6108169337084469596313653967997534794736757676102297670334939275036807339936 : Int) * 5 * 6057447761480961264328485936190198531530478704063501550728464910908594936211 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G035082P07LogY ^ 2) * q11EdgeS005G035082P07LogH3)) = N3.frac (6108169337084469596313653967997534794736757676102297670334939275036807339936) (30287238807404806321642429680950992657652393520317507753642324554542974681055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (30287238807404806321642429680950992657652393520317507753642324554542974681055 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (30287238807404806321642429680950992657652393520317507753642324554542974681055 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (6108169337084469596313653967997534794736757676102297670334939275036807339936 : Int) * 30287238807404806321642429680950992657652393520317507753642324554542974681055 = (6108169337084469596313653967997534794736757676102297670334939275036807339936 : Int) * 30287238807404806321642429680950992657652393520317507753642324554542974681055 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G035082P07LogY ^ 2) * q11EdgeS005G035082P07LogH3)) = q11EdgeS005G035082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G035082P07LogY ^ 2) 2 3 q11EdgeS005G035082P07LogH3 q11EdgeS005G035082P07LogH2 q11EdgeS005G035082P07LogH3_exact hBridge32
theorem q11EdgeS005G035082P07LogH1_exact : hsum (q11EdgeS005G035082P07LogY ^ 2) 1 5 = q11EdgeS005G035082P07LogH1 := by
  have hBridge1 : q11EdgeS005G035082P07LogY = N3.frac (-213953615929) (1985069639623) := by simp only [q11EdgeS005G035082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1985069639623 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1985069639623 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3940501474152987091582129 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-213953615929 : Int) * (-213953615929 : Int) * (3940501474152987091582129 : Int) = (45776149769094042533041 : Int) * 1985069639623 * 1985069639623 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082P07LogY * q11EdgeS005G035082P07LogY) = N3.frac (45776149769094042533041) (3940501474152987091582129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P07LogY ^ 2) = (q11EdgeS005G035082P07LogY * q11EdgeS005G035082P07LogY) := pow_two q11EdgeS005G035082P07LogY
  have hBridge8 : (q11EdgeS005G035082P07LogY ^ 2) = N3.frac (45776149769094042533041) (3940501474152987091582129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082P07LogH1 = N3.frac (40061911530590099221199737875974307055026600166045962158975978653069556828712605093956475938969780741) (119346909168602198002314762877010974447514570474438107229901163871151579486239360656622804569112866095) := by simp only [q11EdgeS005G035082P07LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G035082P07LogH2 = N3.frac (6108169337084469596313653967997534794736757676102297670334939275036807339936) (30287238807404806321642429680950992657652393520317507753642324554542974681055) := by simp only [q11EdgeS005G035082P07LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3940501474152987091582129 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (30287238807404806321642429680950992657652393520317507753642324554542974681055 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (119346909168602198002314762877010974447514570474438107229901163871151579486239360656622804569112866095 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (45776149769094042533041 : Int) * (6108169337084469596313653967997534794736757676102297670334939275036807339936 : Int) * (119346909168602198002314762877010974447514570474438107229901163871151579486239360656622804569112866095 : Int) = (279608474389366553761483583637315572521743341233259749008924029352363666632818208415541082598825376 : Int) * 3940501474152987091582129 * 30287238807404806321642429680950992657652393520317507753642324554542974681055 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G035082P07LogY ^ 2) * q11EdgeS005G035082P07LogH2) = N3.frac (279608474389366553761483583637315572521743341233259749008924029352363666632818208415541082598825376) (119346909168602198002314762877010974447514570474438107229901163871151579486239360656622804569112866095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (119346909168602198002314762877010974447514570474438107229901163871151579486239360656622804569112866095 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (119346909168602198002314762877010974447514570474438107229901163871151579486239360656622804569112866095 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 119346909168602198002314762877010974447514570474438107229901163871151579486239360656622804569112866095 + (279608474389366553761483583637315572521743341233259749008924029352363666632818208415541082598825376 : Int) * 3) * (119346909168602198002314762877010974447514570474438107229901163871151579486239360656622804569112866095 : Int) = (40061911530590099221199737875974307055026600166045962158975978653069556828712605093956475938969780741 : Int) * 3 * 119346909168602198002314762877010974447514570474438107229901163871151579486239360656622804569112866095 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G035082P07LogY ^ 2) * q11EdgeS005G035082P07LogH2)) = N3.frac (40061911530590099221199737875974307055026600166045962158975978653069556828712605093956475938969780741) (119346909168602198002314762877010974447514570474438107229901163871151579486239360656622804569112866095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (119346909168602198002314762877010974447514570474438107229901163871151579486239360656622804569112866095 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (119346909168602198002314762877010974447514570474438107229901163871151579486239360656622804569112866095 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (40061911530590099221199737875974307055026600166045962158975978653069556828712605093956475938969780741 : Int) * 119346909168602198002314762877010974447514570474438107229901163871151579486239360656622804569112866095 = (40061911530590099221199737875974307055026600166045962158975978653069556828712605093956475938969780741 : Int) * 119346909168602198002314762877010974447514570474438107229901163871151579486239360656622804569112866095 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G035082P07LogY ^ 2) * q11EdgeS005G035082P07LogH2)) = q11EdgeS005G035082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G035082P07LogY ^ 2) 1 4 q11EdgeS005G035082P07LogH2 q11EdgeS005G035082P07LogH1 q11EdgeS005G035082P07LogH2_exact hBridge32
theorem q11EdgeS005G035082P07LogH0_exact : hsum (q11EdgeS005G035082P07LogY ^ 2) 0 6 = q11EdgeS005G035082P07LogH0 := by
  have hBridge1 : q11EdgeS005G035082P07LogY = N3.frac (-213953615929) (1985069639623) := by simp only [q11EdgeS005G035082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1985069639623 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1985069639623 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3940501474152987091582129 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-213953615929 : Int) * (-213953615929 : Int) * (3940501474152987091582129 : Int) = (45776149769094042533041 : Int) * 1985069639623 * 1985069639623 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082P07LogY * q11EdgeS005G035082P07LogY) = N3.frac (45776149769094042533041) (3940501474152987091582129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P07LogY ^ 2) = (q11EdgeS005G035082P07LogY * q11EdgeS005G035082P07LogY) := pow_two q11EdgeS005G035082P07LogY
  have hBridge8 : (q11EdgeS005G035082P07LogY ^ 2) = N3.frac (45776149769094042533041) (3940501474152987091582129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082P07LogH0 = N3.frac (472120551576740100201319164823973980255669443772043438373129818648930092303884088467757640789596556428244400751493519289979636) (470286671514479612270782154224811601284405690945632348722351578388951173244751276973044401397904789254681386465559683272016255) := by simp only [q11EdgeS005G035082P07LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G035082P07LogH1 = N3.frac (40061911530590099221199737875974307055026600166045962158975978653069556828712605093956475938969780741) (119346909168602198002314762877010974447514570474438107229901163871151579486239360656622804569112866095) := by simp only [q11EdgeS005G035082P07LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3940501474152987091582129 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (119346909168602198002314762877010974447514570474438107229901163871151579486239360656622804569112866095 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (470286671514479612270782154224811601284405690945632348722351578388951173244751276973044401397904789254681386465559683272016255 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (45776149769094042533041 : Int) * (40061911530590099221199737875974307055026600166045962158975978653069556828712605093956475938969780741 : Int) * (470286671514479612270782154224811601284405690945632348722351578388951173244751276973044401397904789254681386465559683272016255 : Int) = (1833880062260487930537010599162378971263752826411089650778240259978919059132811494713239391691767173563014285933836017963381 : Int) * 3940501474152987091582129 * 119346909168602198002314762877010974447514570474438107229901163871151579486239360656622804569112866095 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G035082P07LogY ^ 2) * q11EdgeS005G035082P07LogH1) = N3.frac (1833880062260487930537010599162378971263752826411089650778240259978919059132811494713239391691767173563014285933836017963381) (470286671514479612270782154224811601284405690945632348722351578388951173244751276973044401397904789254681386465559683272016255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (470286671514479612270782154224811601284405690945632348722351578388951173244751276973044401397904789254681386465559683272016255 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (470286671514479612270782154224811601284405690945632348722351578388951173244751276973044401397904789254681386465559683272016255 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 470286671514479612270782154224811601284405690945632348722351578388951173244751276973044401397904789254681386465559683272016255 + (1833880062260487930537010599162378971263752826411089650778240259978919059132811494713239391691767173563014285933836017963381 : Int) * 1) * (470286671514479612270782154224811601284405690945632348722351578388951173244751276973044401397904789254681386465559683272016255 : Int) = (472120551576740100201319164823973980255669443772043438373129818648930092303884088467757640789596556428244400751493519289979636 : Int) * 1 * 470286671514479612270782154224811601284405690945632348722351578388951173244751276973044401397904789254681386465559683272016255 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G035082P07LogY ^ 2) * q11EdgeS005G035082P07LogH1)) = N3.frac (472120551576740100201319164823973980255669443772043438373129818648930092303884088467757640789596556428244400751493519289979636) (470286671514479612270782154224811601284405690945632348722351578388951173244751276973044401397904789254681386465559683272016255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (470286671514479612270782154224811601284405690945632348722351578388951173244751276973044401397904789254681386465559683272016255 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (470286671514479612270782154224811601284405690945632348722351578388951173244751276973044401397904789254681386465559683272016255 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (472120551576740100201319164823973980255669443772043438373129818648930092303884088467757640789596556428244400751493519289979636 : Int) * 470286671514479612270782154224811601284405690945632348722351578388951173244751276973044401397904789254681386465559683272016255 = (472120551576740100201319164823973980255669443772043438373129818648930092303884088467757640789596556428244400751493519289979636 : Int) * 470286671514479612270782154224811601284405690945632348722351578388951173244751276973044401397904789254681386465559683272016255 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G035082P07LogY ^ 2) * q11EdgeS005G035082P07LogH1)) = q11EdgeS005G035082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G035082P07LogY ^ 2) 0 5 q11EdgeS005G035082P07LogH1 q11EdgeS005G035082P07LogH0 q11EdgeS005G035082P07LogH1_exact hBridge32
theorem q11EdgeS005G035082P07LogP0_exact : (q11EdgeS005G035082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G035082P07LogP0 := by
  have hBridge1 : q11EdgeS005G035082P07LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G035082P07LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G035082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G035082P07LogP1_exact : (q11EdgeS005G035082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G035082P07LogP1 := by
  have hBridge1 : q11EdgeS005G035082P07LogP1 = N3.frac (45776149769094042533041) (3940501474152987091582129) := by simp only [q11EdgeS005G035082P07LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082P07LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G035082P07LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082P07LogY = N3.frac (-213953615929) (1985069639623) := by simp only [q11EdgeS005G035082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1985069639623 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1985069639623 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3940501474152987091582129 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-213953615929 : Int) * (-213953615929 : Int) * (3940501474152987091582129 : Int) = (45776149769094042533041 : Int) * 1985069639623 * 1985069639623 := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082P07LogY * q11EdgeS005G035082P07LogY) = N3.frac (45776149769094042533041) (3940501474152987091582129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P07LogY ^ 2) = (q11EdgeS005G035082P07LogY * q11EdgeS005G035082P07LogY) := pow_two q11EdgeS005G035082P07LogY
  have hBridge10 : (q11EdgeS005G035082P07LogY ^ 2) = N3.frac (45776149769094042533041) (3940501474152987091582129) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3940501474152987091582129 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3940501474152987091582129 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (45776149769094042533041 : Int) * (3940501474152987091582129 : Int) = (45776149769094042533041 : Int) * 1 * 3940501474152987091582129 := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082P07LogP0 * (q11EdgeS005G035082P07LogY ^ 2)) = N3.frac (45776149769094042533041) (3940501474152987091582129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3940501474152987091582129 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3940501474152987091582129 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (45776149769094042533041 : Int) * 3940501474152987091582129 = (45776149769094042533041 : Int) * 3940501474152987091582129 := by decide +kernel
  have hBridge19 : (q11EdgeS005G035082P07LogP0 * (q11EdgeS005G035082P07LogY ^ 2)) = q11EdgeS005G035082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P07LogY ^ 2) 0 q11EdgeS005G035082P07LogP0 q11EdgeS005G035082P07LogP1 q11EdgeS005G035082P07LogP0_exact hBridge19
theorem q11EdgeS005G035082P07LogP2_exact : (q11EdgeS005G035082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G035082P07LogP2 := by
  have hBridge1 : q11EdgeS005G035082P07LogP2 = N3.frac (2095455887682528563515290738033078767576707681) (15527551867801864395788109683307050725932352172641) := by simp only [q11EdgeS005G035082P07LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082P07LogP1 = N3.frac (45776149769094042533041) (3940501474152987091582129) := by simp only [q11EdgeS005G035082P07LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082P07LogY = N3.frac (-213953615929) (1985069639623) := by simp only [q11EdgeS005G035082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1985069639623 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1985069639623 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3940501474152987091582129 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-213953615929 : Int) * (-213953615929 : Int) * (3940501474152987091582129 : Int) = (45776149769094042533041 : Int) * 1985069639623 * 1985069639623 := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082P07LogY * q11EdgeS005G035082P07LogY) = N3.frac (45776149769094042533041) (3940501474152987091582129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P07LogY ^ 2) = (q11EdgeS005G035082P07LogY * q11EdgeS005G035082P07LogY) := pow_two q11EdgeS005G035082P07LogY
  have hBridge10 : (q11EdgeS005G035082P07LogY ^ 2) = N3.frac (45776149769094042533041) (3940501474152987091582129) := hBridge9.trans hBridge8
  have hInt11 : (3940501474152987091582129 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3940501474152987091582129 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (15527551867801864395788109683307050725932352172641 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (45776149769094042533041 : Int) * (45776149769094042533041 : Int) * (15527551867801864395788109683307050725932352172641 : Int) = (2095455887682528563515290738033078767576707681 : Int) * 3940501474152987091582129 * 3940501474152987091582129 := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082P07LogP1 * (q11EdgeS005G035082P07LogY ^ 2)) = N3.frac (2095455887682528563515290738033078767576707681) (15527551867801864395788109683307050725932352172641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15527551867801864395788109683307050725932352172641 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (15527551867801864395788109683307050725932352172641 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2095455887682528563515290738033078767576707681 : Int) * 15527551867801864395788109683307050725932352172641 = (2095455887682528563515290738033078767576707681 : Int) * 15527551867801864395788109683307050725932352172641 := by decide +kernel
  have hBridge19 : (q11EdgeS005G035082P07LogP1 * (q11EdgeS005G035082P07LogY ^ 2)) = q11EdgeS005G035082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P07LogY ^ 2) 1 q11EdgeS005G035082P07LogP1 q11EdgeS005G035082P07LogP2 q11EdgeS005G035082P07LogP1_exact hBridge19
theorem q11EdgeS005G035082P07LogP3_exact : (q11EdgeS005G035082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G035082P07LogP3 := by
  have hBridge1 : q11EdgeS005G035082P07LogP3 = N3.frac (95921902549085331827649720123133571137105509086739463780592440987921) (61186341025060214791196827638284833651823017212762641926550150615238332689) := by simp only [q11EdgeS005G035082P07LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082P07LogP2 = N3.frac (2095455887682528563515290738033078767576707681) (15527551867801864395788109683307050725932352172641) := by simp only [q11EdgeS005G035082P07LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082P07LogY = N3.frac (-213953615929) (1985069639623) := by simp only [q11EdgeS005G035082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1985069639623 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1985069639623 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3940501474152987091582129 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-213953615929 : Int) * (-213953615929 : Int) * (3940501474152987091582129 : Int) = (45776149769094042533041 : Int) * 1985069639623 * 1985069639623 := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082P07LogY * q11EdgeS005G035082P07LogY) = N3.frac (45776149769094042533041) (3940501474152987091582129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P07LogY ^ 2) = (q11EdgeS005G035082P07LogY * q11EdgeS005G035082P07LogY) := pow_two q11EdgeS005G035082P07LogY
  have hBridge10 : (q11EdgeS005G035082P07LogY ^ 2) = N3.frac (45776149769094042533041) (3940501474152987091582129) := hBridge9.trans hBridge8
  have hInt11 : (15527551867801864395788109683307050725932352172641 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3940501474152987091582129 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (61186341025060214791196827638284833651823017212762641926550150615238332689 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2095455887682528563515290738033078767576707681 : Int) * (45776149769094042533041 : Int) * (61186341025060214791196827638284833651823017212762641926550150615238332689 : Int) = (95921902549085331827649720123133571137105509086739463780592440987921 : Int) * 15527551867801864395788109683307050725932352172641 * 3940501474152987091582129 := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082P07LogP2 * (q11EdgeS005G035082P07LogY ^ 2)) = N3.frac (95921902549085331827649720123133571137105509086739463780592440987921) (61186341025060214791196827638284833651823017212762641926550150615238332689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (61186341025060214791196827638284833651823017212762641926550150615238332689 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (61186341025060214791196827638284833651823017212762641926550150615238332689 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (95921902549085331827649720123133571137105509086739463780592440987921 : Int) * 61186341025060214791196827638284833651823017212762641926550150615238332689 = (95921902549085331827649720123133571137105509086739463780592440987921 : Int) * 61186341025060214791196827638284833651823017212762641926550150615238332689 := by decide +kernel
  have hBridge19 : (q11EdgeS005G035082P07LogP2 * (q11EdgeS005G035082P07LogY ^ 2)) = q11EdgeS005G035082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P07LogY ^ 2) 2 q11EdgeS005G035082P07LogP2 q11EdgeS005G035082P07LogP3 q11EdgeS005G035082P07LogP2_exact hBridge19
theorem q11EdgeS005G035082P07LogP4_exact : (q11EdgeS005G035082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G035082P07LogP4 := by
  have hBridge1 : q11EdgeS005G035082P07LogP4 = N3.frac (4390935377223373762393384023070225671686011608561693674682543355969911003346410403324397761) (241104867007277167681443965408102978681847617120076984302830634083134504012604769003278393068914881) := by simp only [q11EdgeS005G035082P07LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082P07LogP3 = N3.frac (95921902549085331827649720123133571137105509086739463780592440987921) (61186341025060214791196827638284833651823017212762641926550150615238332689) := by simp only [q11EdgeS005G035082P07LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082P07LogY = N3.frac (-213953615929) (1985069639623) := by simp only [q11EdgeS005G035082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1985069639623 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1985069639623 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3940501474152987091582129 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-213953615929 : Int) * (-213953615929 : Int) * (3940501474152987091582129 : Int) = (45776149769094042533041 : Int) * 1985069639623 * 1985069639623 := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082P07LogY * q11EdgeS005G035082P07LogY) = N3.frac (45776149769094042533041) (3940501474152987091582129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P07LogY ^ 2) = (q11EdgeS005G035082P07LogY * q11EdgeS005G035082P07LogY) := pow_two q11EdgeS005G035082P07LogY
  have hBridge10 : (q11EdgeS005G035082P07LogY ^ 2) = N3.frac (45776149769094042533041) (3940501474152987091582129) := hBridge9.trans hBridge8
  have hInt11 : (61186341025060214791196827638284833651823017212762641926550150615238332689 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3940501474152987091582129 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (241104867007277167681443965408102978681847617120076984302830634083134504012604769003278393068914881 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (95921902549085331827649720123133571137105509086739463780592440987921 : Int) * (45776149769094042533041 : Int) * (241104867007277167681443965408102978681847617120076984302830634083134504012604769003278393068914881 : Int) = (4390935377223373762393384023070225671686011608561693674682543355969911003346410403324397761 : Int) * 61186341025060214791196827638284833651823017212762641926550150615238332689 * 3940501474152987091582129 := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082P07LogP3 * (q11EdgeS005G035082P07LogY ^ 2)) = N3.frac (4390935377223373762393384023070225671686011608561693674682543355969911003346410403324397761) (241104867007277167681443965408102978681847617120076984302830634083134504012604769003278393068914881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (241104867007277167681443965408102978681847617120076984302830634083134504012604769003278393068914881 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (241104867007277167681443965408102978681847617120076984302830634083134504012604769003278393068914881 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4390935377223373762393384023070225671686011608561693674682543355969911003346410403324397761 : Int) * 241104867007277167681443965408102978681847617120076984302830634083134504012604769003278393068914881 = (4390935377223373762393384023070225671686011608561693674682543355969911003346410403324397761 : Int) * 241104867007277167681443965408102978681847617120076984302830634083134504012604769003278393068914881 := by decide +kernel
  have hBridge19 : (q11EdgeS005G035082P07LogP3 * (q11EdgeS005G035082P07LogY ^ 2)) = q11EdgeS005G035082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P07LogY ^ 2) 3 q11EdgeS005G035082P07LogP3 q11EdgeS005G035082P07LogP4 q11EdgeS005G035082P07LogP3_exact hBridge19
theorem q11EdgeS005G035082P07LogP5_exact : (q11EdgeS005G035082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G035082P07LogP5 := by
  have hBridge1 : q11EdgeS005G035082P07LogP5 = N3.frac (201000115454190603400077991860681773851956873339785550493443740828602780135526058191251361661187648021680268921201) (950074083867635580345014452979417376332132708981075451964346623007982168171214700955645255349302604554911891849615521761649) := by simp only [q11EdgeS005G035082P07LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082P07LogP4 = N3.frac (4390935377223373762393384023070225671686011608561693674682543355969911003346410403324397761) (241104867007277167681443965408102978681847617120076984302830634083134504012604769003278393068914881) := by simp only [q11EdgeS005G035082P07LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082P07LogY = N3.frac (-213953615929) (1985069639623) := by simp only [q11EdgeS005G035082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1985069639623 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1985069639623 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3940501474152987091582129 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-213953615929 : Int) * (-213953615929 : Int) * (3940501474152987091582129 : Int) = (45776149769094042533041 : Int) * 1985069639623 * 1985069639623 := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082P07LogY * q11EdgeS005G035082P07LogY) = N3.frac (45776149769094042533041) (3940501474152987091582129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P07LogY ^ 2) = (q11EdgeS005G035082P07LogY * q11EdgeS005G035082P07LogY) := pow_two q11EdgeS005G035082P07LogY
  have hBridge10 : (q11EdgeS005G035082P07LogY ^ 2) = N3.frac (45776149769094042533041) (3940501474152987091582129) := hBridge9.trans hBridge8
  have hInt11 : (241104867007277167681443965408102978681847617120076984302830634083134504012604769003278393068914881 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3940501474152987091582129 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (950074083867635580345014452979417376332132708981075451964346623007982168171214700955645255349302604554911891849615521761649 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4390935377223373762393384023070225671686011608561693674682543355969911003346410403324397761 : Int) * (45776149769094042533041 : Int) * (950074083867635580345014452979417376332132708981075451964346623007982168171214700955645255349302604554911891849615521761649 : Int) = (201000115454190603400077991860681773851956873339785550493443740828602780135526058191251361661187648021680268921201 : Int) * 241104867007277167681443965408102978681847617120076984302830634083134504012604769003278393068914881 * 3940501474152987091582129 := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082P07LogP4 * (q11EdgeS005G035082P07LogY ^ 2)) = N3.frac (201000115454190603400077991860681773851956873339785550493443740828602780135526058191251361661187648021680268921201) (950074083867635580345014452979417376332132708981075451964346623007982168171214700955645255349302604554911891849615521761649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (950074083867635580345014452979417376332132708981075451964346623007982168171214700955645255349302604554911891849615521761649 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (950074083867635580345014452979417376332132708981075451964346623007982168171214700955645255349302604554911891849615521761649 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (201000115454190603400077991860681773851956873339785550493443740828602780135526058191251361661187648021680268921201 : Int) * 950074083867635580345014452979417376332132708981075451964346623007982168171214700955645255349302604554911891849615521761649 = (201000115454190603400077991860681773851956873339785550493443740828602780135526058191251361661187648021680268921201 : Int) * 950074083867635580345014452979417376332132708981075451964346623007982168171214700955645255349302604554911891849615521761649 := by decide +kernel
  have hBridge19 : (q11EdgeS005G035082P07LogP4 * (q11EdgeS005G035082P07LogY ^ 2)) = q11EdgeS005G035082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P07LogY ^ 2) 4 q11EdgeS005G035082P07LogP4 q11EdgeS005G035082P07LogP5 q11EdgeS005G035082P07LogP4_exact hBridge19
theorem q11EdgeS005G035082P07LogP6_exact : (q11EdgeS005G035082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G035082P07LogP6 := by
  have hBridge1 : q11EdgeS005G035082P07LogP6 = N3.frac (9201011388636223079913296316237495423787300962517245729833556367397875079344367475033691244713077655129451029205472980326928810467902241) (3743768328034966696122840153369561233362921919081901347410536452603856144790605410479589915936013428417120234974352045817382554003912709940645970721) := by simp only [q11EdgeS005G035082P07LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082P07LogP5 = N3.frac (201000115454190603400077991860681773851956873339785550493443740828602780135526058191251361661187648021680268921201) (950074083867635580345014452979417376332132708981075451964346623007982168171214700955645255349302604554911891849615521761649) := by simp only [q11EdgeS005G035082P07LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082P07LogY = N3.frac (-213953615929) (1985069639623) := by simp only [q11EdgeS005G035082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1985069639623 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1985069639623 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3940501474152987091582129 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-213953615929 : Int) * (-213953615929 : Int) * (3940501474152987091582129 : Int) = (45776149769094042533041 : Int) * 1985069639623 * 1985069639623 := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082P07LogY * q11EdgeS005G035082P07LogY) = N3.frac (45776149769094042533041) (3940501474152987091582129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P07LogY ^ 2) = (q11EdgeS005G035082P07LogY * q11EdgeS005G035082P07LogY) := pow_two q11EdgeS005G035082P07LogY
  have hBridge10 : (q11EdgeS005G035082P07LogY ^ 2) = N3.frac (45776149769094042533041) (3940501474152987091582129) := hBridge9.trans hBridge8
  have hInt11 : (950074083867635580345014452979417376332132708981075451964346623007982168171214700955645255349302604554911891849615521761649 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3940501474152987091582129 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3743768328034966696122840153369561233362921919081901347410536452603856144790605410479589915936013428417120234974352045817382554003912709940645970721 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (201000115454190603400077991860681773851956873339785550493443740828602780135526058191251361661187648021680268921201 : Int) * (45776149769094042533041 : Int) * (3743768328034966696122840153369561233362921919081901347410536452603856144790605410479589915936013428417120234974352045817382554003912709940645970721 : Int) = (9201011388636223079913296316237495423787300962517245729833556367397875079344367475033691244713077655129451029205472980326928810467902241 : Int) * 950074083867635580345014452979417376332132708981075451964346623007982168171214700955645255349302604554911891849615521761649 * 3940501474152987091582129 := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082P07LogP5 * (q11EdgeS005G035082P07LogY ^ 2)) = N3.frac (9201011388636223079913296316237495423787300962517245729833556367397875079344367475033691244713077655129451029205472980326928810467902241) (3743768328034966696122840153369561233362921919081901347410536452603856144790605410479589915936013428417120234974352045817382554003912709940645970721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3743768328034966696122840153369561233362921919081901347410536452603856144790605410479589915936013428417120234974352045817382554003912709940645970721 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3743768328034966696122840153369561233362921919081901347410536452603856144790605410479589915936013428417120234974352045817382554003912709940645970721 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (9201011388636223079913296316237495423787300962517245729833556367397875079344367475033691244713077655129451029205472980326928810467902241 : Int) * 3743768328034966696122840153369561233362921919081901347410536452603856144790605410479589915936013428417120234974352045817382554003912709940645970721 = (9201011388636223079913296316237495423787300962517245729833556367397875079344367475033691244713077655129451029205472980326928810467902241 : Int) * 3743768328034966696122840153369561233362921919081901347410536452603856144790605410479589915936013428417120234974352045817382554003912709940645970721 := by decide +kernel
  have hBridge19 : (q11EdgeS005G035082P07LogP5 * (q11EdgeS005G035082P07LogY ^ 2)) = q11EdgeS005G035082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P07LogY ^ 2) 5 q11EdgeS005G035082P07LogP5 q11EdgeS005G035082P07LogP6 q11EdgeS005G035082P07LogP5_exact hBridge19
def q11EdgeS005G035082P07LogPositive : QI := ⟨((524185311197 : Rat) / 1099511627776), ((524185311201 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G035082P07LogPositive_exact : logPos q11EdgeS005G035082P07LogArgument q11EdgeS005G035082P07LogK = q11EdgeS005G035082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G035082P07LogArgument q11EdgeS005G035082P07LogK q11EdgeS005G035082P07LogDown q11EdgeS005G035082P07LogUp q11EdgeS005G035082P07LogY q11EdgeS005G035082P07LogH0 q11EdgeS005G035082P07LogP6 q11EdgeS005G035082P07LogPositive
    q11EdgeS005G035082P07LogDown_exact q11EdgeS005G035082P07LogUp_exact q11EdgeS005G035082P07LogY_exact q11EdgeS005G035082P07LogH0_exact q11EdgeS005G035082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G035082P07LogDown = N3.frac (885558011847) (1099511627776) := by simp only [q11EdgeS005G035082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G035082P07LogUp = N3.frac (110694751481) (137438953472) := by simp only [q11EdgeS005G035082P07LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G035082P07LogY = N3.frac (-213953615929) (1985069639623) := by simp only [q11EdgeS005G035082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G035082P07LogH0 = N3.frac (472120551576740100201319164823973980255669443772043438373129818648930092303884088467757640789596556428244400751493519289979636) (470286671514479612270782154224811601284405690945632348722351578388951173244751276973044401397904789254681386465559683272016255) := by simp only [q11EdgeS005G035082P07LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G035082P07LogP6 = N3.frac (9201011388636223079913296316237495423787300962517245729833556367397875079344367475033691244713077655129451029205472980326928810467902241) (3743768328034966696122840153369561233362921919081901347410536452603856144790605410479589915936013428417120234974352045817382554003912709940645970721) := by simp only [q11EdgeS005G035082P07LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (885558011847 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G035082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1985069639623 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-213953615929 : Int) * 1 < (0 : Int) * 1985069639623 := by decide +kernel
  have hBridge16 : q11EdgeS005G035082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G035082P07LogY) = N3.frac (213953615929) (1985069639623) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-213953615929) (1985069639623))
  have hInt18 : (1985069639623 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (470286671514479612270782154224811601284405690945632348722351578388951173244751276973044401397904789254681386465559683272016255 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (933551793542748223556742299579386372286704768855176720564129512197660540397901456957150308168116617433056142596874550173779328793448071865 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-213953615929 : Int) * (472120551576740100201319164823973980255669443772043438373129818648930092303884088467757640789596556428244400751493519289979636 : Int) * (933551793542748223556742299579386372286704768855176720564129512197660540397901456957150308168116617433056142596874550173779328793448071865 : Int) = (-101011899164237486768326016169895575863110929397584842841189197812870610655555735018964876377352485932909578566129803399300855818975221844 : Int) * 1985069639623 * 470286671514479612270782154224811601284405690945632348722351578388951173244751276973044401397904789254681386465559683272016255 := by decide +kernel
  have hBridge22 : (q11EdgeS005G035082P07LogY * q11EdgeS005G035082P07LogH0) = N3.frac (-101011899164237486768326016169895575863110929397584842841189197812870610655555735018964876377352485932909578566129803399300855818975221844) (933551793542748223556742299579386372286704768855176720564129512197660540397901456957150308168116617433056142596874550173779328793448071865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (933551793542748223556742299579386372286704768855176720564129512197660540397901456957150308168116617433056142596874550173779328793448071865 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (933551793542748223556742299579386372286704768855176720564129512197660540397901456957150308168116617433056142596874550173779328793448071865 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-101011899164237486768326016169895575863110929397584842841189197812870610655555735018964876377352485932909578566129803399300855818975221844 : Int) * (933551793542748223556742299579386372286704768855176720564129512197660540397901456957150308168116617433056142596874550173779328793448071865 : Int) = (-202023798328474973536652032339791151726221858795169685682378395625741221311111470037929752754704971865819157132259606798601711637950443688 : Int) * 1 * 933551793542748223556742299579386372286704768855176720564129512197660540397901456957150308168116617433056142596874550173779328793448071865 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G035082P07LogY * q11EdgeS005G035082P07LogH0)) = N3.frac (-202023798328474973536652032339791151726221858795169685682378395625741221311111470037929752754704971865819157132259606798601711637950443688) (933551793542748223556742299579386372286704768855176720564129512197660540397901456957150308168116617433056142596874550173779328793448071865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1985069639623 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (3743768328034966696122840153369561233362921919081901347410536452603856144790605410479589915936013428417120234974352045817382554003912709940645970721 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (7431640845764372587215373254588548966649366818282197474725871720203441537319621190976713542023927041075261572163998096238644370945674338853827426818962479478183 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (213953615929 : Int) * (9201011388636223079913296316237495423787300962517245729833556367397875079344367475033691244713077655129451029205472980326928810467902241 : Int) * (7431640845764372587215373254588548966649366818282197474725871720203441537319621190976713542023927041075261572163998096238644370945674338853827426818962479478183 : Int) = (1968589656802629427936934874664647622249883280721946817919724016126417381856765199882797872906511768429118482279241528057654699570974390853232396889 : Int) * 1985069639623 * 3743768328034966696122840153369561233362921919081901347410536452603856144790605410479589915936013428417120234974352045817382554003912709940645970721 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G035082P07LogY) * q11EdgeS005G035082P07LogP6) = N3.frac (1968589656802629427936934874664647622249883280721946817919724016126417381856765199882797872906511768429118482279241528057654699570974390853232396889) (7431640845764372587215373254588548966649366818282197474725871720203441537319621190976713542023927041075261572163998096238644370945674338853827426818962479478183) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1985069639623 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1985069639623 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3940501474152987091582129 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-213953615929 : Int) * (-213953615929 : Int) * (3940501474152987091582129 : Int) = (45776149769094042533041 : Int) * 1985069639623 * 1985069639623 := by decide +kernel
  have hBridge37 : (q11EdgeS005G035082P07LogY * q11EdgeS005G035082P07LogY) = N3.frac (45776149769094042533041) (3940501474152987091582129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G035082P07LogY ^ 2) = (q11EdgeS005G035082P07LogY * q11EdgeS005G035082P07LogY) := pow_two q11EdgeS005G035082P07LogY
  have hBridge39 : (q11EdgeS005G035082P07LogY ^ 2) = N3.frac (45776149769094042533041) (3940501474152987091582129) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (3940501474152987091582129 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (3940501474152987091582129 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 3940501474152987091582129 - (45776149769094042533041 : Int) * 1) * (3940501474152987091582129 : Int) = (3894725324383893049049088 : Int) * 1 * 3940501474152987091582129 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G035082P07LogY ^ 2)) = N3.frac (3894725324383893049049088) (3940501474152987091582129) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (7431640845764372587215373254588548966649366818282197474725871720203441537319621190976713542023927041075261572163998096238644370945674338853827426818962479478183 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3940501474152987091582129 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (7345308710979687327900662430173310107507628827837915911510809235468167663779245304813345681245742869040008324175962461210452043442576919341834667642906556235776 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3894725324383893049049088 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1968589656802629427936934874664647622249883280721946817919724016126417381856765199882797872906511768429118482279241528057654699570974390853232396889 : Int) * 3940501474152987091582129 * (7345308710979687327900662430173310107507628827837915911510809235468167663779245304813345681245742869040008324175962461210452043442576919341834667642906556235776 : Int) = (1968589656802629427936934874664647622249883280721946817919724016126417381856765199882797872906511768429118482279241528057654699570974390853232396889 : Int) * 7431640845764372587215373254588548966649366818282197474725871720203441537319621190976713542023927041075261572163998096238644370945674338853827426818962479478183 * (3894725324383893049049088 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G035082P07LogY) * q11EdgeS005G035082P07LogP6) / ((1 : Rat) - (q11EdgeS005G035082P07LogY ^ 2))) = N3.frac (1968589656802629427936934874664647622249883280721946817919724016126417381856765199882797872906511768429118482279241528057654699570974390853232396889) (7345308710979687327900662430173310107507628827837915911510809235468167663779245304813345681245742869040008324175962461210452043442576919341834667642906556235776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (7345308710979687327900662430173310107507628827837915911510809235468167663779245304813345681245742869040008324175962461210452043442576919341834667642906556235776 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (3672654355489843663950331215086655053753814413918957955755404617734083831889622652406672840622871434520004162087981230605226021721288459670917333821453278117888 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (1968589656802629427936934874664647622249883280721946817919724016126417381856765199882797872906511768429118482279241528057654699570974390853232396889 : Int) * (3672654355489843663950331215086655053753814413918957955755404617734083831889622652406672840622871434520004162087981230605226021721288459670917333821453278117888 : Int) = (1968589656802629427936934874664647622249883280721946817919724016126417381856765199882797872906511768429118482279241528057654699570974390853232396889 : Int) * 1 * 7345308710979687327900662430173310107507628827837915911510809235468167663779245304813345681245742869040008324175962461210452043442576919341834667642906556235776 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G035082P07LogY) * q11EdgeS005G035082P07LogP6) / ((1 : Rat) - (q11EdgeS005G035082P07LogY ^ 2)))) = N3.frac (1968589656802629427936934874664647622249883280721946817919724016126417381856765199882797872906511768429118482279241528057654699570974390853232396889) (3672654355489843663950331215086655053753814413918957955755404617734083831889622652406672840622871434520004162087981230605226021721288459670917333821453278117888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G035082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G035082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G035082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G035082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((110694751481 : Int) * 1099511627776 - (885558011847 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G035082P07LogUp - q11EdgeS005G035082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (885558011847 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (885558011847 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (885558011847 : Int) = (1 : Int) * 1099511627776 * (885558011847 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G035082P07LogUp - q11EdgeS005G035082P07LogDown) / q11EdgeS005G035082P07LogDown) = N3.frac (1) (885558011847) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (933551793542748223556742299579386372286704768855176720564129512197660540397901456957150308168116617433056142596874550173779328793448071865 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (3672654355489843663950331215086655053753814413918957955755404617734083831889622652406672840622871434520004162087981230605226021721288459670917333821453278117888 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (605987968655824204551804650489298083869379378296628062699641761926123832261787737647101018702773786695800686744516903049862293584012595845701360080539790889451520 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-202023798328474973536652032339791151726221858795169685682378395625741221311111470037929752754704971865819157132259606798601711637950443688 : Int) * 3672654355489843663950331215086655053753814413918957955755404617734083831889622652406672840622871434520004162087981230605226021721288459670917333821453278117888 - (1968589656802629427936934874664647622249883280721946817919724016126417381856765199882797872906511768429118482279241528057654699570974390853232396889 : Int) * 933551793542748223556742299579386372286704768855176720564129512197660540397901456957150308168116617433056142596874550173779328793448071865) * (605987968655824204551804650489298083869379378296628062699641761926123832261787737647101018702773786695800686744516903049862293584012595845701360080539790889451520 : Int) = (-131137867246680797569076570164506163078849465610137246471909336842887144181051688195035531836357503707122097397723838001885945119602148372851026719686256027446109 : Int) * 933551793542748223556742299579386372286704768855176720564129512197660540397901456957150308168116617433056142596874550173779328793448071865 * 3672654355489843663950331215086655053753814413918957955755404617734083831889622652406672840622871434520004162087981230605226021721288459670917333821453278117888 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G035082P07LogY * q11EdgeS005G035082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G035082P07LogY) * q11EdgeS005G035082P07LogP6) / ((1 : Rat) - (q11EdgeS005G035082P07LogY ^ 2))))) = N3.frac (-131137867246680797569076570164506163078849465610137246471909336842887144181051688195035531836357503707122097397723838001885945119602148372851026719686256027446109) (605987968655824204551804650489298083869379378296628062699641761926123832261787737647101018702773786695800686744516903049862293584012595845701360080539790889451520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G035082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (605987968655824204551804650489298083869379378296628062699641761926123832261787737647101018702773786695800686744516903049862293584012595845701360080539790889451520 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (57791516175825519995861496972017105471551835851347738523449112122166045404604696049413778181340578717784947084857645325647572859193095764703880317739466752000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-131137867246680797569076570164506163078849465610137246471909336842887144181051688195035531836357503707122097397723838001885945119602148372851026719686256027446109 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 605987968655824204551804650489298083869379378296628062699641761926123832261787737647101018702773786695800686744516903049862293584012595845701360080539790889451520) * (57791516175825519995861496972017105471551835851347738523449112122166045404604696049413778181340578717784947084857645325647572859193095764703880317739466752000000000000000000000 : Int) = (27551744907412744617816426184649904132707967264719824913909438364272417182805820757381145110605221194226669159778433552091513707440377090665608692889317490104912670582581425459 : Int) * 605987968655824204551804650489298083869379378296628062699641761926123832261787737647101018702773786695800686744516903049862293584012595845701360080539790889451520 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G035082P07LogY * q11EdgeS005G035082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G035082P07LogY) * q11EdgeS005G035082P07LogP6) / ((1 : Rat) - (q11EdgeS005G035082P07LogY ^ 2))))) + ((q11EdgeS005G035082P07LogK : Rat) * L2.lo)) = N3.frac (27551744907412744617816426184649904132707967264719824913909438364272417182805820757381145110605221194226669159778433552091513707440377090665608692889317490104912670582581425459) (57791516175825519995861496972017105471551835851347738523449112122166045404604696049413778181340578717784947084857645325647572859193095764703880317739466752000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (933551793542748223556742299579386372286704768855176720564129512197660540397901456957150308168116617433056142596874550173779328793448071865 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (3672654355489843663950331215086655053753814413918957955755404617734083831889622652406672840622871434520004162087981230605226021721288459670917333821453278117888 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (605987968655824204551804650489298083869379378296628062699641761926123832261787737647101018702773786695800686744516903049862293584012595845701360080539790889451520 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-202023798328474973536652032339791151726221858795169685682378395625741221311111470037929752754704971865819157132259606798601711637950443688 : Int) * 3672654355489843663950331215086655053753814413918957955755404617734083831889622652406672840622871434520004162087981230605226021721288459670917333821453278117888 + (1968589656802629427936934874664647622249883280721946817919724016126417381856765199882797872906511768429118482279241528057654699570974390853232396889 : Int) * 933551793542748223556742299579386372286704768855176720564129512197660540397901456957150308168116617433056142596874550173779328793448071865) * (605987968655824204551804650489298083869379378296628062699641761926123832261787737647101018702773786695800686744516903049862293584012595845701360080539790889451520 : Int) = (-131137867246031162982331702453286974570210131894794784989271094392973635255729970459022799320396180409062948514142228902733795415343122321992605170704689336472739 : Int) * 933551793542748223556742299579386372286704768855176720564129512197660540397901456957150308168116617433056142596874550173779328793448071865 * 3672654355489843663950331215086655053753814413918957955755404617734083831889622652406672840622871434520004162087981230605226021721288459670917333821453278117888 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G035082P07LogY * q11EdgeS005G035082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G035082P07LogY) * q11EdgeS005G035082P07LogP6) / ((1 : Rat) - (q11EdgeS005G035082P07LogY ^ 2))))) = N3.frac (-131137867246031162982331702453286974570210131894794784989271094392973635255729970459022799320396180409062948514142228902733795415343122321992605170704689336472739) (605987968655824204551804650489298083869379378296628062699641761926123832261787737647101018702773786695800686744516903049862293584012595845701360080539790889451520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (605987968655824204551804650489298083869379378296628062699641761926123832261787737647101018702773786695800686744516903049862293584012595845701360080539790889451520 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (885558011847 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (605987968655824204551804650489298083869379378296628062699641761926123832261787737647101018702773786695800686744516903049862293584012595845701360080539790889451520 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-131137867246031162982331702453286974570210131894794784989271094392973635255729970459022799320396180409062948514142228902733795415343122321992605170704689336472739 : Int) * 885558011847 + (1 : Int) * 605987968655824204551804650489298083869379378296628062699641761926123832261787737647101018702773786695800686744516903049862293584012595845701360080539790889451520) * (605987968655824204551804650489298083869379378296628062699641761926123832261787737647101018702773786695800686744516903049862293584012595845701360080539790889451520 : Int) = (-131137867245346862280910774863204703854136608861242660792093029603619230233761350067134812361947248185585464560343552490695738676388695726342268640318012817724579 : Int) * 605987968655824204551804650489298083869379378296628062699641761926123832261787737647101018702773786695800686744516903049862293584012595845701360080539790889451520 * 885558011847 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G035082P07LogY * q11EdgeS005G035082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G035082P07LogY) * q11EdgeS005G035082P07LogP6) / ((1 : Rat) - (q11EdgeS005G035082P07LogY ^ 2))))) + ((q11EdgeS005G035082P07LogUp - q11EdgeS005G035082P07LogDown) / q11EdgeS005G035082P07LogDown)) = N3.frac (-131137867245346862280910774863204703854136608861242660792093029603619230233761350067134812361947248185585464560343552490695738676388695726342268640318012817724579) (605987968655824204551804650489298083869379378296628062699641761926123832261787737647101018702773786695800686744516903049862293584012595845701360080539790889451520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G035082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (605987968655824204551804650489298083869379378296628062699641761926123832261787737647101018702773786695800686744516903049862293584012595845701360080539790889451520 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (57791516175825519995861496972017105471551835851347738523449112122166045404604696049413778181340578717784947084857645325647572859193095764703880317739466752000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-131137867245346862280910774863204703854136608861242660792093029603619230233761350067134812361947248185585464560343552490695738676388695726342268640318012817724579 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 605987968655824204551804650489298083869379378296628062699641761926123832261787737647101018702773786695800686744516903049862293584012595845701360080539790889451520) * (57791516175825519995861496972017105471551835851347738523449112122166045404604696049413778181340578717784947084857645325647572859193095764703880317739466752000000000000000000000 : Int) = (27551744907539958600281386594763933390412192938336604600235053924571770020367426200365425058522400612712666727535378141504775800980375102212565744448027188359233898617606048461 : Int) * 605987968655824204551804650489298083869379378296628062699641761926123832261787737647101018702773786695800686744516903049862293584012595845701360080539790889451520 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G035082P07LogY * q11EdgeS005G035082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G035082P07LogY) * q11EdgeS005G035082P07LogP6) / ((1 : Rat) - (q11EdgeS005G035082P07LogY ^ 2))))) + ((q11EdgeS005G035082P07LogUp - q11EdgeS005G035082P07LogDown) / q11EdgeS005G035082P07LogDown)) + ((q11EdgeS005G035082P07LogK : Rat) * L2.hi)) = N3.frac (27551744907539958600281386594763933390412192938336604600235053924571770020367426200365425058522400612712666727535378141504775800980375102212565744448027188359233898617606048461) (57791516175825519995861496972017105471551835851347738523449112122166045404604696049413778181340578717784947084857645325647572859193095764703880317739466752000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (57791516175825519995861496972017105471551835851347738523449112122166045404604696049413778181340578717784947084857645325647572859193095764703880317739466752000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (524185311197 : Int) * 57791516175825519995861496972017105471551835851347738523449112122166045404604696049413778181340578717784947084857645325647572859193095764703880317739466752000000000000000000000 ≤ (27551744907412744617816426184649904132707967264719824913909438364272417182805820757381145110605221194226669159778433552091513707440377090665608692889317490104912670582581425459 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (27551744907412744617816426184649904132707967264719824913909438364272417182805820757381145110605221194226669159778433552091513707440377090665608692889317490104912670582581425459 : Int) * 1099511627776 < ((524185311197 : Int)+1) * 57791516175825519995861496972017105471551835851347738523449112122166045404604696049413778181340578717784947084857645325647572859193095764703880317739466752000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G035082P07LogY * q11EdgeS005G035082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G035082P07LogY) * q11EdgeS005G035082P07LogP6) / ((1 : Rat) - (q11EdgeS005G035082P07LogY ^ 2))))) + ((q11EdgeS005G035082P07LogK : Rat) * L2.lo))) = N3.frac (524185311197) 1099511627776 := root129_rdn_cert (524185311197 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (57791516175825519995861496972017105471551835851347738523449112122166045404604696049413778181340578717784947084857645325647572859193095764703880317739466752000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((524185311201 : Int)-1) * 57791516175825519995861496972017105471551835851347738523449112122166045404604696049413778181340578717784947084857645325647572859193095764703880317739466752000000000000000000000 < (27551744907539958600281386594763933390412192938336604600235053924571770020367426200365425058522400612712666727535378141504775800980375102212565744448027188359233898617606048461 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (27551744907539958600281386594763933390412192938336604600235053924571770020367426200365425058522400612712666727535378141504775800980375102212565744448027188359233898617606048461 : Int) * 1099511627776 ≤ (524185311201 : Int) * 57791516175825519995861496972017105471551835851347738523449112122166045404604696049413778181340578717784947084857645325647572859193095764703880317739466752000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G035082P07LogY * q11EdgeS005G035082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G035082P07LogY) * q11EdgeS005G035082P07LogP6) / ((1 : Rat) - (q11EdgeS005G035082P07LogY ^ 2))))) + ((q11EdgeS005G035082P07LogUp - q11EdgeS005G035082P07LogDown) / q11EdgeS005G035082P07LogDown)) + ((q11EdgeS005G035082P07LogK : Rat) * L2.hi))) = N3.frac (524185311201) 1099511627776 := root129_rup_cert (524185311201 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G035082P07LogPositive.lo = N3.frac (524185311197) (1099511627776) := by simp only [q11EdgeS005G035082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G035082P07LogPositive.hi = N3.frac (524185311201) (1099511627776) := by simp only [q11EdgeS005G035082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (524185311197 : Int) * 1099511627776 = (524185311197 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G035082P07LogY * q11EdgeS005G035082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G035082P07LogY) * q11EdgeS005G035082P07LogP6) / ((1 : Rat) - (q11EdgeS005G035082P07LogY ^ 2))))) + ((q11EdgeS005G035082P07LogK : Rat) * L2.lo))) = q11EdgeS005G035082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (524185311201 : Int) * 1099511627776 = (524185311201 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G035082P07LogY * q11EdgeS005G035082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G035082P07LogY) * q11EdgeS005G035082P07LogP6) / ((1 : Rat) - (q11EdgeS005G035082P07LogY ^ 2))))) + ((q11EdgeS005G035082P07LogUp - q11EdgeS005G035082P07LogDown) / q11EdgeS005G035082P07LogDown)) + ((q11EdgeS005G035082P07LogK : Rat) * L2.hi))) = q11EdgeS005G035082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G035082P07LogValue : QI := ⟨((524185311197 : Rat) / 1099511627776), ((524185311201 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G035082P07LogValue_exact : logI q11EdgeS005G035082P07LogArgument = q11EdgeS005G035082P07LogValue := by
  refine q11LogI082_exact q11EdgeS005G035082P07LogArgument q11EdgeS005G035082P07LogK q11EdgeS005G035082P07LogPositive q11EdgeS005G035082P07LogValue q11EdgeS005G035082P07LogK_exact q11EdgeS005G035082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G035082P07LogArgument = N3.frac (1665293701243952833480219613300329293449) (1033816962685329406504024709096625390625) := by simp only [q11EdgeS005G035082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1033816962685329406504024709096625390625 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1033816962685329406504024709096625390625 < (1665293701243952833480219613300329293449 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G035082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G035082P07LogPositive.lo = N3.frac (524185311197) (1099511627776) := by simp only [q11EdgeS005G035082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G035082P07LogPositive.hi = N3.frac (524185311201) (1099511627776) := by simp only [q11EdgeS005G035082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G035082P07LogValue.lo = N3.frac (524185311197) (1099511627776) := by simp only [q11EdgeS005G035082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G035082P07LogValue.hi = N3.frac (524185311201) (1099511627776) := by simp only [q11EdgeS005G035082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (524185311197 : Int) * 1099511627776 = (524185311197 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G035082P07LogPositive.lo = q11EdgeS005G035082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (524185311201 : Int) * 1099511627776 = (524185311201 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G035082P07LogPositive.hi = q11EdgeS005G035082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G035082P07AtanMagnitude : Rat := ((40002864534858919357 : Rat) / 8066258751718750000)
def q11EdgeS005G035082P07AtanReduced : Rat := ((8066258751718750000 : Rat) / 40002864534858919357)
def q11EdgeS005G035082P07AtanRatio : Rat := ((-7737829527983919357 : Rat) / 168077716891154427428)
def q11EdgeS005G035082P07AtanDown : Rat := ((-25309225093 : Rat) / 549755813888)
def q11EdgeS005G035082P07AtanUp : Rat := ((-50618450185 : Rat) / 1099511627776)
def q11EdgeS005G035082P07AtanIndex : Nat := 1
theorem q11EdgeS005G035082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G035082P07AtanArgument = q11EdgeS005G035082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS005G035082P07AtanArgument = N3.frac (-40002864534858919357) (8066258751718750000) := by simp only [q11EdgeS005G035082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (8066258751718750000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-40002864534858919357 : Int) * 1 < (0 : Int) * 8066258751718750000 := by decide +kernel
  have hBridge6 : q11EdgeS005G035082P07AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G035082P07AtanArgument) = N3.frac (40002864534858919357) (8066258751718750000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-40002864534858919357) (8066258751718750000))
  have hBridge8 : q11EdgeS005G035082P07AtanMagnitude = N3.frac (40002864534858919357) (8066258751718750000) := by simp only [q11EdgeS005G035082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (8066258751718750000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (8066258751718750000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (40002864534858919357 : Int) * 8066258751718750000 = (40002864534858919357 : Int) * 8066258751718750000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G035082P07AtanArgument) = q11EdgeS005G035082P07AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G035082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS005G035082P07AtanMagnitude = q11EdgeS005G035082P07AtanReduced := by
  have hBridge1 : q11EdgeS005G035082P07AtanMagnitude = N3.frac (40002864534858919357) (8066258751718750000) := by simp only [q11EdgeS005G035082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (8066258751718750000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 8066258751718750000 < (40002864534858919357 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G035082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (8066258751718750000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (40002864534858919357 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (40002864534858919357 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 8066258751718750000 * (40002864534858919357 : Int) = (8066258751718750000 : Int) * 1 * (40002864534858919357 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G035082P07AtanMagnitude) = N3.frac (8066258751718750000) (40002864534858919357) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G035082P07AtanReduced = N3.frac (8066258751718750000) (40002864534858919357) := by simp only [q11EdgeS005G035082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (40002864534858919357 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (40002864534858919357 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (8066258751718750000 : Int) * 40002864534858919357 = (8066258751718750000 : Int) * 40002864534858919357 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G035082P07AtanMagnitude) = q11EdgeS005G035082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G035082P07AtanIndex_exact : atIdx q11EdgeS005G035082P07AtanReduced = q11EdgeS005G035082P07AtanIndex := by
  have hBridge1 : q11EdgeS005G035082P07AtanReduced = N3.frac (8066258751718750000) (40002864534858919357) := by simp only [q11EdgeS005G035082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (40002864534858919357 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 40002864534858919357 ≤ (8066258751718750000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G035082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (40002864534858919357 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (8066258751718750000 : Int) * 8 < (3 : Int) * 40002864534858919357 := by decide +kernel
  have hBridge25 : q11EdgeS005G035082P07AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G035082P07AtanIndex]
theorem q11EdgeS005G035082P07AtanRatio_exact : (q11EdgeS005G035082P07AtanReduced - (q11EdgeS005G035082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS005G035082P07AtanReduced * ((q11EdgeS005G035082P07AtanIndex : Rat) / 4)) = q11EdgeS005G035082P07AtanRatio := by
  have hBridge1 : q11EdgeS005G035082P07AtanReduced = N3.frac (8066258751718750000) (40002864534858919357) := by simp only [q11EdgeS005G035082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G035082P07AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G035082P07AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G035082P07AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G035082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (40002864534858919357 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (160011458139435677428 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((8066258751718750000 : Int) * 4 - (1 : Int) * 40002864534858919357) * (160011458139435677428 : Int) = (-7737829527983919357 : Int) * 40002864534858919357 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G035082P07AtanReduced - ((q11EdgeS005G035082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (-7737829527983919357) (160011458139435677428) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (40002864534858919357 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (40002864534858919357 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (8066258751718750000 : Int) * (1 : Int) * (40002864534858919357 : Int) = (2016564687929687500 : Int) * 40002864534858919357 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G035082P07AtanReduced * ((q11EdgeS005G035082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (2016564687929687500) (40002864534858919357) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (40002864534858919357 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (40002864534858919357 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 40002864534858919357 + (2016564687929687500 : Int) * 1) * (40002864534858919357 : Int) = (42019429222788606857 : Int) * 1 * 40002864534858919357 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G035082P07AtanReduced * ((q11EdgeS005G035082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (42019429222788606857) (40002864534858919357) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (160011458139435677428 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (40002864534858919357 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (168077716891154427428 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (42019429222788606857 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-7737829527983919357 : Int) * 40002864534858919357 * (168077716891154427428 : Int) = (-7737829527983919357 : Int) * 160011458139435677428 * (42019429222788606857 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G035082P07AtanReduced - ((q11EdgeS005G035082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G035082P07AtanReduced * ((q11EdgeS005G035082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-7737829527983919357) (168077716891154427428) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G035082P07AtanRatio = N3.frac (-7737829527983919357) (168077716891154427428) := by simp only [q11EdgeS005G035082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (168077716891154427428 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (168077716891154427428 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-7737829527983919357 : Int) * 168077716891154427428 = (-7737829527983919357 : Int) * 168077716891154427428 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G035082P07AtanReduced - ((q11EdgeS005G035082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G035082P07AtanReduced * ((q11EdgeS005G035082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G035082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G035082P07AtanDown_exact : rdn q11EdgeS005G035082P07AtanRatio = q11EdgeS005G035082P07AtanDown := by
  have hBridge1 : q11EdgeS005G035082P07AtanRatio = N3.frac (-7737829527983919357) (168077716891154427428) := by simp only [q11EdgeS005G035082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (168077716891154427428 : Nat) := by decide +kernel
  have hInt3 : (-50618450186 : Int) * 168077716891154427428 ≤ (-7737829527983919357 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-7737829527983919357 : Int) * 1099511627776 < ((-50618450186 : Int)+1) * 168077716891154427428 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G035082P07AtanRatio) = N3.frac (-50618450186) 1099511627776 := root129_rdn_cert (-50618450186 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G035082P07AtanDown = N3.frac (-25309225093) (549755813888) := by simp only [q11EdgeS005G035082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-50618450186 : Int) * 549755813888 = (-25309225093 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G035082P07AtanRatio) = q11EdgeS005G035082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G035082P07AtanUp_exact : rup q11EdgeS005G035082P07AtanRatio = q11EdgeS005G035082P07AtanUp := by
  have hBridge1 : q11EdgeS005G035082P07AtanRatio = N3.frac (-7737829527983919357) (168077716891154427428) := by simp only [q11EdgeS005G035082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (168077716891154427428 : Nat) := by decide +kernel
  have hInt3 : ((-50618450185 : Int)-1) * 168077716891154427428 < (-7737829527983919357 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-7737829527983919357 : Int) * 1099511627776 ≤ (-50618450185 : Int) * 168077716891154427428 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G035082P07AtanRatio) = N3.frac (-50618450185) 1099511627776 := root129_rup_cert (-50618450185 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G035082P07AtanUp = N3.frac (-50618450185) (1099511627776) := by simp only [q11EdgeS005G035082P07AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-50618450185 : Int) * 1099511627776 = (-50618450185 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G035082P07AtanRatio) = q11EdgeS005G035082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G035082P07AtanH0 : Rat := ((8731623703057618521216206623884141432592298046432322217669958341305594182026374491138914711393647103198734587797404677277 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS005G035082P07AtanH1 : Rat := ((9624736377496194316717719663194736082431720318939115017277181656039063858833514297981155879880667 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS005G035082P07AtanH2 : Rat := ((19102725622551864146881918587023266540608507834265034808111175447204249837 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS005G035082P07AtanH3 : Rat := ((9028160305121804307486020165862279953910189400015 : Rat) / (693 * 2 ^ 156))
def q11EdgeS005G035082P07AtanH4 : Rat := ((3318780992066956962714143 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G035082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G035082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G035082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G035082P07AtanP1 : Rat := ((640556874808140858649 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G035082P07AtanP2 : Rat := ((410313109863972240988850253869942998105201 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G035082P07AtanP3 : Rat := ((262828883347275412831004585895667286422192845363096516172733449 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G035082P07AtanP4 : Rat := ((168356848126244154326112797200927125109643728829001244541093878883971750676263250401 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G035082P07AtanP5 : Rat := ((107842136488295760660090627574943493054424744857391249031699840654980784564505514112918936075827833568249 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G035082P07AtanP6 : Rat := ((69079021921575706816073818514616239432155137508756295272506087882869102937659753272489408411447600576720893086964212403435601 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G035082P07AtanH6_exact : hsum (-q11EdgeS005G035082P07AtanDown ^ 2) 6 0 = q11EdgeS005G035082P07AtanH6 := by
  have hBridge1 : q11EdgeS005G035082P07AtanDown = N3.frac (-25309225093) (549755813888) := by simp only [q11EdgeS005G035082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-25309225093 : Int) * (-25309225093 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (640556874808140858649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G035082P07AtanDown * q11EdgeS005G035082P07AtanDown) = N3.frac (640556874808140858649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P07AtanDown ^ 2) = (q11EdgeS005G035082P07AtanDown * q11EdgeS005G035082P07AtanDown) := pow_two q11EdgeS005G035082P07AtanDown
  have hBridge8 : (q11EdgeS005G035082P07AtanDown ^ 2) = N3.frac (640556874808140858649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082P07AtanDown ^ 2)) = N3.frac (-640556874808140858649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (640556874808140858649) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082P07AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G035082P07AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G035082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G035082P07AtanH5_exact : hsum (-q11EdgeS005G035082P07AtanDown ^ 2) 5 1 = q11EdgeS005G035082P07AtanH5 := by
  have hBridge1 : q11EdgeS005G035082P07AtanDown = N3.frac (-25309225093) (549755813888) := by simp only [q11EdgeS005G035082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-25309225093 : Int) * (-25309225093 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (640556874808140858649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G035082P07AtanDown * q11EdgeS005G035082P07AtanDown) = N3.frac (640556874808140858649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P07AtanDown ^ 2) = (q11EdgeS005G035082P07AtanDown * q11EdgeS005G035082P07AtanDown) := pow_two q11EdgeS005G035082P07AtanDown
  have hBridge8 : (q11EdgeS005G035082P07AtanDown ^ 2) = N3.frac (640556874808140858649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082P07AtanDown ^ 2)) = N3.frac (-640556874808140858649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (640556874808140858649) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082P07AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G035082P07AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G035082P07AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G035082P07AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-640556874808140858649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G035082P07AtanDown ^ 2)) * q11EdgeS005G035082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G035082P07AtanDown ^ 2)) * q11EdgeS005G035082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G035082P07AtanDown ^ 2)) * q11EdgeS005G035082P07AtanH6)) = q11EdgeS005G035082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G035082P07AtanDown ^ 2) 5 0 q11EdgeS005G035082P07AtanH6 q11EdgeS005G035082P07AtanH5 q11EdgeS005G035082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8b709bd6f71be0e4 : q11EdgeS005G035082P07AtanH4 = N3.frac (3318780992066956962714143) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G035082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P07AtanH4_exact : hsum (-q11EdgeS005G035082P07AtanDown ^ 2) 4 2 = q11EdgeS005G035082P07AtanH4 := by
  have hBridge1 : q11EdgeS005G035082P07AtanDown = N3.frac (-25309225093) (549755813888) := by simp only [q11EdgeS005G035082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-25309225093 : Int) * (-25309225093 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (640556874808140858649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G035082P07AtanDown * q11EdgeS005G035082P07AtanDown) = N3.frac (640556874808140858649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P07AtanDown ^ 2) = (q11EdgeS005G035082P07AtanDown * q11EdgeS005G035082P07AtanDown) := pow_two q11EdgeS005G035082P07AtanDown
  have hBridge8 : (q11EdgeS005G035082P07AtanDown ^ 2) = N3.frac (640556874808140858649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082P07AtanDown ^ 2)) = N3.frac (-640556874808140858649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (640556874808140858649) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082P07AtanH4 = N3.frac (3318780992066956962714143) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_8b709bd6f71be0e4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G035082P07AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G035082P07AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-640556874808140858649 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-640556874808140858649 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G035082P07AtanDown ^ 2)) * q11EdgeS005G035082P07AtanH5) = N3.frac (-640556874808140858649) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-640556874808140858649 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3318780992066956962714143 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G035082P07AtanDown ^ 2)) * q11EdgeS005G035082P07AtanH5)) = N3.frac (3318780992066956962714143) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3318780992066956962714143 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3318780992066956962714143 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G035082P07AtanDown ^ 2)) * q11EdgeS005G035082P07AtanH5)) = q11EdgeS005G035082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G035082P07AtanDown ^ 2) 4 1 q11EdgeS005G035082P07AtanH5 q11EdgeS005G035082P07AtanH4 q11EdgeS005G035082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5c3f9af297cbdd1e : q11EdgeS005G035082P07AtanH3 = N3.frac (9028160305121804307486020165862279953910189400015) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G035082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P07AtanH3_exact : hsum (-q11EdgeS005G035082P07AtanDown ^ 2) 3 3 = q11EdgeS005G035082P07AtanH3 := by
  have hBridge1 : q11EdgeS005G035082P07AtanDown = N3.frac (-25309225093) (549755813888) := by simp only [q11EdgeS005G035082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-25309225093 : Int) * (-25309225093 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (640556874808140858649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G035082P07AtanDown * q11EdgeS005G035082P07AtanDown) = N3.frac (640556874808140858649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P07AtanDown ^ 2) = (q11EdgeS005G035082P07AtanDown * q11EdgeS005G035082P07AtanDown) := pow_two q11EdgeS005G035082P07AtanDown
  have hBridge8 : (q11EdgeS005G035082P07AtanDown ^ 2) = N3.frac (640556874808140858649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082P07AtanDown ^ 2)) = N3.frac (-640556874808140858649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (640556874808140858649) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082P07AtanH3 = N3.frac (9028160305121804307486020165862279953910189400015) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5c3f9af297cbdd1e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G035082P07AtanH4 = N3.frac (3318780992066956962714143) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_8b709bd6f71be0e4
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-640556874808140858649 : Int) * (3318780992066956962714143 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-2125867980451071271325676652817318601556172807 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G035082P07AtanDown ^ 2)) * q11EdgeS005G035082P07AtanH4) = N3.frac (-2125867980451071271325676652817318601556172807) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-2125867980451071271325676652817318601556172807 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9028160305121804307486020165862279953910189400015 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G035082P07AtanDown ^ 2)) * q11EdgeS005G035082P07AtanH4)) = N3.frac (9028160305121804307486020165862279953910189400015) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9028160305121804307486020165862279953910189400015 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9028160305121804307486020165862279953910189400015 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G035082P07AtanDown ^ 2)) * q11EdgeS005G035082P07AtanH4)) = q11EdgeS005G035082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G035082P07AtanDown ^ 2) 3 2 q11EdgeS005G035082P07AtanH4 q11EdgeS005G035082P07AtanH3 q11EdgeS005G035082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b8cc0fdfa059c18a : q11EdgeS005G035082P07AtanH2 = N3.frac (19102725622551864146881918587023266540608507834265034808111175447204249837) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G035082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P07AtanH2_exact : hsum (-q11EdgeS005G035082P07AtanDown ^ 2) 2 4 = q11EdgeS005G035082P07AtanH2 := by
  have hBridge1 : q11EdgeS005G035082P07AtanDown = N3.frac (-25309225093) (549755813888) := by simp only [q11EdgeS005G035082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-25309225093 : Int) * (-25309225093 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (640556874808140858649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G035082P07AtanDown * q11EdgeS005G035082P07AtanDown) = N3.frac (640556874808140858649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P07AtanDown ^ 2) = (q11EdgeS005G035082P07AtanDown * q11EdgeS005G035082P07AtanDown) := pow_two q11EdgeS005G035082P07AtanDown
  have hBridge8 : (q11EdgeS005G035082P07AtanDown ^ 2) = N3.frac (640556874808140858649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082P07AtanDown ^ 2)) = N3.frac (-640556874808140858649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (640556874808140858649) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082P07AtanH2 = N3.frac (19102725622551864146881918587023266540608507834265034808111175447204249837) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b8cc0fdfa059c18a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G035082P07AtanH3 = N3.frac (9028160305121804307486020165862279953910189400015) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5c3f9af297cbdd1e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-640556874808140858649 : Int) * (9028160305121804307486020165862279953910189400015 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-5783050150315734377444932641729602717193247318255344559868340233479735 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G035082P07AtanDown ^ 2)) * q11EdgeS005G035082P07AtanH3) = N3.frac (-5783050150315734377444932641729602717193247318255344559868340233479735) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-5783050150315734377444932641729602717193247318255344559868340233479735 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19102725622551864146881918587023266540608507834265034808111175447204249837 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G035082P07AtanDown ^ 2)) * q11EdgeS005G035082P07AtanH3)) = N3.frac (19102725622551864146881918587023266540608507834265034808111175447204249837) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19102725622551864146881918587023266540608507834265034808111175447204249837 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19102725622551864146881918587023266540608507834265034808111175447204249837 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G035082P07AtanDown ^ 2)) * q11EdgeS005G035082P07AtanH3)) = q11EdgeS005G035082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G035082P07AtanDown ^ 2) 2 3 q11EdgeS005G035082P07AtanH3 q11EdgeS005G035082P07AtanH2 q11EdgeS005G035082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0a8ca20c6844dc94 : q11EdgeS005G035082P07AtanH1 = N3.frac (9624736377496194316717719663194736082431720318939115017277181656039063858833514297981155879880667) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G035082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P07AtanH1_exact : hsum (-q11EdgeS005G035082P07AtanDown ^ 2) 1 5 = q11EdgeS005G035082P07AtanH1 := by
  have hBridge1 : q11EdgeS005G035082P07AtanDown = N3.frac (-25309225093) (549755813888) := by simp only [q11EdgeS005G035082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-25309225093 : Int) * (-25309225093 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (640556874808140858649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G035082P07AtanDown * q11EdgeS005G035082P07AtanDown) = N3.frac (640556874808140858649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P07AtanDown ^ 2) = (q11EdgeS005G035082P07AtanDown * q11EdgeS005G035082P07AtanDown) := pow_two q11EdgeS005G035082P07AtanDown
  have hBridge8 : (q11EdgeS005G035082P07AtanDown ^ 2) = N3.frac (640556874808140858649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082P07AtanDown ^ 2)) = N3.frac (-640556874808140858649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (640556874808140858649) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082P07AtanH1 = N3.frac (9624736377496194316717719663194736082431720318939115017277181656039063858833514297981155879880667) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0a8ca20c6844dc94
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G035082P07AtanH2 = N3.frac (19102725622551864146881918587023266540608507834265034808111175447204249837) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b8cc0fdfa059c18a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-640556874808140858649 : Int) * (19102725622551864146881918587023266540608507834265034808111175447204249837 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-12236382225099219087944675187422872123450475287189472132322473002591544590860058567755098290213 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G035082P07AtanDown ^ 2)) * q11EdgeS005G035082P07AtanH2) = N3.frac (-12236382225099219087944675187422872123450475287189472132322473002591544590860058567755098290213) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-12236382225099219087944675187422872123450475287189472132322473002591544590860058567755098290213 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9624736377496194316717719663194736082431720318939115017277181656039063858833514297981155879880667 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G035082P07AtanDown ^ 2)) * q11EdgeS005G035082P07AtanH2)) = N3.frac (9624736377496194316717719663194736082431720318939115017277181656039063858833514297981155879880667) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9624736377496194316717719663194736082431720318939115017277181656039063858833514297981155879880667 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9624736377496194316717719663194736082431720318939115017277181656039063858833514297981155879880667 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G035082P07AtanDown ^ 2)) * q11EdgeS005G035082P07AtanH2)) = q11EdgeS005G035082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G035082P07AtanDown ^ 2) 1 4 q11EdgeS005G035082P07AtanH2 q11EdgeS005G035082P07AtanH1 q11EdgeS005G035082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1e59e37e1336490b : q11EdgeS005G035082P07AtanH0 = N3.frac (8731623703057618521216206623884141432592298046432322217669958341305594182026374491138914711393647103198734587797404677277) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G035082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P07AtanH0_exact : hsum (-q11EdgeS005G035082P07AtanDown ^ 2) 0 6 = q11EdgeS005G035082P07AtanH0 := by
  have hBridge1 : q11EdgeS005G035082P07AtanDown = N3.frac (-25309225093) (549755813888) := by simp only [q11EdgeS005G035082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-25309225093 : Int) * (-25309225093 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (640556874808140858649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G035082P07AtanDown * q11EdgeS005G035082P07AtanDown) = N3.frac (640556874808140858649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P07AtanDown ^ 2) = (q11EdgeS005G035082P07AtanDown * q11EdgeS005G035082P07AtanDown) := pow_two q11EdgeS005G035082P07AtanDown
  have hBridge8 : (q11EdgeS005G035082P07AtanDown ^ 2) = N3.frac (640556874808140858649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082P07AtanDown ^ 2)) = N3.frac (-640556874808140858649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (640556874808140858649) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082P07AtanH0 = N3.frac (8731623703057618521216206623884141432592298046432322217669958341305594182026374491138914711393647103198734587797404677277) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1e59e37e1336490b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G035082P07AtanH1 = N3.frac (9624736377496194316717719663194736082431720318939115017277181656039063858833514297981155879880667) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0a8ca20c6844dc94
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-640556874808140858649 : Int) * (9624736377496194316717719663194736082431720318939115017277181656039063858833514297981155879880667 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-6165191054821188898793308723706364822184934186095235414255204019937078020846934048312973289631789306543235333034838883 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G035082P07AtanDown ^ 2)) * q11EdgeS005G035082P07AtanH1) = N3.frac (-6165191054821188898793308723706364822184934186095235414255204019937078020846934048312973289631789306543235333034838883) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-6165191054821188898793308723706364822184934186095235414255204019937078020846934048312973289631789306543235333034838883 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8731623703057618521216206623884141432592298046432322217669958341305594182026374491138914711393647103198734587797404677277 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G035082P07AtanDown ^ 2)) * q11EdgeS005G035082P07AtanH1)) = N3.frac (8731623703057618521216206623884141432592298046432322217669958341305594182026374491138914711393647103198734587797404677277) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8731623703057618521216206623884141432592298046432322217669958341305594182026374491138914711393647103198734587797404677277 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8731623703057618521216206623884141432592298046432322217669958341305594182026374491138914711393647103198734587797404677277 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G035082P07AtanDown ^ 2)) * q11EdgeS005G035082P07AtanH1)) = q11EdgeS005G035082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G035082P07AtanDown ^ 2) 0 5 q11EdgeS005G035082P07AtanH1 q11EdgeS005G035082P07AtanH0 q11EdgeS005G035082P07AtanH1_exact hBridge33
theorem q11EdgeS005G035082P07AtanP0_exact : (q11EdgeS005G035082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G035082P07AtanP0 := by
  have hBridge1 : q11EdgeS005G035082P07AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G035082P07AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G035082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_67ffef7b682ce35b : q11EdgeS005G035082P07AtanP1 = N3.frac (640556874808140858649) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G035082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P07AtanP1_exact : (q11EdgeS005G035082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G035082P07AtanP1 := by
  have hBridge1 : q11EdgeS005G035082P07AtanP1 = N3.frac (640556874808140858649) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_67ffef7b682ce35b
  have hBridge2 : q11EdgeS005G035082P07AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G035082P07AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082P07AtanDown = N3.frac (-25309225093) (549755813888) := by simp only [q11EdgeS005G035082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-25309225093 : Int) * (-25309225093 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (640556874808140858649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G035082P07AtanDown * q11EdgeS005G035082P07AtanDown) = N3.frac (640556874808140858649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P07AtanDown ^ 2) = (q11EdgeS005G035082P07AtanDown * q11EdgeS005G035082P07AtanDown) := pow_two q11EdgeS005G035082P07AtanDown
  have hBridge10 : (q11EdgeS005G035082P07AtanDown ^ 2) = N3.frac (640556874808140858649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (640556874808140858649 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (640556874808140858649 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G035082P07AtanP0 * (q11EdgeS005G035082P07AtanDown ^ 2)) = N3.frac (640556874808140858649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (640556874808140858649 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (640556874808140858649 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G035082P07AtanP0 * (q11EdgeS005G035082P07AtanDown ^ 2)) = q11EdgeS005G035082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P07AtanDown ^ 2) 0 q11EdgeS005G035082P07AtanP0 q11EdgeS005G035082P07AtanP1 q11EdgeS005G035082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e29a0059ce68f8d4 : q11EdgeS005G035082P07AtanP2 = N3.frac (410313109863972240988850253869942998105201) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G035082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P07AtanP2_exact : (q11EdgeS005G035082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G035082P07AtanP2 := by
  have hBridge1 : q11EdgeS005G035082P07AtanP2 = N3.frac (410313109863972240988850253869942998105201) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e29a0059ce68f8d4
  have hBridge2 : q11EdgeS005G035082P07AtanP1 = N3.frac (640556874808140858649) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_67ffef7b682ce35b
  have hBridge3 : q11EdgeS005G035082P07AtanDown = N3.frac (-25309225093) (549755813888) := by simp only [q11EdgeS005G035082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-25309225093 : Int) * (-25309225093 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (640556874808140858649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G035082P07AtanDown * q11EdgeS005G035082P07AtanDown) = N3.frac (640556874808140858649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P07AtanDown ^ 2) = (q11EdgeS005G035082P07AtanDown * q11EdgeS005G035082P07AtanDown) := pow_two q11EdgeS005G035082P07AtanDown
  have hBridge10 : (q11EdgeS005G035082P07AtanDown ^ 2) = N3.frac (640556874808140858649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (640556874808140858649 : Int) * (640556874808140858649 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (410313109863972240988850253869942998105201 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G035082P07AtanP1 * (q11EdgeS005G035082P07AtanDown ^ 2)) = N3.frac (410313109863972240988850253869942998105201) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (410313109863972240988850253869942998105201 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (410313109863972240988850253869942998105201 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G035082P07AtanP1 * (q11EdgeS005G035082P07AtanDown ^ 2)) = q11EdgeS005G035082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P07AtanDown ^ 2) 1 q11EdgeS005G035082P07AtanP1 q11EdgeS005G035082P07AtanP2 q11EdgeS005G035082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d7c41a06850da7cc : q11EdgeS005G035082P07AtanP3 = N3.frac (262828883347275412831004585895667286422192845363096516172733449) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G035082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P07AtanP3_exact : (q11EdgeS005G035082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G035082P07AtanP3 := by
  have hBridge1 : q11EdgeS005G035082P07AtanP3 = N3.frac (262828883347275412831004585895667286422192845363096516172733449) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d7c41a06850da7cc
  have hBridge2 : q11EdgeS005G035082P07AtanP2 = N3.frac (410313109863972240988850253869942998105201) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e29a0059ce68f8d4
  have hBridge3 : q11EdgeS005G035082P07AtanDown = N3.frac (-25309225093) (549755813888) := by simp only [q11EdgeS005G035082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-25309225093 : Int) * (-25309225093 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (640556874808140858649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G035082P07AtanDown * q11EdgeS005G035082P07AtanDown) = N3.frac (640556874808140858649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P07AtanDown ^ 2) = (q11EdgeS005G035082P07AtanDown * q11EdgeS005G035082P07AtanDown) := pow_two q11EdgeS005G035082P07AtanDown
  have hBridge10 : (q11EdgeS005G035082P07AtanDown ^ 2) = N3.frac (640556874808140858649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (410313109863972240988850253869942998105201 : Int) * (640556874808140858649 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (262828883347275412831004585895667286422192845363096516172733449 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G035082P07AtanP2 * (q11EdgeS005G035082P07AtanDown ^ 2)) = N3.frac (262828883347275412831004585895667286422192845363096516172733449) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (262828883347275412831004585895667286422192845363096516172733449 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (262828883347275412831004585895667286422192845363096516172733449 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G035082P07AtanP2 * (q11EdgeS005G035082P07AtanDown ^ 2)) = q11EdgeS005G035082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P07AtanDown ^ 2) 2 q11EdgeS005G035082P07AtanP2 q11EdgeS005G035082P07AtanP3 q11EdgeS005G035082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a6747ae34da603e2 : q11EdgeS005G035082P07AtanP4 = N3.frac (168356848126244154326112797200927125109643728829001244541093878883971750676263250401) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G035082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P07AtanP4_exact : (q11EdgeS005G035082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G035082P07AtanP4 := by
  have hBridge1 : q11EdgeS005G035082P07AtanP4 = N3.frac (168356848126244154326112797200927125109643728829001244541093878883971750676263250401) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a6747ae34da603e2
  have hBridge2 : q11EdgeS005G035082P07AtanP3 = N3.frac (262828883347275412831004585895667286422192845363096516172733449) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d7c41a06850da7cc
  have hBridge3 : q11EdgeS005G035082P07AtanDown = N3.frac (-25309225093) (549755813888) := by simp only [q11EdgeS005G035082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-25309225093 : Int) * (-25309225093 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (640556874808140858649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G035082P07AtanDown * q11EdgeS005G035082P07AtanDown) = N3.frac (640556874808140858649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P07AtanDown ^ 2) = (q11EdgeS005G035082P07AtanDown * q11EdgeS005G035082P07AtanDown) := pow_two q11EdgeS005G035082P07AtanDown
  have hBridge10 : (q11EdgeS005G035082P07AtanDown ^ 2) = N3.frac (640556874808140858649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (262828883347275412831004585895667286422192845363096516172733449 : Int) * (640556874808140858649 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (168356848126244154326112797200927125109643728829001244541093878883971750676263250401 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G035082P07AtanP3 * (q11EdgeS005G035082P07AtanDown ^ 2)) = N3.frac (168356848126244154326112797200927125109643728829001244541093878883971750676263250401) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (168356848126244154326112797200927125109643728829001244541093878883971750676263250401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (168356848126244154326112797200927125109643728829001244541093878883971750676263250401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G035082P07AtanP3 * (q11EdgeS005G035082P07AtanDown ^ 2)) = q11EdgeS005G035082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P07AtanDown ^ 2) 3 q11EdgeS005G035082P07AtanP3 q11EdgeS005G035082P07AtanP4 q11EdgeS005G035082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5e952fc54b728b42 : q11EdgeS005G035082P07AtanP5 = N3.frac (107842136488295760660090627574943493054424744857391249031699840654980784564505514112918936075827833568249) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G035082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P07AtanP5_exact : (q11EdgeS005G035082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G035082P07AtanP5 := by
  have hBridge1 : q11EdgeS005G035082P07AtanP5 = N3.frac (107842136488295760660090627574943493054424744857391249031699840654980784564505514112918936075827833568249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5e952fc54b728b42
  have hBridge2 : q11EdgeS005G035082P07AtanP4 = N3.frac (168356848126244154326112797200927125109643728829001244541093878883971750676263250401) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a6747ae34da603e2
  have hBridge3 : q11EdgeS005G035082P07AtanDown = N3.frac (-25309225093) (549755813888) := by simp only [q11EdgeS005G035082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-25309225093 : Int) * (-25309225093 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (640556874808140858649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G035082P07AtanDown * q11EdgeS005G035082P07AtanDown) = N3.frac (640556874808140858649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P07AtanDown ^ 2) = (q11EdgeS005G035082P07AtanDown * q11EdgeS005G035082P07AtanDown) := pow_two q11EdgeS005G035082P07AtanDown
  have hBridge10 : (q11EdgeS005G035082P07AtanDown ^ 2) = N3.frac (640556874808140858649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (168356848126244154326112797200927125109643728829001244541093878883971750676263250401 : Int) * (640556874808140858649 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (107842136488295760660090627574943493054424744857391249031699840654980784564505514112918936075827833568249 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G035082P07AtanP4 * (q11EdgeS005G035082P07AtanDown ^ 2)) = N3.frac (107842136488295760660090627574943493054424744857391249031699840654980784564505514112918936075827833568249) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (107842136488295760660090627574943493054424744857391249031699840654980784564505514112918936075827833568249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (107842136488295760660090627574943493054424744857391249031699840654980784564505514112918936075827833568249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G035082P07AtanP4 * (q11EdgeS005G035082P07AtanDown ^ 2)) = q11EdgeS005G035082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P07AtanDown ^ 2) 4 q11EdgeS005G035082P07AtanP4 q11EdgeS005G035082P07AtanP5 q11EdgeS005G035082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f48fa9ce00ac2c92 : q11EdgeS005G035082P07AtanP6 = N3.frac (69079021921575706816073818514616239432155137508756295272506087882869102937659753272489408411447600576720893086964212403435601) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G035082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P07AtanP6_exact : (q11EdgeS005G035082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G035082P07AtanP6 := by
  have hBridge1 : q11EdgeS005G035082P07AtanP6 = N3.frac (69079021921575706816073818514616239432155137508756295272506087882869102937659753272489408411447600576720893086964212403435601) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f48fa9ce00ac2c92
  have hBridge2 : q11EdgeS005G035082P07AtanP5 = N3.frac (107842136488295760660090627574943493054424744857391249031699840654980784564505514112918936075827833568249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5e952fc54b728b42
  have hBridge3 : q11EdgeS005G035082P07AtanDown = N3.frac (-25309225093) (549755813888) := by simp only [q11EdgeS005G035082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-25309225093 : Int) * (-25309225093 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (640556874808140858649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G035082P07AtanDown * q11EdgeS005G035082P07AtanDown) = N3.frac (640556874808140858649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P07AtanDown ^ 2) = (q11EdgeS005G035082P07AtanDown * q11EdgeS005G035082P07AtanDown) := pow_two q11EdgeS005G035082P07AtanDown
  have hBridge10 : (q11EdgeS005G035082P07AtanDown ^ 2) = N3.frac (640556874808140858649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (107842136488295760660090627574943493054424744857391249031699840654980784564505514112918936075827833568249 : Int) * (640556874808140858649 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (69079021921575706816073818514616239432155137508756295272506087882869102937659753272489408411447600576720893086964212403435601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G035082P07AtanP5 * (q11EdgeS005G035082P07AtanDown ^ 2)) = N3.frac (69079021921575706816073818514616239432155137508756295272506087882869102937659753272489408411447600576720893086964212403435601) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (69079021921575706816073818514616239432155137508756295272506087882869102937659753272489408411447600576720893086964212403435601 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (69079021921575706816073818514616239432155137508756295272506087882869102937659753272489408411447600576720893086964212403435601 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G035082P07AtanP5 * (q11EdgeS005G035082P07AtanDown ^ 2)) = q11EdgeS005G035082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P07AtanDown ^ 2) 5 q11EdgeS005G035082P07AtanP5 q11EdgeS005G035082P07AtanP6 q11EdgeS005G035082P07AtanP5_exact hBridge19
def q11EdgeS005G035082P07AtanSeries : QI := ⟨((-868274154056228788669735013736107464631020498702013145411082534193790370743899921555492856669051182150467804211045287927572052593292629237443637225109311037 : Rat) / (45045 * 2 ^ 507)), ((-868274154039063351328056925839242603083139274464888766737497665495809359706114922789314657941031753259682993693978382609143629244691936982770881935813390787 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS005G035082P07AtanShifted : QI := ⟨((358138215766121976810241073001750262421797542214377286934011001635145580285901706096898346411146191105957793966766863807996189862469685422570829011353227675945681306814547 : Rat) / (4295825958251953125 * 2 ^ 507)), ((358138215767759000486104840354772969354320861600848632344296390656520047517557529121953862417991270681869538776120207354357828519500871885423017528685297890951777096005549 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G035082P07AtanPositive : QI := ⟨((2469177821641969628660986056601452428220072792443575996304114537892383413686629684331245105807092634528906440959945844209390855008298456167201954636672971657813471894734931 : Rat) / (4295825958251953125 * 2 ^ 507)), ((2469177821643606652345849450415210102836601490851873464993916445527283872949674353772065413492346440015750613827698867489569735528520923355066972214131348484763365506512813 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G035082P07AtanValue : QI := ⟨((-1508334672439 : Rat) / 1099511627776), ((-1508334672437 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_3bf9d34b69f1937a : q11EdgeS005G035082P07AtanSeries.lo = N3.frac (-868274154056228788669735013736107464631020498702013145411082534193790370743899921555492856669051182150467804211045287927572052593292629237443637225109311037) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G035082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2684799463d476c2 : q11EdgeS005G035082P07AtanSeries.hi = N3.frac (-868274154039063351328056925839242603083139274464888766737497665495809359706114922789314657941031753259682993693978382609143629244691936982770881935813390787) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G035082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P07AtanSeries_exact : atser q11EdgeS005G035082P07AtanRatio = q11EdgeS005G035082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G035082P07AtanRatio q11EdgeS005G035082P07AtanDown q11EdgeS005G035082P07AtanUp q11EdgeS005G035082P07AtanH0 q11EdgeS005G035082P07AtanP6 q11EdgeS005G035082P07AtanSeries
    q11EdgeS005G035082P07AtanDown_exact q11EdgeS005G035082P07AtanUp_exact q11EdgeS005G035082P07AtanH0_exact q11EdgeS005G035082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G035082P07AtanDown = N3.frac (-25309225093) (549755813888) := by simp only [q11EdgeS005G035082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G035082P07AtanUp = N3.frac (-50618450185) (1099511627776) := by simp only [q11EdgeS005G035082P07AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G035082P07AtanH0 = N3.frac (8731623703057618521216206623884141432592298046432322217669958341305594182026374491138914711393647103198734587797404677277) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1e59e37e1336490b
  have hBridge7 : q11EdgeS005G035082P07AtanP6 = N3.frac (69079021921575706816073818514616239432155137508756295272506087882869102937659753272489408411447600576720893086964212403435601) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f48fa9ce00ac2c92
  have hInt8 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-25309225093 : Int) * 1 < (0 : Int) * 549755813888 := by decide +kernel
  have hBridge11 : q11EdgeS005G035082P07AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-25309225093 : Int) * (8731623703057618521216206623884141432592298046432322217669958341305594182026374491138914711393647103198734587797404677277 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (-220990629728059459501986769563481325470525957755299808597713917644036202653016726858948126362390946265064173995329086058414615311761 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G035082P07AtanDown * q11EdgeS005G035082P07AtanH0) = N3.frac (-220990629728059459501986769563481325470525957755299808597713917644036202653016726858948126362390946265064173995329086058414615311761) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G035082P07AtanDown) = N3.frac (25309225093) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-25309225093) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (25309225093 : Int) * (69079021921575706816073818514616239432155137508756295272506087882869102937659753272489408411447600576720893086964212403435601 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (1748336515017440957048586623290453314301596877305480335532628352440373944904218242220277801943734880970985698973964875754014152238735893 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G035082P07AtanDown) * q11EdgeS005G035082P07AtanP6) = N3.frac (1748336515017440957048586623290453314301596877305480335532628352440373944904218242220277801943734880970985698973964875754014152238735893) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1748336515017440957048586623290453314301596877305480335532628352440373944904218242220277801943734880970985698973964875754014152238735893 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (1748336515017440957048586623290453314301596877305480335532628352440373944904218242220277801943734880970985698973964875754014152238735893 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G035082P07AtanDown) * q11EdgeS005G035082P07AtanP6) / (13 : Rat)) = N3.frac (1748336515017440957048586623290453314301596877305480335532628352440373944904218242220277801943734880970985698973964875754014152238735893) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-220990629728059459501986769563481325470525957755299808597713917644036202653016726858948126362390946265064173995329086058414615311761 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (1748336515017440957048586623290453314301596877305480335532628352440373944904218242220277801943734880970985698973964875754014152238735893 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-868274154056228788669735013736107464631020498702013145411082534193790370743899921555492856669051182150467804211045287927572052593292629237443637225109311037 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G035082P07AtanDown * q11EdgeS005G035082P07AtanH0) - (((-q11EdgeS005G035082P07AtanDown) * q11EdgeS005G035082P07AtanP6) / (13 : Rat))) = N3.frac (-868274154056228788669735013736107464631020498702013145411082534193790370743899921555492856669051182150467804211045287927572052593292629237443637225109311037) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-220990629728059459501986769563481325470525957755299808597713917644036202653016726858948126362390946265064173995329086058414615311761 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (1748336515017440957048586623290453314301596877305480335532628352440373944904218242220277801943734880970985698973964875754014152238735893 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-868274154056228776553762964665241632284315199299171677301016174466811645502785439143701418482818763563942636740962562798641158703716040262125562210669572547 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G035082P07AtanDown * q11EdgeS005G035082P07AtanH0) + (((-q11EdgeS005G035082P07AtanDown) * q11EdgeS005G035082P07AtanP6) / (13 : Rat))) = N3.frac (-868274154056228776553762964665241632284315199299171677301016174466811645502785439143701418482818763563942636740962562798641158703716040262125562210669572547) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-50618450185 : Int) * 549755813888 - (-25309225093 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge44 : (q11EdgeS005G035082P07AtanUp - q11EdgeS005G035082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-868274154056228776553762964665241632284315199299171677301016174466811645502785439143701418482818763563942636740962562798641158703716040262125562210669572547 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-868274154039063351328056925839242603083139274464888766737497665495809359706114922789314657941031753259682993693978382609143629244691936982770881935813390787 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G035082P07AtanDown * q11EdgeS005G035082P07AtanH0) + (((-q11EdgeS005G035082P07AtanDown) * q11EdgeS005G035082P07AtanP6) / (13 : Rat))) + (q11EdgeS005G035082P07AtanUp - q11EdgeS005G035082P07AtanDown)) = N3.frac (-868274154039063351328056925839242603083139274464888766737497665495809359706114922789314657941031753259682993693978382609143629244691936982770881935813390787) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G035082P07AtanSeries.lo = N3.frac (-868274154056228788669735013736107464631020498702013145411082534193790370743899921555492856669051182150467804211045287927572052593292629237443637225109311037) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3bf9d34b69f1937a
  have hBridge53 : q11EdgeS005G035082P07AtanSeries.hi = N3.frac (-868274154039063351328056925839242603083139274464888766737497665495809359706114922789314657941031753259682993693978382609143629244691936982770881935813390787) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2684799463d476c2
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-868274154056228788669735013736107464631020498702013145411082534193790370743899921555492856669051182150467804211045287927572052593292629237443637225109311037 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-868274154056228788669735013736107464631020498702013145411082534193790370743899921555492856669051182150467804211045287927572052593292629237443637225109311037 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G035082P07AtanDown * q11EdgeS005G035082P07AtanH0) - (((-q11EdgeS005G035082P07AtanDown) * q11EdgeS005G035082P07AtanP6) / (13 : Rat))) = q11EdgeS005G035082P07AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-868274154039063351328056925839242603083139274464888766737497665495809359706114922789314657941031753259682993693978382609143629244691936982770881935813390787 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-868274154039063351328056925839242603083139274464888766737497665495809359706114922789314657941031753259682993693978382609143629244691936982770881935813390787 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G035082P07AtanDown * q11EdgeS005G035082P07AtanH0) + (((-q11EdgeS005G035082P07AtanDown) * q11EdgeS005G035082P07AtanP6) / (13 : Rat))) + (q11EdgeS005G035082P07AtanUp - q11EdgeS005G035082P07AtanDown)) = q11EdgeS005G035082P07AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_fdd731d912ec92fc : q11EdgeS005G035082P07AtanShifted.lo = N3.frac (358138215766121976810241073001750262421797542214377286934011001635145580285901706096898346411146191105957793966766863807996189862469685422570829011353227675945681306814547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G035082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fe21489432df5456 : q11EdgeS005G035082P07AtanShifted.hi = N3.frac (358138215767759000486104840354772969354320861600848632344296390656520047517557529121953862417991270681869538776120207354357828519500871885423017528685297890951777096005549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G035082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P07AtanShifted_exact : atanS q11EdgeS005G035082P07AtanReduced = q11EdgeS005G035082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G035082P07AtanReduced q11EdgeS005G035082P07AtanRatio q11EdgeS005G035082P07AtanIndex q11EdgeS005G035082P07AtanSeries q11EdgeS005G035082P07AtanShifted
    q11EdgeS005G035082P07AtanIndex_exact q11EdgeS005G035082P07AtanRatio_exact q11EdgeS005G035082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G035082P07AtanSeries.lo = N3.frac (-868274154056228788669735013736107464631020498702013145411082534193790370743899921555492856669051182150467804211045287927572052593292629237443637225109311037) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3bf9d34b69f1937a
  have hBridge9 : q11EdgeS005G035082P07AtanSeries.hi = N3.frac (-868274154039063351328056925839242603083139274464888766737497665495809359706114922789314657941031753259682993693978382609143629244691936982770881935813390787) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2684799463d476c2
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-868274154056228788669735013736107464631020498702013145411082534193790370743899921555492856669051182150467804211045287927572052593292629237443637225109311037 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (358138215766121976810241073001750262421797542214377286934011001635145580285901706096898346411146191105957793966766863807996189862469685422570829011353227675945681306814547 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G035082P07AtanSeries.lo) = N3.frac (358138215766121976810241073001750262421797542214377286934011001635145580285901706096898346411146191105957793966766863807996189862469685422570829011353227675945681306814547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-868274154039063351328056925839242603083139274464888766737497665495809359706114922789314657941031753259682993693978382609143629244691936982770881935813390787 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (358138215767759000486104840354772969354320861600848632344296390656520047517557529121953862417991270681869538776120207354357828519500871885423017528685297890951777096005549 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G035082P07AtanSeries.hi) = N3.frac (358138215767759000486104840354772969354320861600848632344296390656520047517557529121953862417991270681869538776120207354357828519500871885423017528685297890951777096005549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G035082P07AtanShifted.lo = N3.frac (358138215766121976810241073001750262421797542214377286934011001635145580285901706096898346411146191105957793966766863807996189862469685422570829011353227675945681306814547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fdd731d912ec92fc
  have hBridge21 : q11EdgeS005G035082P07AtanShifted.hi = N3.frac (358138215767759000486104840354772969354320861600848632344296390656520047517557529121953862417991270681869538776120207354357828519500871885423017528685297890951777096005549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fe21489432df5456
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (358138215766121976810241073001750262421797542214377286934011001635145580285901706096898346411146191105957793966766863807996189862469685422570829011353227675945681306814547 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (358138215766121976810241073001750262421797542214377286934011001635145580285901706096898346411146191105957793966766863807996189862469685422570829011353227675945681306814547 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G035082P07AtanSeries.lo) = q11EdgeS005G035082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (358138215767759000486104840354772969354320861600848632344296390656520047517557529121953862417991270681869538776120207354357828519500871885423017528685297890951777096005549 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (358138215767759000486104840354772969354320861600848632344296390656520047517557529121953862417991270681869538776120207354357828519500871885423017528685297890951777096005549 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G035082P07AtanSeries.hi) = q11EdgeS005G035082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G035082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_9251189b23255194 : q11EdgeS005G035082P07AtanPositive.lo = N3.frac (2469177821641969628660986056601452428220072792443575996304114537892383413686629684331245105807092634528906440959945844209390855008298456167201954636672971657813471894734931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G035082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d1ba2a16fcbec618 : q11EdgeS005G035082P07AtanPositive.hi = N3.frac (2469177821643606652345849450415210102836601490851873464993916445527283872949674353772065413492346440015750613827698867489569735528520923355066972214131348484763365506512813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G035082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P07AtanPositive_exact : atanP q11EdgeS005G035082P07AtanMagnitude = q11EdgeS005G035082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G035082P07AtanMagnitude q11EdgeS005G035082P07AtanReduced q11EdgeS005G035082P07AtanShifted q11EdgeS005G035082P07AtanPositive
    q11EdgeS005G035082P07AtanReduced_exact q11EdgeS005G035082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G035082P07AtanMagnitude = N3.frac (40002864534858919357) (8066258751718750000) := by simp only [q11EdgeS005G035082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (8066258751718750000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 8066258751718750000 < (40002864534858919357 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G035082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G035082P07AtanShifted.lo = N3.frac (358138215766121976810241073001750262421797542214377286934011001635145580285901706096898346411146191105957793966766863807996189862469685422570829011353227675945681306814547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fdd731d912ec92fc
  have hBridge24 : q11EdgeS005G035082P07AtanShifted.hi = N3.frac (358138215767759000486104840354772969354320861600848632344296390656520047517557529121953862417991270681869538776120207354357828519500871885423017528685297890951777096005549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fe21489432df5456
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (358138215767759000486104840354772969354320861600848632344296390656520047517557529121953862417991270681869538776120207354357828519500871885423017528685297890951777096005549 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2469177821641969628660986056601452428220072792443575996304114537892383413686629684331245105807092634528906440959945844209390855008298456167201954636672971657813471894734931 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G035082P07AtanShifted.hi) = N3.frac (2469177821641969628660986056601452428220072792443575996304114537892383413686629684331245105807092634528906440959945844209390855008298456167201954636672971657813471894734931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (358138215766121976810241073001750262421797542214377286934011001635145580285901706096898346411146191105957793966766863807996189862469685422570829011353227675945681306814547 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2469177821643606652345849450415210102836601490851873464993916445527283872949674353772065413492346440015750613827698867489569735528520923355066972214131348484763365506512813 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G035082P07AtanShifted.lo) = N3.frac (2469177821643606652345849450415210102836601490851873464993916445527283872949674353772065413492346440015750613827698867489569735528520923355066972214131348484763365506512813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G035082P07AtanPositive.lo = N3.frac (2469177821641969628660986056601452428220072792443575996304114537892383413686629684331245105807092634528906440959945844209390855008298456167201954636672971657813471894734931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9251189b23255194
  have hBridge46 : q11EdgeS005G035082P07AtanPositive.hi = N3.frac (2469177821643606652345849450415210102836601490851873464993916445527283872949674353772065413492346440015750613827698867489569735528520923355066972214131348484763365506512813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d1ba2a16fcbec618
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (2469177821641969628660986056601452428220072792443575996304114537892383413686629684331245105807092634528906440959945844209390855008298456167201954636672971657813471894734931 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2469177821641969628660986056601452428220072792443575996304114537892383413686629684331245105807092634528906440959945844209390855008298456167201954636672971657813471894734931 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G035082P07AtanShifted.hi) = q11EdgeS005G035082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2469177821643606652345849450415210102836601490851873464993916445527283872949674353772065413492346440015750613827698867489569735528520923355066972214131348484763365506512813 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2469177821643606652345849450415210102836601490851873464993916445527283872949674353772065413492346440015750613827698867489569735528520923355066972214131348484763365506512813 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G035082P07AtanShifted.lo) = q11EdgeS005G035082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G035082P07AtanValue_exact : atanI q11EdgeS005G035082P07AtanArgument = q11EdgeS005G035082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G035082P07AtanArgument q11EdgeS005G035082P07AtanMagnitude q11EdgeS005G035082P07AtanPositive q11EdgeS005G035082P07AtanValue
    q11EdgeS005G035082P07AtanMagnitude_exact q11EdgeS005G035082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G035082P07AtanArgument = N3.frac (-40002864534858919357) (8066258751718750000) := by simp only [q11EdgeS005G035082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (8066258751718750000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-40002864534858919357 : Int) * 1 < (0 : Int) * 8066258751718750000 := by decide +kernel
  have hBridge8 : q11EdgeS005G035082P07AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G035082P07AtanPositive.lo = N3.frac (2469177821641969628660986056601452428220072792443575996304114537892383413686629684331245105807092634528906440959945844209390855008298456167201954636672971657813471894734931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9251189b23255194
  have hBridge10 : q11EdgeS005G035082P07AtanPositive.hi = N3.frac (2469177821643606652345849450415210102836601490851873464993916445527283872949674353772065413492346440015750613827698867489569735528520923355066972214131348484763365506512813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d1ba2a16fcbec618
  have hBridge11 : (-q11EdgeS005G035082P07AtanPositive.hi) = N3.frac (-2469177821643606652345849450415210102836601490851873464993916445527283872949674353772065413492346440015750613827698867489569735528520923355066972214131348484763365506512813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (2469177821643606652345849450415210102836601490851873464993916445527283872949674353772065413492346440015750613827698867489569735528520923355066972214131348484763365506512813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-1508334672439 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (-2469177821643606652345849450415210102836601490851873464993916445527283872949674353772065413492346440015750613827698867489569735528520923355066972214131348484763365506512813 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1447121305253707136566918445644048086102958700841547993093326617409701880074624439322391590510542873247336922815444282832723786821412925189294281447984857762046248969306112 rfl
  have hInt14 : (-2469177821643606652345849450415210102836601490851873464993916445527283872949674353772065413492346440015750613827698867489569735528520923355066972214131348484763365506512813 : Int) * 1099511627776 < ((-1508334672439 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 352803986893286400234157358721176569800345021863650413184442665743256455607120742864094021169393073516111449822811862169842025203848397199465283069391142237953751030693887 rfl
  have hBridge15 : (rdn (-q11EdgeS005G035082P07AtanPositive.hi)) = N3.frac (-1508334672439) 1099511627776 := root129_rdn_cert (-1508334672439 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G035082P07AtanPositive.lo) = N3.frac (-2469177821641969628660986056601452428220072792443575996304114537892383413686629684331245105807092634528906440959945844209390855008298456167201954636672971657813471894734931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (2469177821641969628660986056601452428220072792443575996304114537892383413686629684331245105807092634528906440959945844209390855008298456167201954636672971657813471894734931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-1508334672437 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (-2469177821641969628660986056601452428220072792443575996304114537892383413686629684331245105807092634528906440959945844209390855008298456167201954636672971657813471894734931 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1447122589558729384126272042110849211725385042080839061454963606296965403069059460866480321369123589567349156511891975077380558172366273558646786817084248037969092142956543 rfl
  have hInt19 : (-2469177821641969628660986056601452428220072792443575996304114537892383413686629684331245105807092634528906440959945844209390855008298456167201954636672971657813471894734931 : Int) * 1099511627776 ≤ (-1508334672437 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 352802702588264152674803762254375444177918680624359344822805676855992932612685721320005290310812357196099216126364169925185253852895048830112777700291751962030907857043456 rfl
  have hBridge20 : (rup (-q11EdgeS005G035082P07AtanPositive.lo)) = N3.frac (-1508334672437) 1099511627776 := root129_rup_cert (-1508334672437 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G035082P07AtanValue.lo = N3.frac (-1508334672439) (1099511627776) := by simp only [q11EdgeS005G035082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G035082P07AtanValue.hi = N3.frac (-1508334672437) (1099511627776) := by simp only [q11EdgeS005G035082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1508334672439 : Int) * 1099511627776 = (-1508334672439 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G035082P07AtanPositive.hi)) = q11EdgeS005G035082P07AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1508334672437 : Int) * 1099511627776 = (-1508334672437 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G035082P07AtanPositive.lo)) = q11EdgeS005G035082P07AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G035082P07 : EV := ⟨⟨((663469160601 : Rat) / 1099511627776), ((663469160605 : Rat) / 1099511627776)⟩, ⟨((524185311197 : Rat) / 2199023255552), ((524185311201 : Rat) / 2199023255552)⟩, ⟨((-1508334672439 : Rat) / 1099511627776), ((-1508334672437 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G035082P07AtU_exact : edge q11EdgeS005G035082P07U q11EdgeS005G035082Y = q11EdgeS005G035082P07 := by
  refine q11Edge082_exact q11EdgeS005G035082P07U q11EdgeS005G035082Y q11EdgeS005G035082P07LogArgument q11EdgeS005G035082P07AtanArgument q11EdgeS005G035082P07LogValue q11EdgeS005G035082P07AtanValue q11EdgeS005G035082P07
    q11EdgeS005G035082P07LogArgument_exact q11EdgeS005G035082P07AtanArgument_exact q11EdgeS005G035082P07LogValue_exact q11EdgeS005G035082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G035082P07U = N3.frac (-40002864534858919357) (32153024160805300625) := by simp only [q11EdgeS005G035082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G035082Y = N3.frac (12906014002750000) (51444838657288481) := by simp only [q11EdgeS005G035082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (32153024160805300625 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-40002864534858919357 : Int) * 1 < (0 : Int) * 32153024160805300625 := by decide +kernel
  have hBridge19 : q11EdgeS005G035082P07U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (51444838657288481 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 51444838657288481 ≤ (12906014002750000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G035082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G035082P07LogValue.lo = N3.frac (524185311197) (1099511627776) := by simp only [q11EdgeS005G035082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G035082P07LogValue.hi = N3.frac (524185311201) (1099511627776) := by simp only [q11EdgeS005G035082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (524185311197 : Int) * (2199023255552 : Int) = (524185311197 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P07LogValue.lo) = N3.frac (524185311197) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (524185311201 : Int) * (2199023255552 : Int) = (524185311201 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P07LogValue.hi) = N3.frac (524185311201) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G035082P07AtanValue.lo = N3.frac (-1508334672439) (1099511627776) := by simp only [q11EdgeS005G035082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G035082P07AtanValue.hi = N3.frac (-1508334672437) (1099511627776) := by simp only [q11EdgeS005G035082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((524185311201 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1674837944351 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1674837944351) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (32153024160805300625 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (70705247865936184938405560320000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-40002864534858919357 : Int) * (-1674837944351 : Int) * (70705247865936184938405560320000 : Int) = (66998315405714634277675162702307 : Int) * 32153024160805300625 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G035082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P07LogValue.hi) - (1 : Rat))) = N3.frac (66998315405714634277675162702307) (70705247865936184938405560320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (3535262393296809246920278016 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (12906014002750000 : Int) * (-1508334672439 : Int) * (3535262393296809246920278016 : Int) = (-1216661775208191780950453125 : Int) * 51444838657288481 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G035082Y * q11EdgeS005G035082P07AtanValue.lo) = N3.frac (-1216661775208191780950453125) (3535262393296809246920278016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (70705247865936184938405560320000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (3535262393296809246920278016 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (70705247865936184938405560320000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((66998315405714634277675162702307 : Int) * 3535262393296809246920278016 + (-1216661775208191780950453125 : Int) * 70705247865936184938405560320000) * (70705247865936184938405560320000 : Int) = (42665079901550798658666100202307 : Int) * 70705247865936184938405560320000 * 3535262393296809246920278016 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G035082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G035082Y * q11EdgeS005G035082P07AtanValue.lo)) = N3.frac (42665079901550798658666100202307) (70705247865936184938405560320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((524185311197 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1674837944355 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1674837944355) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (32153024160805300625 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (14141049573187236987681112064000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-40002864534858919357 : Int) * (-1674837944355 : Int) * (14141049573187236987681112064000 : Int) = (13399663081174929147162919675947 : Int) * 32153024160805300625 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G035082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P07LogValue.lo) - (1 : Rat))) = N3.frac (13399663081174929147162919675947) (14141049573187236987681112064000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (3535262393296809246920278016 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (12906014002750000 : Int) * (-1508334672437 : Int) * (3535262393296809246920278016 : Int) = (-1216661775206578529200109375 : Int) * 51444838657288481 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G035082Y * q11EdgeS005G035082P07AtanValue.hi) = N3.frac (-1216661775206578529200109375) (3535262393296809246920278016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (14141049573187236987681112064000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (3535262393296809246920278016 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (14141049573187236987681112064000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((13399663081174929147162919675947 : Int) * 3535262393296809246920278016 + (-1216661775206578529200109375 : Int) * 14141049573187236987681112064000) * (14141049573187236987681112064000 : Int) = (8533015980348615030362482175947 : Int) * 14141049573187236987681112064000 * 3535262393296809246920278016 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G035082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G035082Y * q11EdgeS005G035082P07AtanValue.hi)) = N3.frac (8533015980348615030362482175947) (14141049573187236987681112064000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (70705247865936184938405560320000 : Nat) := by decide +kernel
  have hInt79 : (663469160601 : Int) * 70705247865936184938405560320000 ≤ (42665079901550798658666100202307 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (42665079901550798658666100202307 : Int) * 1099511627776 < ((663469160601 : Int)+1) * 70705247865936184938405560320000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G035082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G035082Y * q11EdgeS005G035082P07AtanValue.lo))) = N3.frac (663469160601) 1099511627776 := root129_rdn_cert (663469160601 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (14141049573187236987681112064000 : Nat) := by decide +kernel
  have hInt83 : ((663469160605 : Int)-1) * 14141049573187236987681112064000 < (8533015980348615030362482175947 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (8533015980348615030362482175947 : Int) * 1099511627776 ≤ (663469160605 : Int) * 14141049573187236987681112064000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G035082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G035082Y * q11EdgeS005G035082P07AtanValue.hi))) = N3.frac (663469160605) 1099511627776 := root129_rup_cert (663469160605 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G035082P07.g.lo = N3.frac (663469160601) (1099511627776) := by simp only [q11EdgeS005G035082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (663469160601 : Int) * 1099511627776 = (663469160601 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G035082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G035082Y * q11EdgeS005G035082P07AtanValue.lo))) = q11EdgeS005G035082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G035082P07.g.hi = N3.frac (663469160605) (1099511627776) := by simp only [q11EdgeS005G035082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (663469160605 : Int) * 1099511627776 = (663469160605 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G035082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G035082Y * q11EdgeS005G035082P07AtanValue.hi))) = q11EdgeS005G035082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G035082P07.l.lo = N3.frac (524185311197) (2199023255552) := by simp only [q11EdgeS005G035082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (524185311197 : Int) * 2199023255552 = (524185311197 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P07LogValue.lo) = q11EdgeS005G035082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G035082P07.l.hi = N3.frac (524185311201) (2199023255552) := by simp only [q11EdgeS005G035082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (524185311201 : Int) * 2199023255552 = (524185311201 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P07LogValue.hi) = q11EdgeS005G035082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G035082P07.a.lo = N3.frac (-1508334672439) (1099511627776) := by simp only [q11EdgeS005G035082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-1508334672439 : Int) * 1099511627776 = (-1508334672439 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G035082P07AtanValue.lo = q11EdgeS005G035082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G035082P07.a.hi = N3.frac (-1508334672437) (1099511627776) := by simp only [q11EdgeS005G035082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-1508334672437 : Int) * 1099511627776 = (-1508334672437 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G035082P07AtanValue.hi = q11EdgeS005G035082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G035082P07_exact : edge (q11EdgeS005G035082X - pinnedEdge 7) q11EdgeS005G035082Y = q11EdgeS005G035082P07 := by
  rw [q11EdgeS005G035082P07U_exact]
  exact q11EdgeS005G035082P07AtU_exact

end Li2Lean.P0.Q11Data
end
