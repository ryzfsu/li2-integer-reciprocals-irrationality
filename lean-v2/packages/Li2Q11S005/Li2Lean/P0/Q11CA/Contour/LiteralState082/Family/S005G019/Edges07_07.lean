/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G019.Coordinates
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

def q11EdgeS005G019082P07U : Rat := ((-28594756930846836437 : Rat) / 42002473185262575625)
def q11EdgeS005G019082P07LogArgument : Rat := ((2468570822843739290956588875333530854969 : Rat) / 1764207753678701695521263177208844140625)
def q11EdgeS005G019082P07AtanArgument : Rat := ((-28594756930846836437 : Rat) / 40631400405468750000)
theorem q11EdgeS005G019082P07U_exact : q11EdgeS005G019082X - pinnedEdge 7 = q11EdgeS005G019082P07U := by
  have hBridge1 : q11EdgeS005G019082X = N3.frac (149264203220588489129) (336019785482100605000) := by simp only [q11EdgeS005G019082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (42002473185262575625 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((149264203220588489129 : Int) * 32 - (36 : Int) * 336019785482100605000) * (42002473185262575625 : Int) = (-28594756930846836437 : Int) * 336019785482100605000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G019082X - pinnedEdge 7) = N3.frac (-28594756930846836437) (42002473185262575625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G019082P07U = N3.frac (-28594756930846836437) (42002473185262575625) := by simp only [q11EdgeS005G019082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (42002473185262575625 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (42002473185262575625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-28594756930846836437 : Int) * 42002473185262575625 = (-28594756930846836437 : Int) * 42002473185262575625 := by decide +kernel
  have hBridge12 : (q11EdgeS005G019082X - pinnedEdge 7) = q11EdgeS005G019082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G019082P07LogArgument_exact : q11EdgeS005G019082P07U ^ 2 + q11EdgeS005G019082Y ^ 2 = q11EdgeS005G019082P07LogArgument := by
  have hBridge1 : q11EdgeS005G019082P07U = N3.frac (-28594756930846836437) (42002473185262575625) := by simp only [q11EdgeS005G019082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (42002473185262575625 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (42002473185262575625 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1764207753678701695521263177208844140625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-28594756930846836437 : Int) * (-28594756930846836437 : Int) * (1764207753678701695521263177208844140625 : Int) = (817660123934213189051681648771030854969 : Int) * 42002473185262575625 * 42002473185262575625 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082P07U * q11EdgeS005G019082P07U) = N3.frac (817660123934213189051681648771030854969) (1764207753678701695521263177208844140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P07U ^ 2) = (q11EdgeS005G019082P07U * q11EdgeS005G019082P07U) := pow_two q11EdgeS005G019082P07U
  have hBridge8 : (q11EdgeS005G019082P07U ^ 2) = N3.frac (817660123934213189051681648771030854969) (1764207753678701695521263177208844140625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082Y = N3.frac (65010240648750000) (67203957096420121) := by simp only [q11EdgeS005G019082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (67203957096420121 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (67203957096420121 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4516371849417476340534433733654641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (65010240648750000 : Int) * (65010240648750000 : Int) * (4516371849417476340534433733654641 : Int) = (4226331389208386820876562500000000 : Int) * 67203957096420121 * 67203957096420121 := by decide +kernel
  have hBridge14 : (q11EdgeS005G019082Y * q11EdgeS005G019082Y) = N3.frac (4226331389208386820876562500000000) (4516371849417476340534433733654641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G019082Y ^ 2) = (q11EdgeS005G019082Y * q11EdgeS005G019082Y) := pow_two q11EdgeS005G019082Y
  have hBridge16 : (q11EdgeS005G019082Y ^ 2) = N3.frac (4226331389208386820876562500000000) (4516371849417476340534433733654641) := hBridge15.trans hBridge14
  have hInt17 : (1764207753678701695521263177208844140625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4516371849417476340534433733654641 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1764207753678701695521263177208844140625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((817660123934213189051681648771030854969 : Int) * 4516371849417476340534433733654641 + (4226331389208386820876562500000000 : Int) * 1764207753678701695521263177208844140625) * (1764207753678701695521263177208844140625 : Int) = (2468570822843739290956588875333530854969 : Int) * 1764207753678701695521263177208844140625 * 4516371849417476340534433733654641 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G019082P07U ^ 2) + (q11EdgeS005G019082Y ^ 2)) = N3.frac (2468570822843739290956588875333530854969) (1764207753678701695521263177208844140625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G019082P07LogArgument = N3.frac (2468570822843739290956588875333530854969) (1764207753678701695521263177208844140625) := by simp only [q11EdgeS005G019082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1764207753678701695521263177208844140625 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1764207753678701695521263177208844140625 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2468570822843739290956588875333530854969 : Int) * 1764207753678701695521263177208844140625 = (2468570822843739290956588875333530854969 : Int) * 1764207753678701695521263177208844140625 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G019082P07U ^ 2) + (q11EdgeS005G019082Y ^ 2)) = q11EdgeS005G019082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G019082P07AtanArgument_exact : q11EdgeS005G019082P07U / q11EdgeS005G019082Y = q11EdgeS005G019082P07AtanArgument := by
  have hBridge1 : q11EdgeS005G019082P07U = N3.frac (-28594756930846836437) (42002473185262575625) := by simp only [q11EdgeS005G019082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082Y = N3.frac (65010240648750000) (67203957096420121) := by simp only [q11EdgeS005G019082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (42002473185262575625 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (67203957096420121 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (40631400405468750000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (65010240648750000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-28594756930846836437 : Int) * 67203957096420121 * (40631400405468750000 : Int) = (-28594756930846836437 : Int) * 42002473185262575625 * (65010240648750000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082P07U / q11EdgeS005G019082Y) = N3.frac (-28594756930846836437) (40631400405468750000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G019082P07AtanArgument = N3.frac (-28594756930846836437) (40631400405468750000) := by simp only [q11EdgeS005G019082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (40631400405468750000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (40631400405468750000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-28594756930846836437 : Int) * 40631400405468750000 = (-28594756930846836437 : Int) * 40631400405468750000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G019082P07U / q11EdgeS005G019082Y) = q11EdgeS005G019082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G019082P07LogK : Int := 1
def q11EdgeS005G019082P07LogDown : Rat := ((384623397959 : Rat) / 549755813888)
def q11EdgeS005G019082P07LogUp : Rat := ((769246795919 : Rat) / 1099511627776)
def q11EdgeS005G019082P07LogY : Rat := ((-165132415929 : Rat) / 934379211847)
theorem q11EdgeS005G019082P07LogK_exact : logRed q11EdgeS005G019082P07LogArgument = q11EdgeS005G019082P07LogK := by
  have hBridge1 : q11EdgeS005G019082P07LogArgument = N3.frac (2468570822843739290956588875333530854969) (1764207753678701695521263177208844140625) := by simp only [q11EdgeS005G019082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1764207753678701695521263177208844140625 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-331745898184268390640548241382102288871 : Int) * 2468570822843739290956588875333530854969 + (464196035386499143898072057818116172656 : Int) * 1764207753678701695521263177208844140625 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G019082P07LogArgument.num = (2468570822843739290956588875333530854969 : Int) ∧ q11EdgeS005G019082P07LogArgument.den = (1764207753678701695521263177208844140625 : Nat) := N3.canonical hInt2 (-331745898184268390640548241382102288871) (464196035386499143898072057818116172656) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 130 ≤ 2468570822843739290956588875333530854969 := by decide +kernel
  have hInt6 : (2468570822843739290956588875333530854969 : Nat) < 2 ^ (130 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 2468570822843739290956588875333530854969 = 130 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 1764207753678701695521263177208844140625 := by decide +kernel
  have hInt9 : (1764207753678701695521263177208844140625 : Nat) < 2 ^ (130 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 1764207753678701695521263177208844140625 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (1764207753678701695521263177208844140625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1764207753678701695521263177208844140625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2468570822843739290956588875333530854969 : Int) * 1 * (1764207753678701695521263177208844140625 : Int) = (2468570822843739290956588875333530854969 : Int) * 1764207753678701695521263177208844140625 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G019082P07LogArgument / pow2z (0 : Int)) = N3.frac (2468570822843739290956588875333530854969) (1764207753678701695521263177208844140625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (1764207753678701695521263177208844140625 : Int) := by decide +kernel
  have hInt41 : (4 : Int) * 1764207753678701695521263177208844140625 < (2468570822843739290956588875333530854969 : Int) * 3 := by decide +kernel
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS005G019082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (130 : Int) - 130 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G019082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G019082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2468570822843739290956588875333530854969 : Int) - (Nat.log2 1764207753678701695521263177208844140625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS005G019082P07LogArgument (0) he hBridge42
theorem q11EdgeS005G019082P07LogDown_exact : rdn (q11EdgeS005G019082P07LogArgument / pow2z q11EdgeS005G019082P07LogK) = q11EdgeS005G019082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G019082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G019082P07LogK]
  have hBridge8 : pow2z q11EdgeS005G019082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082P07LogArgument = N3.frac (2468570822843739290956588875333530854969) (1764207753678701695521263177208844140625) := by simp only [q11EdgeS005G019082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1764207753678701695521263177208844140625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3528415507357403391042526354417688281250 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2468570822843739290956588875333530854969 : Int) * 1 * (3528415507357403391042526354417688281250 : Int) = (2468570822843739290956588875333530854969 : Int) * 1764207753678701695521263177208844140625 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082P07LogArgument / pow2z q11EdgeS005G019082P07LogK) = N3.frac (2468570822843739290956588875333530854969) (3528415507357403391042526354417688281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3528415507357403391042526354417688281250 : Nat) := by decide +kernel
  have hInt17 : (769246795918 : Int) * 3528415507357403391042526354417688281250 ≤ (2468570822843739290956588875333530854969 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (2468570822843739290956588875333530854969 : Int) * 1099511627776 < ((769246795918 : Int)+1) * 3528415507357403391042526354417688281250 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G019082P07LogArgument / pow2z q11EdgeS005G019082P07LogK)) = N3.frac (769246795918) 1099511627776 := root129_rdn_cert (769246795918 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G019082P07LogDown = N3.frac (384623397959) (549755813888) := by simp only [q11EdgeS005G019082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (769246795918 : Int) * 549755813888 = (384623397959 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G019082P07LogArgument / pow2z q11EdgeS005G019082P07LogK)) = q11EdgeS005G019082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G019082P07LogUp_exact : rup (q11EdgeS005G019082P07LogArgument / pow2z q11EdgeS005G019082P07LogK) = q11EdgeS005G019082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G019082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G019082P07LogK]
  have hBridge8 : pow2z q11EdgeS005G019082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082P07LogArgument = N3.frac (2468570822843739290956588875333530854969) (1764207753678701695521263177208844140625) := by simp only [q11EdgeS005G019082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1764207753678701695521263177208844140625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3528415507357403391042526354417688281250 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2468570822843739290956588875333530854969 : Int) * 1 * (3528415507357403391042526354417688281250 : Int) = (2468570822843739290956588875333530854969 : Int) * 1764207753678701695521263177208844140625 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082P07LogArgument / pow2z q11EdgeS005G019082P07LogK) = N3.frac (2468570822843739290956588875333530854969) (3528415507357403391042526354417688281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3528415507357403391042526354417688281250 : Nat) := by decide +kernel
  have hInt17 : ((769246795919 : Int)-1) * 3528415507357403391042526354417688281250 < (2468570822843739290956588875333530854969 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (2468570822843739290956588875333530854969 : Int) * 1099511627776 ≤ (769246795919 : Int) * 3528415507357403391042526354417688281250 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G019082P07LogArgument / pow2z q11EdgeS005G019082P07LogK)) = N3.frac (769246795919) 1099511627776 := root129_rup_cert (769246795919 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G019082P07LogUp = N3.frac (769246795919) (1099511627776) := by simp only [q11EdgeS005G019082P07LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (769246795919 : Int) * 1099511627776 = (769246795919 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G019082P07LogArgument / pow2z q11EdgeS005G019082P07LogK)) = q11EdgeS005G019082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G019082P07LogY_exact : logCoordinate q11EdgeS005G019082P07LogDown = q11EdgeS005G019082P07LogY := by
  have hBridge1 : q11EdgeS005G019082P07LogDown = N3.frac (384623397959) (549755813888) := by simp only [q11EdgeS005G019082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((384623397959 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-165132415929 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G019082P07LogDown - (1 : Rat)) = N3.frac (-165132415929) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((384623397959 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (934379211847 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G019082P07LogDown + (1 : Rat)) = N3.frac (934379211847) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (934379211847 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (934379211847 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-165132415929 : Int) * 549755813888 * (934379211847 : Int) = (-165132415929 : Int) * 549755813888 * (934379211847 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G019082P07LogDown - (1 : Rat)) / (q11EdgeS005G019082P07LogDown + (1 : Rat))) = N3.frac (-165132415929) (934379211847) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G019082P07LogDown = ((q11EdgeS005G019082P07LogDown - (1 : Rat)) / (q11EdgeS005G019082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G019082P07LogDown = N3.frac (-165132415929) (934379211847) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G019082P07LogY = N3.frac (-165132415929) (934379211847) := by simp only [q11EdgeS005G019082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (934379211847 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (934379211847 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-165132415929 : Int) * 934379211847 = (-165132415929 : Int) * 934379211847 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G019082P07LogDown = q11EdgeS005G019082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G019082P07LogH0 : Rat := ((197367794453472636923660433719213467855065420776622608668649933019890995896863382888832543002973792601896112477252400133708 : Rat) / 195295576289511339208200576275399709421781288394144241993649553161978403061231863884841671565704836633653621786049752378865)
def q11EdgeS005G019082P07LogH1 : Rat := ((227977539082211501318441149334956827321290853557865627273730172501804169379836914244461756005116769 : Rat) / 671069229283614040621256780343111285655568632859484722216799355792737802941644717941312839146549955)
def q11EdgeS005G019082P07LogH2 : Rat := ((52414106796111300639105598493986413947114381605180318878741880031596800608 : Rat) / 256212158597612532488152266897881202420781374982700223524674958611653707665)
def q11EdgeS005G019082P07LogH3 : Rat := ((8593548215150311096889198653373042943433765088215 : Rat) / 58692606379814871947099388637100771523157530766637)
def q11EdgeS005G019082P07LogH4 : Rat := ((9849128059964964233062868 : Rat) / 86433386641650269609989491)
def q11EdgeS005G019082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G019082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G019082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G019082P07LogP1 : Rat := ((27268714790548252933041 : Rat) / 873064511531820905151409)
def q11EdgeS005G019082P07LogP2 : Rat := ((743582806328265049828052574031368059229507681 : Rat) / 762241641296297038274018034248061967833214685281)
def q11EdgeS005G019082P07LogP3 : Rat := ((20276547468920938213814633351815815957079119433313683386682688187921 : Rat) / 665486126227565019449746147786704421872159415539481100064090801588710929)
def q11EdgeS005G019082P07LogP4 : Rat := ((552915389867018129833504243966148626264940431233058534672423277149467690009796133637997761 : Rat) / 581012319726072762442646563067628818749410071739813612308917191162543552330428327221915878048961)
def q11EdgeS005G019082P07LogP5 : Rat := ((15077292069588510894407118115597426551114525806700167721528308128621352295033499969019019755657079064194840921201 : Rat) / 507261237115613868073248250065973271225405943880894135048440397823320527431771075025562783287545030217282134509220136049)
def q11EdgeS005G019082P07LogP6 : Rat := ((411138377259404105839863220215882759829939774845641652324542830833608820688007502426105358937754838258562934818790590322938858610302241 : Rat) / 442871784201370602465238269225158142572334070274011075348918396905978891980988964679010240501574198437978159167519739966167311340708815924043041)
theorem q11EdgeS005G019082P07LogH6_exact : hsum (q11EdgeS005G019082P07LogY ^ 2) 6 0 = q11EdgeS005G019082P07LogH6 := by
  have hBridge1 : q11EdgeS005G019082P07LogY = N3.frac (-165132415929) (934379211847) := by simp only [q11EdgeS005G019082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (934379211847 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (934379211847 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (873064511531820905151409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-165132415929 : Int) * (-165132415929 : Int) * (873064511531820905151409 : Int) = (27268714790548252933041 : Int) * 934379211847 * 934379211847 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082P07LogY * q11EdgeS005G019082P07LogY) = N3.frac (27268714790548252933041) (873064511531820905151409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P07LogY ^ 2) = (q11EdgeS005G019082P07LogY * q11EdgeS005G019082P07LogY) := pow_two q11EdgeS005G019082P07LogY
  have hBridge8 : (q11EdgeS005G019082P07LogY ^ 2) = N3.frac (27268714790548252933041) (873064511531820905151409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082P07LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G019082P07LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G019082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G019082P07LogH5_exact : hsum (q11EdgeS005G019082P07LogY ^ 2) 5 1 = q11EdgeS005G019082P07LogH5 := by
  have hBridge1 : q11EdgeS005G019082P07LogY = N3.frac (-165132415929) (934379211847) := by simp only [q11EdgeS005G019082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (934379211847 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (934379211847 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (873064511531820905151409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-165132415929 : Int) * (-165132415929 : Int) * (873064511531820905151409 : Int) = (27268714790548252933041 : Int) * 934379211847 * 934379211847 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082P07LogY * q11EdgeS005G019082P07LogY) = N3.frac (27268714790548252933041) (873064511531820905151409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P07LogY ^ 2) = (q11EdgeS005G019082P07LogY * q11EdgeS005G019082P07LogY) := pow_two q11EdgeS005G019082P07LogY
  have hBridge8 : (q11EdgeS005G019082P07LogY ^ 2) = N3.frac (27268714790548252933041) (873064511531820905151409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082P07LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G019082P07LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G019082P07LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G019082P07LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (873064511531820905151409 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (27268714790548252933041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 873064511531820905151409 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G019082P07LogY ^ 2) * q11EdgeS005G019082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G019082P07LogY ^ 2) * q11EdgeS005G019082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G019082P07LogY ^ 2) * q11EdgeS005G019082P07LogH6)) = q11EdgeS005G019082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G019082P07LogY ^ 2) 5 0 q11EdgeS005G019082P07LogH6 q11EdgeS005G019082P07LogH5 q11EdgeS005G019082P07LogH6_exact hBridge32
theorem q11EdgeS005G019082P07LogH4_exact : hsum (q11EdgeS005G019082P07LogY ^ 2) 4 2 = q11EdgeS005G019082P07LogH4 := by
  have hBridge1 : q11EdgeS005G019082P07LogY = N3.frac (-165132415929) (934379211847) := by simp only [q11EdgeS005G019082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (934379211847 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (934379211847 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (873064511531820905151409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-165132415929 : Int) * (-165132415929 : Int) * (873064511531820905151409 : Int) = (27268714790548252933041 : Int) * 934379211847 * 934379211847 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082P07LogY * q11EdgeS005G019082P07LogY) = N3.frac (27268714790548252933041) (873064511531820905151409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P07LogY ^ 2) = (q11EdgeS005G019082P07LogY * q11EdgeS005G019082P07LogY) := pow_two q11EdgeS005G019082P07LogY
  have hBridge8 : (q11EdgeS005G019082P07LogY ^ 2) = N3.frac (27268714790548252933041) (873064511531820905151409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082P07LogH4 = N3.frac (9849128059964964233062868) (86433386641650269609989491) := by simp only [q11EdgeS005G019082P07LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G019082P07LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G019082P07LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (873064511531820905151409 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9603709626850029956665499 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (27268714790548252933041 : Int) * (1 : Int) * (9603709626850029956665499 : Int) = (27268714790548252933041 : Int) * 873064511531820905151409 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G019082P07LogY ^ 2) * q11EdgeS005G019082P07LogH5) = N3.frac (27268714790548252933041) (9603709626850029956665499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (9603709626850029956665499 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (86433386641650269609989491 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 9603709626850029956665499 + (27268714790548252933041 : Int) * 9) * (86433386641650269609989491 : Int) = (9849128059964964233062868 : Int) * 9 * 9603709626850029956665499 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G019082P07LogY ^ 2) * q11EdgeS005G019082P07LogH5)) = N3.frac (9849128059964964233062868) (86433386641650269609989491) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (86433386641650269609989491 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (86433386641650269609989491 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (9849128059964964233062868 : Int) * 86433386641650269609989491 = (9849128059964964233062868 : Int) * 86433386641650269609989491 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G019082P07LogY ^ 2) * q11EdgeS005G019082P07LogH5)) = q11EdgeS005G019082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G019082P07LogY ^ 2) 4 1 q11EdgeS005G019082P07LogH5 q11EdgeS005G019082P07LogH4 q11EdgeS005G019082P07LogH5_exact hBridge32
theorem q11EdgeS005G019082P07LogH3_exact : hsum (q11EdgeS005G019082P07LogY ^ 2) 3 3 = q11EdgeS005G019082P07LogH3 := by
  have hBridge1 : q11EdgeS005G019082P07LogY = N3.frac (-165132415929) (934379211847) := by simp only [q11EdgeS005G019082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (934379211847 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (934379211847 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (873064511531820905151409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-165132415929 : Int) * (-165132415929 : Int) * (873064511531820905151409 : Int) = (27268714790548252933041 : Int) * 934379211847 * 934379211847 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082P07LogY * q11EdgeS005G019082P07LogY) = N3.frac (27268714790548252933041) (873064511531820905151409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P07LogY ^ 2) = (q11EdgeS005G019082P07LogY * q11EdgeS005G019082P07LogY) := pow_two q11EdgeS005G019082P07LogY
  have hBridge8 : (q11EdgeS005G019082P07LogY ^ 2) = N3.frac (27268714790548252933041) (873064511531820905151409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082P07LogH3 = N3.frac (8593548215150311096889198653373042943433765088215) (58692606379814871947099388637100771523157530766637) := by simp only [q11EdgeS005G019082P07LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G019082P07LogH4 = N3.frac (9849128059964964233062868) (86433386641650269609989491) := by simp only [q11EdgeS005G019082P07LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (873064511531820905151409 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (86433386641650269609989491 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (8384658054259267421014198376728681646165361538091 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (27268714790548252933041 : Int) * (9849128059964964233062868 : Int) * (8384658054259267421014198376728681646165361538091 : Int) = (29841451555863382267857182377765899609771935732 : Int) * 873064511531820905151409 * 86433386641650269609989491 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G019082P07LogY ^ 2) * q11EdgeS005G019082P07LogH4) = N3.frac (29841451555863382267857182377765899609771935732) (8384658054259267421014198376728681646165361538091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (8384658054259267421014198376728681646165361538091 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (58692606379814871947099388637100771523157530766637 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 8384658054259267421014198376728681646165361538091 + (29841451555863382267857182377765899609771935732 : Int) * 7) * (58692606379814871947099388637100771523157530766637 : Int) = (8593548215150311096889198653373042943433765088215 : Int) * 7 * 8384658054259267421014198376728681646165361538091 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G019082P07LogY ^ 2) * q11EdgeS005G019082P07LogH4)) = N3.frac (8593548215150311096889198653373042943433765088215) (58692606379814871947099388637100771523157530766637) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (58692606379814871947099388637100771523157530766637 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (58692606379814871947099388637100771523157530766637 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8593548215150311096889198653373042943433765088215 : Int) * 58692606379814871947099388637100771523157530766637 = (8593548215150311096889198653373042943433765088215 : Int) * 58692606379814871947099388637100771523157530766637 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G019082P07LogY ^ 2) * q11EdgeS005G019082P07LogH4)) = q11EdgeS005G019082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G019082P07LogY ^ 2) 3 2 q11EdgeS005G019082P07LogH4 q11EdgeS005G019082P07LogH3 q11EdgeS005G019082P07LogH4_exact hBridge32
theorem q11EdgeS005G019082P07LogH2_exact : hsum (q11EdgeS005G019082P07LogY ^ 2) 2 4 = q11EdgeS005G019082P07LogH2 := by
  have hBridge1 : q11EdgeS005G019082P07LogY = N3.frac (-165132415929) (934379211847) := by simp only [q11EdgeS005G019082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (934379211847 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (934379211847 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (873064511531820905151409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-165132415929 : Int) * (-165132415929 : Int) * (873064511531820905151409 : Int) = (27268714790548252933041 : Int) * 934379211847 * 934379211847 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082P07LogY * q11EdgeS005G019082P07LogY) = N3.frac (27268714790548252933041) (873064511531820905151409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P07LogY ^ 2) = (q11EdgeS005G019082P07LogY * q11EdgeS005G019082P07LogY) := pow_two q11EdgeS005G019082P07LogY
  have hBridge8 : (q11EdgeS005G019082P07LogY ^ 2) = N3.frac (27268714790548252933041) (873064511531820905151409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082P07LogH2 = N3.frac (52414106796111300639105598493986413947114381605180318878741880031596800608) (256212158597612532488152266897881202420781374982700223524674958611653707665) := by simp only [q11EdgeS005G019082P07LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G019082P07LogH3 = N3.frac (8593548215150311096889198653373042943433765088215) (58692606379814871947099388637100771523157530766637) := by simp only [q11EdgeS005G019082P07LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (873064511531820905151409 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (58692606379814871947099388637100771523157530766637 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (51242431719522506497630453379576240484156274996540044704934991722330741533 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (27268714790548252933041 : Int) * (8593548215150311096889198653373042943433765088215 : Int) * (51242431719522506497630453379576240484156274996540044704934991722330741533 : Int) = (234335015317758828295029022882034692591621321728054834761377661853211815 : Int) * 873064511531820905151409 * 58692606379814871947099388637100771523157530766637 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G019082P07LogY ^ 2) * q11EdgeS005G019082P07LogH3) = N3.frac (234335015317758828295029022882034692591621321728054834761377661853211815) (51242431719522506497630453379576240484156274996540044704934991722330741533) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (51242431719522506497630453379576240484156274996540044704934991722330741533 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (256212158597612532488152266897881202420781374982700223524674958611653707665 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 51242431719522506497630453379576240484156274996540044704934991722330741533 + (234335015317758828295029022882034692591621321728054834761377661853211815 : Int) * 5) * (256212158597612532488152266897881202420781374982700223524674958611653707665 : Int) = (52414106796111300639105598493986413947114381605180318878741880031596800608 : Int) * 5 * 51242431719522506497630453379576240484156274996540044704934991722330741533 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G019082P07LogY ^ 2) * q11EdgeS005G019082P07LogH3)) = N3.frac (52414106796111300639105598493986413947114381605180318878741880031596800608) (256212158597612532488152266897881202420781374982700223524674958611653707665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (256212158597612532488152266897881202420781374982700223524674958611653707665 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (256212158597612532488152266897881202420781374982700223524674958611653707665 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (52414106796111300639105598493986413947114381605180318878741880031596800608 : Int) * 256212158597612532488152266897881202420781374982700223524674958611653707665 = (52414106796111300639105598493986413947114381605180318878741880031596800608 : Int) * 256212158597612532488152266897881202420781374982700223524674958611653707665 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G019082P07LogY ^ 2) * q11EdgeS005G019082P07LogH3)) = q11EdgeS005G019082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G019082P07LogY ^ 2) 2 3 q11EdgeS005G019082P07LogH3 q11EdgeS005G019082P07LogH2 q11EdgeS005G019082P07LogH3_exact hBridge32
theorem q11EdgeS005G019082P07LogH1_exact : hsum (q11EdgeS005G019082P07LogY ^ 2) 1 5 = q11EdgeS005G019082P07LogH1 := by
  have hBridge1 : q11EdgeS005G019082P07LogY = N3.frac (-165132415929) (934379211847) := by simp only [q11EdgeS005G019082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (934379211847 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (934379211847 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (873064511531820905151409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-165132415929 : Int) * (-165132415929 : Int) * (873064511531820905151409 : Int) = (27268714790548252933041 : Int) * 934379211847 * 934379211847 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082P07LogY * q11EdgeS005G019082P07LogY) = N3.frac (27268714790548252933041) (873064511531820905151409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P07LogY ^ 2) = (q11EdgeS005G019082P07LogY * q11EdgeS005G019082P07LogY) := pow_two q11EdgeS005G019082P07LogY
  have hBridge8 : (q11EdgeS005G019082P07LogY ^ 2) = N3.frac (27268714790548252933041) (873064511531820905151409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082P07LogH1 = N3.frac (227977539082211501318441149334956827321290853557865627273730172501804169379836914244461756005116769) (671069229283614040621256780343111285655568632859484722216799355792737802941644717941312839146549955) := by simp only [q11EdgeS005G019082P07LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G019082P07LogH2 = N3.frac (52414106796111300639105598493986413947114381605180318878741880031596800608) (256212158597612532488152266897881202420781374982700223524674958611653707665) := by simp only [q11EdgeS005G019082P07LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (873064511531820905151409 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (256212158597612532488152266897881202420781374982700223524674958611653707665 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (223689743094538013540418926781037095218522877619828240738933118597579267647214905980437613048849985 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (27268714790548252933041 : Int) * (52414106796111300639105598493986413947114381605180318878741880031596800608 : Int) * (223689743094538013540418926781037095218522877619828240738933118597579267647214905980437613048849985 : Int) = (1429265329224495926007407517973244034255991979345795511599017968074967244207336088008047652088928 : Int) * 873064511531820905151409 * 256212158597612532488152266897881202420781374982700223524674958611653707665 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G019082P07LogY ^ 2) * q11EdgeS005G019082P07LogH2) = N3.frac (1429265329224495926007407517973244034255991979345795511599017968074967244207336088008047652088928) (223689743094538013540418926781037095218522877619828240738933118597579267647214905980437613048849985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (223689743094538013540418926781037095218522877619828240738933118597579267647214905980437613048849985 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (671069229283614040621256780343111285655568632859484722216799355792737802941644717941312839146549955 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 223689743094538013540418926781037095218522877619828240738933118597579267647214905980437613048849985 + (1429265329224495926007407517973244034255991979345795511599017968074967244207336088008047652088928 : Int) * 3) * (671069229283614040621256780343111285655568632859484722216799355792737802941644717941312839146549955 : Int) = (227977539082211501318441149334956827321290853557865627273730172501804169379836914244461756005116769 : Int) * 3 * 223689743094538013540418926781037095218522877619828240738933118597579267647214905980437613048849985 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G019082P07LogY ^ 2) * q11EdgeS005G019082P07LogH2)) = N3.frac (227977539082211501318441149334956827321290853557865627273730172501804169379836914244461756005116769) (671069229283614040621256780343111285655568632859484722216799355792737802941644717941312839146549955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (671069229283614040621256780343111285655568632859484722216799355792737802941644717941312839146549955 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (671069229283614040621256780343111285655568632859484722216799355792737802941644717941312839146549955 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (227977539082211501318441149334956827321290853557865627273730172501804169379836914244461756005116769 : Int) * 671069229283614040621256780343111285655568632859484722216799355792737802941644717941312839146549955 = (227977539082211501318441149334956827321290853557865627273730172501804169379836914244461756005116769 : Int) * 671069229283614040621256780343111285655568632859484722216799355792737802941644717941312839146549955 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G019082P07LogY ^ 2) * q11EdgeS005G019082P07LogH2)) = q11EdgeS005G019082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G019082P07LogY ^ 2) 1 4 q11EdgeS005G019082P07LogH2 q11EdgeS005G019082P07LogH1 q11EdgeS005G019082P07LogH2_exact hBridge32
theorem q11EdgeS005G019082P07LogH0_exact : hsum (q11EdgeS005G019082P07LogY ^ 2) 0 6 = q11EdgeS005G019082P07LogH0 := by
  have hBridge1 : q11EdgeS005G019082P07LogY = N3.frac (-165132415929) (934379211847) := by simp only [q11EdgeS005G019082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (934379211847 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (934379211847 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (873064511531820905151409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-165132415929 : Int) * (-165132415929 : Int) * (873064511531820905151409 : Int) = (27268714790548252933041 : Int) * 934379211847 * 934379211847 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082P07LogY * q11EdgeS005G019082P07LogY) = N3.frac (27268714790548252933041) (873064511531820905151409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P07LogY ^ 2) = (q11EdgeS005G019082P07LogY * q11EdgeS005G019082P07LogY) := pow_two q11EdgeS005G019082P07LogY
  have hBridge8 : (q11EdgeS005G019082P07LogY ^ 2) = N3.frac (27268714790548252933041) (873064511531820905151409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082P07LogH0 = N3.frac (197367794453472636923660433719213467855065420776622608668649933019890995896863382888832543002973792601896112477252400133708) (195295576289511339208200576275399709421781288394144241993649553161978403061231863884841671565704836633653621786049752378865) := by simp only [q11EdgeS005G019082P07LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G019082P07LogH1 = N3.frac (227977539082211501318441149334956827321290853557865627273730172501804169379836914244461756005116769) (671069229283614040621256780343111285655568632859484722216799355792737802941644717941312839146549955) := by simp only [q11EdgeS005G019082P07LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (873064511531820905151409 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (671069229283614040621256780343111285655568632859484722216799355792737802941644717941312839146549955 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (195295576289511339208200576275399709421781288394144241993649553161978403061231863884841671565704836633653621786049752378865 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (27268714790548252933041 : Int) * (227977539082211501318441149334956827321290853557865627273730172501804169379836914244461756005116769 : Int) * (195295576289511339208200576275399709421781288394144241993649553161978403061231863884841671565704836633653621786049752378865 : Int) = (2072218163961297715459857443813758433284132382478366675000379857912592835631519003990871437268955968242490691202647754843 : Int) * 873064511531820905151409 * 671069229283614040621256780343111285655568632859484722216799355792737802941644717941312839146549955 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G019082P07LogY ^ 2) * q11EdgeS005G019082P07LogH1) = N3.frac (2072218163961297715459857443813758433284132382478366675000379857912592835631519003990871437268955968242490691202647754843) (195295576289511339208200576275399709421781288394144241993649553161978403061231863884841671565704836633653621786049752378865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (195295576289511339208200576275399709421781288394144241993649553161978403061231863884841671565704836633653621786049752378865 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (195295576289511339208200576275399709421781288394144241993649553161978403061231863884841671565704836633653621786049752378865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 195295576289511339208200576275399709421781288394144241993649553161978403061231863884841671565704836633653621786049752378865 + (2072218163961297715459857443813758433284132382478366675000379857912592835631519003990871437268955968242490691202647754843 : Int) * 1) * (195295576289511339208200576275399709421781288394144241993649553161978403061231863884841671565704836633653621786049752378865 : Int) = (197367794453472636923660433719213467855065420776622608668649933019890995896863382888832543002973792601896112477252400133708 : Int) * 1 * 195295576289511339208200576275399709421781288394144241993649553161978403061231863884841671565704836633653621786049752378865 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G019082P07LogY ^ 2) * q11EdgeS005G019082P07LogH1)) = N3.frac (197367794453472636923660433719213467855065420776622608668649933019890995896863382888832543002973792601896112477252400133708) (195295576289511339208200576275399709421781288394144241993649553161978403061231863884841671565704836633653621786049752378865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (195295576289511339208200576275399709421781288394144241993649553161978403061231863884841671565704836633653621786049752378865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (195295576289511339208200576275399709421781288394144241993649553161978403061231863884841671565704836633653621786049752378865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (197367794453472636923660433719213467855065420776622608668649933019890995896863382888832543002973792601896112477252400133708 : Int) * 195295576289511339208200576275399709421781288394144241993649553161978403061231863884841671565704836633653621786049752378865 = (197367794453472636923660433719213467855065420776622608668649933019890995896863382888832543002973792601896112477252400133708 : Int) * 195295576289511339208200576275399709421781288394144241993649553161978403061231863884841671565704836633653621786049752378865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G019082P07LogY ^ 2) * q11EdgeS005G019082P07LogH1)) = q11EdgeS005G019082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G019082P07LogY ^ 2) 0 5 q11EdgeS005G019082P07LogH1 q11EdgeS005G019082P07LogH0 q11EdgeS005G019082P07LogH1_exact hBridge32
theorem q11EdgeS005G019082P07LogP0_exact : (q11EdgeS005G019082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G019082P07LogP0 := by
  have hBridge1 : q11EdgeS005G019082P07LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G019082P07LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G019082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G019082P07LogP1_exact : (q11EdgeS005G019082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G019082P07LogP1 := by
  have hBridge1 : q11EdgeS005G019082P07LogP1 = N3.frac (27268714790548252933041) (873064511531820905151409) := by simp only [q11EdgeS005G019082P07LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082P07LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G019082P07LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082P07LogY = N3.frac (-165132415929) (934379211847) := by simp only [q11EdgeS005G019082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (934379211847 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (934379211847 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (873064511531820905151409 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-165132415929 : Int) * (-165132415929 : Int) * (873064511531820905151409 : Int) = (27268714790548252933041 : Int) * 934379211847 * 934379211847 := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082P07LogY * q11EdgeS005G019082P07LogY) = N3.frac (27268714790548252933041) (873064511531820905151409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P07LogY ^ 2) = (q11EdgeS005G019082P07LogY * q11EdgeS005G019082P07LogY) := pow_two q11EdgeS005G019082P07LogY
  have hBridge10 : (q11EdgeS005G019082P07LogY ^ 2) = N3.frac (27268714790548252933041) (873064511531820905151409) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (873064511531820905151409 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (873064511531820905151409 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (27268714790548252933041 : Int) * (873064511531820905151409 : Int) = (27268714790548252933041 : Int) * 1 * 873064511531820905151409 := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082P07LogP0 * (q11EdgeS005G019082P07LogY ^ 2)) = N3.frac (27268714790548252933041) (873064511531820905151409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (873064511531820905151409 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (873064511531820905151409 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (27268714790548252933041 : Int) * 873064511531820905151409 = (27268714790548252933041 : Int) * 873064511531820905151409 := by decide +kernel
  have hBridge19 : (q11EdgeS005G019082P07LogP0 * (q11EdgeS005G019082P07LogY ^ 2)) = q11EdgeS005G019082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P07LogY ^ 2) 0 q11EdgeS005G019082P07LogP0 q11EdgeS005G019082P07LogP1 q11EdgeS005G019082P07LogP0_exact hBridge19
theorem q11EdgeS005G019082P07LogP2_exact : (q11EdgeS005G019082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G019082P07LogP2 := by
  have hBridge1 : q11EdgeS005G019082P07LogP2 = N3.frac (743582806328265049828052574031368059229507681) (762241641296297038274018034248061967833214685281) := by simp only [q11EdgeS005G019082P07LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082P07LogP1 = N3.frac (27268714790548252933041) (873064511531820905151409) := by simp only [q11EdgeS005G019082P07LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082P07LogY = N3.frac (-165132415929) (934379211847) := by simp only [q11EdgeS005G019082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (934379211847 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (934379211847 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (873064511531820905151409 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-165132415929 : Int) * (-165132415929 : Int) * (873064511531820905151409 : Int) = (27268714790548252933041 : Int) * 934379211847 * 934379211847 := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082P07LogY * q11EdgeS005G019082P07LogY) = N3.frac (27268714790548252933041) (873064511531820905151409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P07LogY ^ 2) = (q11EdgeS005G019082P07LogY * q11EdgeS005G019082P07LogY) := pow_two q11EdgeS005G019082P07LogY
  have hBridge10 : (q11EdgeS005G019082P07LogY ^ 2) = N3.frac (27268714790548252933041) (873064511531820905151409) := hBridge9.trans hBridge8
  have hInt11 : (873064511531820905151409 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (873064511531820905151409 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (762241641296297038274018034248061967833214685281 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (27268714790548252933041 : Int) * (27268714790548252933041 : Int) * (762241641296297038274018034248061967833214685281 : Int) = (743582806328265049828052574031368059229507681 : Int) * 873064511531820905151409 * 873064511531820905151409 := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082P07LogP1 * (q11EdgeS005G019082P07LogY ^ 2)) = N3.frac (743582806328265049828052574031368059229507681) (762241641296297038274018034248061967833214685281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (762241641296297038274018034248061967833214685281 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (762241641296297038274018034248061967833214685281 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (743582806328265049828052574031368059229507681 : Int) * 762241641296297038274018034248061967833214685281 = (743582806328265049828052574031368059229507681 : Int) * 762241641296297038274018034248061967833214685281 := by decide +kernel
  have hBridge19 : (q11EdgeS005G019082P07LogP1 * (q11EdgeS005G019082P07LogY ^ 2)) = q11EdgeS005G019082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P07LogY ^ 2) 1 q11EdgeS005G019082P07LogP1 q11EdgeS005G019082P07LogP2 q11EdgeS005G019082P07LogP1_exact hBridge19
theorem q11EdgeS005G019082P07LogP3_exact : (q11EdgeS005G019082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G019082P07LogP3 := by
  have hBridge1 : q11EdgeS005G019082P07LogP3 = N3.frac (20276547468920938213814633351815815957079119433313683386682688187921) (665486126227565019449746147786704421872159415539481100064090801588710929) := by simp only [q11EdgeS005G019082P07LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082P07LogP2 = N3.frac (743582806328265049828052574031368059229507681) (762241641296297038274018034248061967833214685281) := by simp only [q11EdgeS005G019082P07LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082P07LogY = N3.frac (-165132415929) (934379211847) := by simp only [q11EdgeS005G019082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (934379211847 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (934379211847 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (873064511531820905151409 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-165132415929 : Int) * (-165132415929 : Int) * (873064511531820905151409 : Int) = (27268714790548252933041 : Int) * 934379211847 * 934379211847 := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082P07LogY * q11EdgeS005G019082P07LogY) = N3.frac (27268714790548252933041) (873064511531820905151409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P07LogY ^ 2) = (q11EdgeS005G019082P07LogY * q11EdgeS005G019082P07LogY) := pow_two q11EdgeS005G019082P07LogY
  have hBridge10 : (q11EdgeS005G019082P07LogY ^ 2) = N3.frac (27268714790548252933041) (873064511531820905151409) := hBridge9.trans hBridge8
  have hInt11 : (762241641296297038274018034248061967833214685281 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (873064511531820905151409 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (665486126227565019449746147786704421872159415539481100064090801588710929 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (743582806328265049828052574031368059229507681 : Int) * (27268714790548252933041 : Int) * (665486126227565019449746147786704421872159415539481100064090801588710929 : Int) = (20276547468920938213814633351815815957079119433313683386682688187921 : Int) * 762241641296297038274018034248061967833214685281 * 873064511531820905151409 := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082P07LogP2 * (q11EdgeS005G019082P07LogY ^ 2)) = N3.frac (20276547468920938213814633351815815957079119433313683386682688187921) (665486126227565019449746147786704421872159415539481100064090801588710929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (665486126227565019449746147786704421872159415539481100064090801588710929 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (665486126227565019449746147786704421872159415539481100064090801588710929 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (20276547468920938213814633351815815957079119433313683386682688187921 : Int) * 665486126227565019449746147786704421872159415539481100064090801588710929 = (20276547468920938213814633351815815957079119433313683386682688187921 : Int) * 665486126227565019449746147786704421872159415539481100064090801588710929 := by decide +kernel
  have hBridge19 : (q11EdgeS005G019082P07LogP2 * (q11EdgeS005G019082P07LogY ^ 2)) = q11EdgeS005G019082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P07LogY ^ 2) 2 q11EdgeS005G019082P07LogP2 q11EdgeS005G019082P07LogP3 q11EdgeS005G019082P07LogP2_exact hBridge19
theorem q11EdgeS005G019082P07LogP4_exact : (q11EdgeS005G019082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G019082P07LogP4 := by
  have hBridge1 : q11EdgeS005G019082P07LogP4 = N3.frac (552915389867018129833504243966148626264940431233058534672423277149467690009796133637997761) (581012319726072762442646563067628818749410071739813612308917191162543552330428327221915878048961) := by simp only [q11EdgeS005G019082P07LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082P07LogP3 = N3.frac (20276547468920938213814633351815815957079119433313683386682688187921) (665486126227565019449746147786704421872159415539481100064090801588710929) := by simp only [q11EdgeS005G019082P07LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082P07LogY = N3.frac (-165132415929) (934379211847) := by simp only [q11EdgeS005G019082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (934379211847 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (934379211847 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (873064511531820905151409 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-165132415929 : Int) * (-165132415929 : Int) * (873064511531820905151409 : Int) = (27268714790548252933041 : Int) * 934379211847 * 934379211847 := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082P07LogY * q11EdgeS005G019082P07LogY) = N3.frac (27268714790548252933041) (873064511531820905151409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P07LogY ^ 2) = (q11EdgeS005G019082P07LogY * q11EdgeS005G019082P07LogY) := pow_two q11EdgeS005G019082P07LogY
  have hBridge10 : (q11EdgeS005G019082P07LogY ^ 2) = N3.frac (27268714790548252933041) (873064511531820905151409) := hBridge9.trans hBridge8
  have hInt11 : (665486126227565019449746147786704421872159415539481100064090801588710929 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (873064511531820905151409 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (581012319726072762442646563067628818749410071739813612308917191162543552330428327221915878048961 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (20276547468920938213814633351815815957079119433313683386682688187921 : Int) * (27268714790548252933041 : Int) * (581012319726072762442646563067628818749410071739813612308917191162543552330428327221915878048961 : Int) = (552915389867018129833504243966148626264940431233058534672423277149467690009796133637997761 : Int) * 665486126227565019449746147786704421872159415539481100064090801588710929 * 873064511531820905151409 := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082P07LogP3 * (q11EdgeS005G019082P07LogY ^ 2)) = N3.frac (552915389867018129833504243966148626264940431233058534672423277149467690009796133637997761) (581012319726072762442646563067628818749410071739813612308917191162543552330428327221915878048961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (581012319726072762442646563067628818749410071739813612308917191162543552330428327221915878048961 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (581012319726072762442646563067628818749410071739813612308917191162543552330428327221915878048961 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (552915389867018129833504243966148626264940431233058534672423277149467690009796133637997761 : Int) * 581012319726072762442646563067628818749410071739813612308917191162543552330428327221915878048961 = (552915389867018129833504243966148626264940431233058534672423277149467690009796133637997761 : Int) * 581012319726072762442646563067628818749410071739813612308917191162543552330428327221915878048961 := by decide +kernel
  have hBridge19 : (q11EdgeS005G019082P07LogP3 * (q11EdgeS005G019082P07LogY ^ 2)) = q11EdgeS005G019082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P07LogY ^ 2) 3 q11EdgeS005G019082P07LogP3 q11EdgeS005G019082P07LogP4 q11EdgeS005G019082P07LogP3_exact hBridge19
theorem q11EdgeS005G019082P07LogP5_exact : (q11EdgeS005G019082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G019082P07LogP5 := by
  have hBridge1 : q11EdgeS005G019082P07LogP5 = N3.frac (15077292069588510894407118115597426551114525806700167721528308128621352295033499969019019755657079064194840921201) (507261237115613868073248250065973271225405943880894135048440397823320527431771075025562783287545030217282134509220136049) := by simp only [q11EdgeS005G019082P07LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082P07LogP4 = N3.frac (552915389867018129833504243966148626264940431233058534672423277149467690009796133637997761) (581012319726072762442646563067628818749410071739813612308917191162543552330428327221915878048961) := by simp only [q11EdgeS005G019082P07LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082P07LogY = N3.frac (-165132415929) (934379211847) := by simp only [q11EdgeS005G019082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (934379211847 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (934379211847 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (873064511531820905151409 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-165132415929 : Int) * (-165132415929 : Int) * (873064511531820905151409 : Int) = (27268714790548252933041 : Int) * 934379211847 * 934379211847 := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082P07LogY * q11EdgeS005G019082P07LogY) = N3.frac (27268714790548252933041) (873064511531820905151409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P07LogY ^ 2) = (q11EdgeS005G019082P07LogY * q11EdgeS005G019082P07LogY) := pow_two q11EdgeS005G019082P07LogY
  have hBridge10 : (q11EdgeS005G019082P07LogY ^ 2) = N3.frac (27268714790548252933041) (873064511531820905151409) := hBridge9.trans hBridge8
  have hInt11 : (581012319726072762442646563067628818749410071739813612308917191162543552330428327221915878048961 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (873064511531820905151409 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (507261237115613868073248250065973271225405943880894135048440397823320527431771075025562783287545030217282134509220136049 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (552915389867018129833504243966148626264940431233058534672423277149467690009796133637997761 : Int) * (27268714790548252933041 : Int) * (507261237115613868073248250065973271225405943880894135048440397823320527431771075025562783287545030217282134509220136049 : Int) = (15077292069588510894407118115597426551114525806700167721528308128621352295033499969019019755657079064194840921201 : Int) * 581012319726072762442646563067628818749410071739813612308917191162543552330428327221915878048961 * 873064511531820905151409 := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082P07LogP4 * (q11EdgeS005G019082P07LogY ^ 2)) = N3.frac (15077292069588510894407118115597426551114525806700167721528308128621352295033499969019019755657079064194840921201) (507261237115613868073248250065973271225405943880894135048440397823320527431771075025562783287545030217282134509220136049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (507261237115613868073248250065973271225405943880894135048440397823320527431771075025562783287545030217282134509220136049 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (507261237115613868073248250065973271225405943880894135048440397823320527431771075025562783287545030217282134509220136049 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (15077292069588510894407118115597426551114525806700167721528308128621352295033499969019019755657079064194840921201 : Int) * 507261237115613868073248250065973271225405943880894135048440397823320527431771075025562783287545030217282134509220136049 = (15077292069588510894407118115597426551114525806700167721528308128621352295033499969019019755657079064194840921201 : Int) * 507261237115613868073248250065973271225405943880894135048440397823320527431771075025562783287545030217282134509220136049 := by decide +kernel
  have hBridge19 : (q11EdgeS005G019082P07LogP4 * (q11EdgeS005G019082P07LogY ^ 2)) = q11EdgeS005G019082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P07LogY ^ 2) 4 q11EdgeS005G019082P07LogP4 q11EdgeS005G019082P07LogP5 q11EdgeS005G019082P07LogP4_exact hBridge19
theorem q11EdgeS005G019082P07LogP6_exact : (q11EdgeS005G019082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G019082P07LogP6 := by
  have hBridge1 : q11EdgeS005G019082P07LogP6 = N3.frac (411138377259404105839863220215882759829939774845641652324542830833608820688007502426105358937754838258562934818790590322938858610302241) (442871784201370602465238269225158142572334070274011075348918396905978891980988964679010240501574198437978159167519739966167311340708815924043041) := by simp only [q11EdgeS005G019082P07LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082P07LogP5 = N3.frac (15077292069588510894407118115597426551114525806700167721528308128621352295033499969019019755657079064194840921201) (507261237115613868073248250065973271225405943880894135048440397823320527431771075025562783287545030217282134509220136049) := by simp only [q11EdgeS005G019082P07LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082P07LogY = N3.frac (-165132415929) (934379211847) := by simp only [q11EdgeS005G019082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (934379211847 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (934379211847 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (873064511531820905151409 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-165132415929 : Int) * (-165132415929 : Int) * (873064511531820905151409 : Int) = (27268714790548252933041 : Int) * 934379211847 * 934379211847 := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082P07LogY * q11EdgeS005G019082P07LogY) = N3.frac (27268714790548252933041) (873064511531820905151409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P07LogY ^ 2) = (q11EdgeS005G019082P07LogY * q11EdgeS005G019082P07LogY) := pow_two q11EdgeS005G019082P07LogY
  have hBridge10 : (q11EdgeS005G019082P07LogY ^ 2) = N3.frac (27268714790548252933041) (873064511531820905151409) := hBridge9.trans hBridge8
  have hInt11 : (507261237115613868073248250065973271225405943880894135048440397823320527431771075025562783287545030217282134509220136049 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (873064511531820905151409 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (442871784201370602465238269225158142572334070274011075348918396905978891980988964679010240501574198437978159167519739966167311340708815924043041 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (15077292069588510894407118115597426551114525806700167721528308128621352295033499969019019755657079064194840921201 : Int) * (27268714790548252933041 : Int) * (442871784201370602465238269225158142572334070274011075348918396905978891980988964679010240501574198437978159167519739966167311340708815924043041 : Int) = (411138377259404105839863220215882759829939774845641652324542830833608820688007502426105358937754838258562934818790590322938858610302241 : Int) * 507261237115613868073248250065973271225405943880894135048440397823320527431771075025562783287545030217282134509220136049 * 873064511531820905151409 := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082P07LogP5 * (q11EdgeS005G019082P07LogY ^ 2)) = N3.frac (411138377259404105839863220215882759829939774845641652324542830833608820688007502426105358937754838258562934818790590322938858610302241) (442871784201370602465238269225158142572334070274011075348918396905978891980988964679010240501574198437978159167519739966167311340708815924043041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (442871784201370602465238269225158142572334070274011075348918396905978891980988964679010240501574198437978159167519739966167311340708815924043041 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (442871784201370602465238269225158142572334070274011075348918396905978891980988964679010240501574198437978159167519739966167311340708815924043041 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (411138377259404105839863220215882759829939774845641652324542830833608820688007502426105358937754838258562934818790590322938858610302241 : Int) * 442871784201370602465238269225158142572334070274011075348918396905978891980988964679010240501574198437978159167519739966167311340708815924043041 = (411138377259404105839863220215882759829939774845641652324542830833608820688007502426105358937754838258562934818790590322938858610302241 : Int) * 442871784201370602465238269225158142572334070274011075348918396905978891980988964679010240501574198437978159167519739966167311340708815924043041 := by decide +kernel
  have hBridge19 : (q11EdgeS005G019082P07LogP5 * (q11EdgeS005G019082P07LogY ^ 2)) = q11EdgeS005G019082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P07LogY ^ 2) 5 q11EdgeS005G019082P07LogP5 q11EdgeS005G019082P07LogP6 q11EdgeS005G019082P07LogP5_exact hBridge19
def q11EdgeS005G019082P07LogPositive : QI := ⟨((369367345551 : Rat) / 1099511627776), ((184683673149 : Rat) / 549755813888)⟩
theorem q11EdgeS005G019082P07LogPositive_exact : logPos q11EdgeS005G019082P07LogArgument q11EdgeS005G019082P07LogK = q11EdgeS005G019082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G019082P07LogArgument q11EdgeS005G019082P07LogK q11EdgeS005G019082P07LogDown q11EdgeS005G019082P07LogUp q11EdgeS005G019082P07LogY q11EdgeS005G019082P07LogH0 q11EdgeS005G019082P07LogP6 q11EdgeS005G019082P07LogPositive
    q11EdgeS005G019082P07LogDown_exact q11EdgeS005G019082P07LogUp_exact q11EdgeS005G019082P07LogY_exact q11EdgeS005G019082P07LogH0_exact q11EdgeS005G019082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G019082P07LogDown = N3.frac (384623397959) (549755813888) := by simp only [q11EdgeS005G019082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G019082P07LogUp = N3.frac (769246795919) (1099511627776) := by simp only [q11EdgeS005G019082P07LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G019082P07LogY = N3.frac (-165132415929) (934379211847) := by simp only [q11EdgeS005G019082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G019082P07LogH0 = N3.frac (197367794453472636923660433719213467855065420776622608668649933019890995896863382888832543002973792601896112477252400133708) (195295576289511339208200576275399709421781288394144241993649553161978403061231863884841671565704836633653621786049752378865) := by simp only [q11EdgeS005G019082P07LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G019082P07LogP6 = N3.frac (411138377259404105839863220215882759829939774845641652324542830833608820688007502426105358937754838258562934818790590322938858610302241) (442871784201370602465238269225158142572334070274011075348918396905978891980988964679010240501574198437978159167519739966167311340708815924043041) := by simp only [q11EdgeS005G019082P07LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (384623397959 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G019082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (934379211847 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-165132415929 : Int) * 1 < (0 : Int) * 934379211847 := by decide +kernel
  have hBridge16 : q11EdgeS005G019082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G019082P07LogY) = N3.frac (165132415929) (934379211847) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-165132415929) (934379211847))
  have hInt18 : (934379211847 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (195295576289511339208200576275399709421781288394144241993649553161978403061231863884841671565704836633653621786049752378865 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (182480126650599265822127923499299187304416820344532705124059509462613106979589521057641144647945315728789163800446196087293392040413655 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-165132415929 : Int) * (197367794453472636923660433719213467855065420776622608668649933019890995896863382888832543002973792601896112477252400133708 : Int) * (182480126650599265822127923499299187304416820344532705124059509462613106979589521057641144647945315728789163800446196087293392040413655 : Int) = (-32591820724680222718898297762081694772581134553190642814536501682338630964682876529688677060397847003822891959641809889993004669034732 : Int) * 934379211847 * 195295576289511339208200576275399709421781288394144241993649553161978403061231863884841671565704836633653621786049752378865 := by decide +kernel
  have hBridge22 : (q11EdgeS005G019082P07LogY * q11EdgeS005G019082P07LogH0) = N3.frac (-32591820724680222718898297762081694772581134553190642814536501682338630964682876529688677060397847003822891959641809889993004669034732) (182480126650599265822127923499299187304416820344532705124059509462613106979589521057641144647945315728789163800446196087293392040413655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (182480126650599265822127923499299187304416820344532705124059509462613106979589521057641144647945315728789163800446196087293392040413655 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (182480126650599265822127923499299187304416820344532705124059509462613106979589521057641144647945315728789163800446196087293392040413655 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-32591820724680222718898297762081694772581134553190642814536501682338630964682876529688677060397847003822891959641809889993004669034732 : Int) * (182480126650599265822127923499299187304416820344532705124059509462613106979589521057641144647945315728789163800446196087293392040413655 : Int) = (-65183641449360445437796595524163389545162269106381285629073003364677261929365753059377354120795694007645783919283619779986009338069464 : Int) * 1 * 182480126650599265822127923499299187304416820344532705124059509462613106979589521057641144647945315728789163800446196087293392040413655 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G019082P07LogY * q11EdgeS005G019082P07LogH0)) = N3.frac (-65183641449360445437796595524163389545162269106381285629073003364677261929365753059377354120795694007645783919283619779986009338069464) (182480126650599265822127923499299187304416820344532705124059509462613106979589521057641144647945315728789163800446196087293392040413655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (934379211847 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (442871784201370602465238269225158142572334070274011075348918396905978891980988964679010240501574198437978159167519739966167311340708815924043041 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (413810188671351329868624889213665660640671965769815979911871302224927280451214817324378109863902817499268810875147012271401798815866568309431939667285106727 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (165132415929 : Int) * (411138377259404105839863220215882759829939774845641652324542830833608820688007502426105358937754838258562934818790590322938858610302241 : Int) * (413810188671351329868624889213665660640671965769815979911871302224927280451214817324378109863902817499268810875147012271401798815866568309431939667285106727 : Int) = (67892273517974033932238631149158473068138028206831109104543216435990577569935234832900106719685169572745136598319444005958982029672952585212796889 : Int) * 934379211847 * 442871784201370602465238269225158142572334070274011075348918396905978891980988964679010240501574198437978159167519739966167311340708815924043041 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G019082P07LogY) * q11EdgeS005G019082P07LogP6) = N3.frac (67892273517974033932238631149158473068138028206831109104543216435990577569935234832900106719685169572745136598319444005958982029672952585212796889) (413810188671351329868624889213665660640671965769815979911871302224927280451214817324378109863902817499268810875147012271401798815866568309431939667285106727) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (934379211847 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (934379211847 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (873064511531820905151409 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-165132415929 : Int) * (-165132415929 : Int) * (873064511531820905151409 : Int) = (27268714790548252933041 : Int) * 934379211847 * 934379211847 := by decide +kernel
  have hBridge37 : (q11EdgeS005G019082P07LogY * q11EdgeS005G019082P07LogY) = N3.frac (27268714790548252933041) (873064511531820905151409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G019082P07LogY ^ 2) = (q11EdgeS005G019082P07LogY * q11EdgeS005G019082P07LogY) := pow_two q11EdgeS005G019082P07LogY
  have hBridge39 : (q11EdgeS005G019082P07LogY ^ 2) = N3.frac (27268714790548252933041) (873064511531820905151409) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (873064511531820905151409 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (873064511531820905151409 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 873064511531820905151409 - (27268714790548252933041 : Int) * 1) * (873064511531820905151409 : Int) = (845795796741272652218368 : Int) * 1 * 873064511531820905151409 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G019082P07LogY ^ 2)) = N3.frac (845795796741272652218368) (873064511531820905151409) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (413810188671351329868624889213665660640671965769815979911871302224927280451214817324378109863902817499268810875147012271401798815866568309431939667285106727 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (873064511531820905151409 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (400885517168550512655781030991108177098486696084098146082928300806080219209184452829242303663861165644456007606525076569111123854746916018331388706348335104 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (845795796741272652218368 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (67892273517974033932238631149158473068138028206831109104543216435990577569935234832900106719685169572745136598319444005958982029672952585212796889 : Int) * 873064511531820905151409 * (400885517168550512655781030991108177098486696084098146082928300806080219209184452829242303663861165644456007606525076569111123854746916018331388706348335104 : Int) = (67892273517974033932238631149158473068138028206831109104543216435990577569935234832900106719685169572745136598319444005958982029672952585212796889 : Int) * 413810188671351329868624889213665660640671965769815979911871302224927280451214817324378109863902817499268810875147012271401798815866568309431939667285106727 * (845795796741272652218368 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G019082P07LogY) * q11EdgeS005G019082P07LogP6) / ((1 : Rat) - (q11EdgeS005G019082P07LogY ^ 2))) = N3.frac (67892273517974033932238631149158473068138028206831109104543216435990577569935234832900106719685169572745136598319444005958982029672952585212796889) (400885517168550512655781030991108177098486696084098146082928300806080219209184452829242303663861165644456007606525076569111123854746916018331388706348335104) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (400885517168550512655781030991108177098486696084098146082928300806080219209184452829242303663861165644456007606525076569111123854746916018331388706348335104 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (200442758584275256327890515495554088549243348042049073041464150403040109604592226414621151831930582822228003803262538284555561927373458009165694353174167552 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (67892273517974033932238631149158473068138028206831109104543216435990577569935234832900106719685169572745136598319444005958982029672952585212796889 : Int) * (200442758584275256327890515495554088549243348042049073041464150403040109604592226414621151831930582822228003803262538284555561927373458009165694353174167552 : Int) = (67892273517974033932238631149158473068138028206831109104543216435990577569935234832900106719685169572745136598319444005958982029672952585212796889 : Int) * 1 * 400885517168550512655781030991108177098486696084098146082928300806080219209184452829242303663861165644456007606525076569111123854746916018331388706348335104 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G019082P07LogY) * q11EdgeS005G019082P07LogP6) / ((1 : Rat) - (q11EdgeS005G019082P07LogY ^ 2)))) = N3.frac (67892273517974033932238631149158473068138028206831109104543216435990577569935234832900106719685169572745136598319444005958982029672952585212796889) (200442758584275256327890515495554088549243348042049073041464150403040109604592226414621151831930582822228003803262538284555561927373458009165694353174167552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G019082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G019082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G019082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G019082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((769246795919 : Int) * 549755813888 - (384623397959 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge71 : (q11EdgeS005G019082P07LogUp - q11EdgeS005G019082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (769246795918 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (384623397959 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 549755813888 * (769246795918 : Int) = (1 : Int) * 1099511627776 * (384623397959 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G019082P07LogUp - q11EdgeS005G019082P07LogDown) / q11EdgeS005G019082P07LogDown) = N3.frac (1) (769246795918) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (182480126650599265822127923499299187304416820344532705124059509462613106979589521057641144647945315728789163800446196087293392040413655 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (200442758584275256327890515495554088549243348042049073041464150403040109604592226414621151831930582822228003803262538284555561927373458009165694353174167552 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (77170462054945973686237848465788324091458688996188893120963697905170442197768007169629143455293274386557781464256077239553891342038781333528792325972054507520 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-65183641449360445437796595524163389545162269106381285629073003364677261929365753059377354120795694007645783919283619779986009338069464 : Int) * 200442758584275256327890515495554088549243348042049073041464150403040109604592226414621151831930582822228003803262538284555561927373458009165694353174167552 - (67892273517974033932238631149158473068138028206831109104543216435990577569935234832900106719685169572745136598319444005958982029672952585212796889 : Int) * 182480126650599265822127923499299187304416820344532705124059509462613106979589521057641144647945315728789163800446196087293392040413655) * (77170462054945973686237848465788324091458688996188893120963697905170442197768007169629143455293274386557781464256077239553891342038781333528792325972054507520 : Int) = (-27566025003218156513617154317432141214694658215668134958214017867545430889174899143031534047799430931331121489473128376904250419450161359532509258623967159641 : Int) * 182480126650599265822127923499299187304416820344532705124059509462613106979589521057641144647945315728789163800446196087293392040413655 * 200442758584275256327890515495554088549243348042049073041464150403040109604592226414621151831930582822228003803262538284555561927373458009165694353174167552 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G019082P07LogY * q11EdgeS005G019082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G019082P07LogY) * q11EdgeS005G019082P07LogP6) / ((1 : Rat) - (q11EdgeS005G019082P07LogY ^ 2))))) = N3.frac (-27566025003218156513617154317432141214694658215668134958214017867545430889174899143031534047799430931331121489473128376904250419450161359532509258623967159641) (77170462054945973686237848465788324091458688996188893120963697905170442197768007169629143455293274386557781464256077239553891342038781333528792325972054507520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G019082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (77170462054945973686237848465788324091458688996188893120963697905170442197768007169629143455293274386557781464256077239553891342038781333528792325972054507520 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (7359548764700505608199868055895645531793469333285226165863389769093555660034943310702242227105452955871370455194099163012875684932592519142989380452352000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-27566025003218156513617154317432141214694658215668134958214017867545430889174899143031534047799430931331121489473128376904250419450161359532509258623967159641 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 77170462054945973686237848465788324091458688996188893120963697905170442197768007169629143455293274386557781464256077239553891342038781333528792325972054507520) * (7359548764700505608199868055895645531793469333285226165863389769093555660034943310702242227105452955871370455194099163012875684932592519142989380452352000000000000000000000 : Int) = (2472349471347416730171432118115916656499690630031102950358155356425488393048875360619412294906046239842654006232492462835946113389500645733253038820799510621789358149383159 : Int) * 77170462054945973686237848465788324091458688996188893120963697905170442197768007169629143455293274386557781464256077239553891342038781333528792325972054507520 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G019082P07LogY * q11EdgeS005G019082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G019082P07LogY) * q11EdgeS005G019082P07LogP6) / ((1 : Rat) - (q11EdgeS005G019082P07LogY ^ 2))))) + ((q11EdgeS005G019082P07LogK : Rat) * L2.lo)) = N3.frac (2472349471347416730171432118115916656499690630031102950358155356425488393048875360619412294906046239842654006232492462835946113389500645733253038820799510621789358149383159) (7359548764700505608199868055895645531793469333285226165863389769093555660034943310702242227105452955871370455194099163012875684932592519142989380452352000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (182480126650599265822127923499299187304416820344532705124059509462613106979589521057641144647945315728789163800446196087293392040413655 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (200442758584275256327890515495554088549243348042049073041464150403040109604592226414621151831930582822228003803262538284555561927373458009165694353174167552 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (77170462054945973686237848465788324091458688996188893120963697905170442197768007169629143455293274386557781464256077239553891342038781333528792325972054507520 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-65183641449360445437796595524163389545162269106381285629073003364677261929365753059377354120795694007645783919283619779986009338069464 : Int) * 200442758584275256327890515495554088549243348042049073041464150403040109604592226414621151831930582822228003803262538284555561927373458009165694353174167552 + (67892273517974033932238631149158473068138028206831109104543216435990577569935234832900106719685169572745136598319444005958982029672952585212796889 : Int) * 182480126650599265822127923499299187304416820344532705124059509462613106979589521057641144647945315728789163800446196087293392040413655) * (77170462054945973686237848465788324091458688996188893120963697905170442197768007169629143455293274386557781464256077239553891342038781333528792325972054507520 : Int) = (-27566024950941105904777148189608395229842633953201853238954063857047154233462154414181403226466348757173540918459373196198278534861745196684335768010113555111 : Int) * 182480126650599265822127923499299187304416820344532705124059509462613106979589521057641144647945315728789163800446196087293392040413655 * 200442758584275256327890515495554088549243348042049073041464150403040109604592226414621151831930582822228003803262538284555561927373458009165694353174167552 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G019082P07LogY * q11EdgeS005G019082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G019082P07LogY) * q11EdgeS005G019082P07LogP6) / ((1 : Rat) - (q11EdgeS005G019082P07LogY ^ 2))))) = N3.frac (-27566024950941105904777148189608395229842633953201853238954063857047154233462154414181403226466348757173540918459373196198278534861745196684335768010113555111) (77170462054945973686237848465788324091458688996188893120963697905170442197768007169629143455293274386557781464256077239553891342038781333528792325972054507520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (77170462054945973686237848465788324091458688996188893120963697905170442197768007169629143455293274386557781464256077239553891342038781333528792325972054507520 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (769246795918 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (77170462054945973686237848465788324091458688996188893120963697905170442197768007169629143455293274386557781464256077239553891342038781333528792325972054507520 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-27566024950941105904777148189608395229842633953201853238954063857047154233462154414181403226466348757173540918459373196198278534861745196684335768010113555111 : Int) * 769246795918 + (1 : Int) * 77170462054945973686237848465788324091458688996188893120963697905170442197768007169629143455293274386557781464256077239553891342038781333528792325972054507520) * (77170462054945973686237848465788324091458688996188893120963697905170442197768007169629143455293274386557781464256077239553891342038781333528792325972054507520 : Int) = (-27566024950840786394231962670823416031819225327487696613068358203170642589826989508046582575913149135136173806183975581580409289114221576848113898117399714471 : Int) * 77170462054945973686237848465788324091458688996188893120963697905170442197768007169629143455293274386557781464256077239553891342038781333528792325972054507520 * 769246795918 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G019082P07LogY * q11EdgeS005G019082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G019082P07LogY) * q11EdgeS005G019082P07LogP6) / ((1 : Rat) - (q11EdgeS005G019082P07LogY ^ 2))))) + ((q11EdgeS005G019082P07LogUp - q11EdgeS005G019082P07LogDown) / q11EdgeS005G019082P07LogDown)) = N3.frac (-27566024950840786394231962670823416031819225327487696613068358203170642589826989508046582575913149135136173806183975581580409289114221576848113898117399714471) (77170462054945973686237848465788324091458688996188893120963697905170442197768007169629143455293274386557781464256077239553891342038781333528792325972054507520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G019082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (77170462054945973686237848465788324091458688996188893120963697905170442197768007169629143455293274386557781464256077239553891342038781333528792325972054507520 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (7359548764700505608199868055895645531793469333285226165863389769093555660034943310702242227105452955871370455194099163012875684932592519142989380452352000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-27566024950840786394231962670823416031819225327487696613068358203170642589826989508046582575913149135136173806183975581580409289114221576848113898117399714471 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 77170462054945973686237848465788324091458688996188893120963697905170442197768007169629143455293274386557781464256077239553891342038781333528792325972054507520) * (7359548764700505608199868055895645531793469333285226165863389769093555660034943310702242227105452955871370455194099163012875684932592519142989380452352000000000000000000000 : Int) = (2472349476342511994554973426391489543592440295925251459310975023609457622982506621766923006011779138875683259881674407655434535001305213063036407107753076839548375361866761 : Int) * 77170462054945973686237848465788324091458688996188893120963697905170442197768007169629143455293274386557781464256077239553891342038781333528792325972054507520 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G019082P07LogY * q11EdgeS005G019082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G019082P07LogY) * q11EdgeS005G019082P07LogP6) / ((1 : Rat) - (q11EdgeS005G019082P07LogY ^ 2))))) + ((q11EdgeS005G019082P07LogUp - q11EdgeS005G019082P07LogDown) / q11EdgeS005G019082P07LogDown)) + ((q11EdgeS005G019082P07LogK : Rat) * L2.hi)) = N3.frac (2472349476342511994554973426391489543592440295925251459310975023609457622982506621766923006011779138875683259881674407655434535001305213063036407107753076839548375361866761) (7359548764700505608199868055895645531793469333285226165863389769093555660034943310702242227105452955871370455194099163012875684932592519142989380452352000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (7359548764700505608199868055895645531793469333285226165863389769093555660034943310702242227105452955871370455194099163012875684932592519142989380452352000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (369367345551 : Int) * 7359548764700505608199868055895645531793469333285226165863389769093555660034943310702242227105452955871370455194099163012875684932592519142989380452352000000000000000000000 ≤ (2472349471347416730171432118115916656499690630031102950358155356425488393048875360619412294906046239842654006232492462835946113389500645733253038820799510621789358149383159 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (2472349471347416730171432118115916656499690630031102950358155356425488393048875360619412294906046239842654006232492462835946113389500645733253038820799510621789358149383159 : Int) * 1099511627776 < ((369367345551 : Int)+1) * 7359548764700505608199868055895645531793469333285226165863389769093555660034943310702242227105452955871370455194099163012875684932592519142989380452352000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G019082P07LogY * q11EdgeS005G019082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G019082P07LogY) * q11EdgeS005G019082P07LogP6) / ((1 : Rat) - (q11EdgeS005G019082P07LogY ^ 2))))) + ((q11EdgeS005G019082P07LogK : Rat) * L2.lo))) = N3.frac (369367345551) 1099511627776 := root129_rdn_cert (369367345551 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (7359548764700505608199868055895645531793469333285226165863389769093555660034943310702242227105452955871370455194099163012875684932592519142989380452352000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((369367346298 : Int)-1) * 7359548764700505608199868055895645531793469333285226165863389769093555660034943310702242227105452955871370455194099163012875684932592519142989380452352000000000000000000000 < (2472349476342511994554973426391489543592440295925251459310975023609457622982506621766923006011779138875683259881674407655434535001305213063036407107753076839548375361866761 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (2472349476342511994554973426391489543592440295925251459310975023609457622982506621766923006011779138875683259881674407655434535001305213063036407107753076839548375361866761 : Int) * 1099511627776 ≤ (369367346298 : Int) * 7359548764700505608199868055895645531793469333285226165863389769093555660034943310702242227105452955871370455194099163012875684932592519142989380452352000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G019082P07LogY * q11EdgeS005G019082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G019082P07LogY) * q11EdgeS005G019082P07LogP6) / ((1 : Rat) - (q11EdgeS005G019082P07LogY ^ 2))))) + ((q11EdgeS005G019082P07LogUp - q11EdgeS005G019082P07LogDown) / q11EdgeS005G019082P07LogDown)) + ((q11EdgeS005G019082P07LogK : Rat) * L2.hi))) = N3.frac (369367346298) 1099511627776 := root129_rup_cert (369367346298 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G019082P07LogPositive.lo = N3.frac (369367345551) (1099511627776) := by simp only [q11EdgeS005G019082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G019082P07LogPositive.hi = N3.frac (184683673149) (549755813888) := by simp only [q11EdgeS005G019082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (369367345551 : Int) * 1099511627776 = (369367345551 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G019082P07LogY * q11EdgeS005G019082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G019082P07LogY) * q11EdgeS005G019082P07LogP6) / ((1 : Rat) - (q11EdgeS005G019082P07LogY ^ 2))))) + ((q11EdgeS005G019082P07LogK : Rat) * L2.lo))) = q11EdgeS005G019082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (369367346298 : Int) * 549755813888 = (184683673149 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G019082P07LogY * q11EdgeS005G019082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G019082P07LogY) * q11EdgeS005G019082P07LogP6) / ((1 : Rat) - (q11EdgeS005G019082P07LogY ^ 2))))) + ((q11EdgeS005G019082P07LogUp - q11EdgeS005G019082P07LogDown) / q11EdgeS005G019082P07LogDown)) + ((q11EdgeS005G019082P07LogK : Rat) * L2.hi))) = q11EdgeS005G019082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G019082P07LogValue : QI := ⟨((369367345551 : Rat) / 1099511627776), ((184683673149 : Rat) / 549755813888)⟩
theorem q11EdgeS005G019082P07LogValue_exact : logI q11EdgeS005G019082P07LogArgument = q11EdgeS005G019082P07LogValue := by
  refine q11LogI082_exact q11EdgeS005G019082P07LogArgument q11EdgeS005G019082P07LogK q11EdgeS005G019082P07LogPositive q11EdgeS005G019082P07LogValue q11EdgeS005G019082P07LogK_exact q11EdgeS005G019082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G019082P07LogArgument = N3.frac (2468570822843739290956588875333530854969) (1764207753678701695521263177208844140625) := by simp only [q11EdgeS005G019082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1764207753678701695521263177208844140625 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1764207753678701695521263177208844140625 < (2468570822843739290956588875333530854969 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G019082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G019082P07LogPositive.lo = N3.frac (369367345551) (1099511627776) := by simp only [q11EdgeS005G019082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G019082P07LogPositive.hi = N3.frac (184683673149) (549755813888) := by simp only [q11EdgeS005G019082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G019082P07LogValue.lo = N3.frac (369367345551) (1099511627776) := by simp only [q11EdgeS005G019082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G019082P07LogValue.hi = N3.frac (184683673149) (549755813888) := by simp only [q11EdgeS005G019082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (369367345551 : Int) * 1099511627776 = (369367345551 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G019082P07LogPositive.lo = q11EdgeS005G019082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (184683673149 : Int) * 549755813888 = (184683673149 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G019082P07LogPositive.hi = q11EdgeS005G019082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G019082P07AtanMagnitude : Rat := ((28594756930846836437 : Rat) / 40631400405468750000)
def q11EdgeS005G019082P07AtanReduced : Rat := ((28594756930846836437 : Rat) / 40631400405468750000)
def q11EdgeS005G019082P07AtanRatio : Rat := ((-7515173493018904252 : Rat) / 248309872414415509311)
def q11EdgeS005G019082P07AtanDown : Rat := ((-33277052419 : Rat) / 1099511627776)
def q11EdgeS005G019082P07AtanUp : Rat := ((-16638526209 : Rat) / 549755813888)
def q11EdgeS005G019082P07AtanIndex : Nat := 3
theorem q11EdgeS005G019082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G019082P07AtanArgument = q11EdgeS005G019082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS005G019082P07AtanArgument = N3.frac (-28594756930846836437) (40631400405468750000) := by simp only [q11EdgeS005G019082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (40631400405468750000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-28594756930846836437 : Int) * 1 < (0 : Int) * 40631400405468750000 := by decide +kernel
  have hBridge6 : q11EdgeS005G019082P07AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G019082P07AtanArgument) = N3.frac (28594756930846836437) (40631400405468750000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-28594756930846836437) (40631400405468750000))
  have hBridge8 : q11EdgeS005G019082P07AtanMagnitude = N3.frac (28594756930846836437) (40631400405468750000) := by simp only [q11EdgeS005G019082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (40631400405468750000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (40631400405468750000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (28594756930846836437 : Int) * 40631400405468750000 = (28594756930846836437 : Int) * 40631400405468750000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G019082P07AtanArgument) = q11EdgeS005G019082P07AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G019082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS005G019082P07AtanMagnitude = q11EdgeS005G019082P07AtanReduced := by
  have hBridge1 : q11EdgeS005G019082P07AtanMagnitude = N3.frac (28594756930846836437) (40631400405468750000) := by simp only [q11EdgeS005G019082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (40631400405468750000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (28594756930846836437 : Int) * 1 ≤ (1 : Int) * 40631400405468750000 := by decide +kernel
  have hBridge6 : q11EdgeS005G019082P07AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G019082P07AtanReduced = N3.frac (28594756930846836437) (40631400405468750000) := by simp only [q11EdgeS005G019082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (40631400405468750000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (40631400405468750000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (28594756930846836437 : Int) * 40631400405468750000 = (28594756930846836437 : Int) * 40631400405468750000 := by decide +kernel
  have hBridge11 : q11EdgeS005G019082P07AtanMagnitude = q11EdgeS005G019082P07AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G019082P07AtanIndex_exact : atIdx q11EdgeS005G019082P07AtanReduced = q11EdgeS005G019082P07AtanIndex := by
  have hBridge1 : q11EdgeS005G019082P07AtanReduced = N3.frac (28594756930846836437) (40631400405468750000) := by simp only [q11EdgeS005G019082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (40631400405468750000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 40631400405468750000 ≤ (28594756930846836437 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G019082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (40631400405468750000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 40631400405468750000 ≤ (28594756930846836437 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G019082P07AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (40631400405468750000 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 40631400405468750000 ≤ (28594756930846836437 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G019082P07AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G019082P07AtanIndex]
theorem q11EdgeS005G019082P07AtanRatio_exact : (q11EdgeS005G019082P07AtanReduced - (q11EdgeS005G019082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS005G019082P07AtanReduced * ((q11EdgeS005G019082P07AtanIndex : Rat) / 4)) = q11EdgeS005G019082P07AtanRatio := by
  have hBridge1 : q11EdgeS005G019082P07AtanReduced = N3.frac (28594756930846836437) (40631400405468750000) := by simp only [q11EdgeS005G019082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G019082P07AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G019082P07AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G019082P07AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G019082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (40631400405468750000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (40631400405468750000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((28594756930846836437 : Int) * 4 - (3 : Int) * 40631400405468750000) * (40631400405468750000 : Int) = (-1878793373254726063 : Int) * 40631400405468750000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G019082P07AtanReduced - ((q11EdgeS005G019082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1878793373254726063) (40631400405468750000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (40631400405468750000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (54175200540625000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (28594756930846836437 : Int) * (3 : Int) * (54175200540625000000 : Int) = (28594756930846836437 : Int) * 40631400405468750000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G019082P07AtanReduced * ((q11EdgeS005G019082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (28594756930846836437) (54175200540625000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (54175200540625000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (54175200540625000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 54175200540625000000 + (28594756930846836437 : Int) * 1) * (54175200540625000000 : Int) = (82769957471471836437 : Int) * 1 * 54175200540625000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G019082P07AtanReduced * ((q11EdgeS005G019082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (82769957471471836437) (54175200540625000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (40631400405468750000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (54175200540625000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (248309872414415509311 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (82769957471471836437 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-1878793373254726063 : Int) * 54175200540625000000 * (248309872414415509311 : Int) = (-7515173493018904252 : Int) * 40631400405468750000 * (82769957471471836437 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G019082P07AtanReduced - ((q11EdgeS005G019082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G019082P07AtanReduced * ((q11EdgeS005G019082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-7515173493018904252) (248309872414415509311) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G019082P07AtanRatio = N3.frac (-7515173493018904252) (248309872414415509311) := by simp only [q11EdgeS005G019082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (248309872414415509311 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (248309872414415509311 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-7515173493018904252 : Int) * 248309872414415509311 = (-7515173493018904252 : Int) * 248309872414415509311 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G019082P07AtanReduced - ((q11EdgeS005G019082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G019082P07AtanReduced * ((q11EdgeS005G019082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G019082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G019082P07AtanDown_exact : rdn q11EdgeS005G019082P07AtanRatio = q11EdgeS005G019082P07AtanDown := by
  have hBridge1 : q11EdgeS005G019082P07AtanRatio = N3.frac (-7515173493018904252) (248309872414415509311) := by simp only [q11EdgeS005G019082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (248309872414415509311 : Nat) := by decide +kernel
  have hInt3 : (-33277052419 : Int) * 248309872414415509311 ≤ (-7515173493018904252 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-7515173493018904252 : Int) * 1099511627776 < ((-33277052419 : Int)+1) * 248309872414415509311 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G019082P07AtanRatio) = N3.frac (-33277052419) 1099511627776 := root129_rdn_cert (-33277052419 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G019082P07AtanDown = N3.frac (-33277052419) (1099511627776) := by simp only [q11EdgeS005G019082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-33277052419 : Int) * 1099511627776 = (-33277052419 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G019082P07AtanRatio) = q11EdgeS005G019082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G019082P07AtanUp_exact : rup q11EdgeS005G019082P07AtanRatio = q11EdgeS005G019082P07AtanUp := by
  have hBridge1 : q11EdgeS005G019082P07AtanRatio = N3.frac (-7515173493018904252) (248309872414415509311) := by simp only [q11EdgeS005G019082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (248309872414415509311 : Nat) := by decide +kernel
  have hInt3 : ((-33277052418 : Int)-1) * 248309872414415509311 < (-7515173493018904252 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-7515173493018904252 : Int) * 1099511627776 ≤ (-33277052418 : Int) * 248309872414415509311 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G019082P07AtanRatio) = N3.frac (-33277052418) 1099511627776 := root129_rup_cert (-33277052418 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G019082P07AtanUp = N3.frac (-16638526209) (549755813888) := by simp only [q11EdgeS005G019082P07AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-33277052418 : Int) * 549755813888 = (-16638526209 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G019082P07AtanRatio) = q11EdgeS005G019082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G019082P07AtanH0 : Rat := ((8944765393443035656537093817476892910757695233609962891051565137177228178885040644537875395508305466357512943151355825369613 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G019082P07AtanH1 : Rat := ((2465710030979247345149410931719385530271190331489156425361055646513271159387145039308822527969409307 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G019082P07AtanH2 : Rat := ((1223624472416949223258617045837391684170190169183693078247376244921661872893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G019082P07AtanH3 : Rat := ((144585658003776264480059593506127166019942649531375 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G019082P07AtanH4 : Rat := ((13288217755801649058003887 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G019082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G019082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G019082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G019082P07AtanP1 : Rat := ((1107362217696873751561 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G019082P07AtanP2 : Rat := ((1226251081182538414481025367088702349936721 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G019082P07AtanP3 : Rat := ((1357904116711484911646781072076973186292148363530136394224971481 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G019082P07AtanP4 : Rat := ((1503691714101344417196087093523132770429953268024666953273003398487510507992704231841 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G019082P07AtanP5 : Rat := ((1665131391259678202503826457374062978881823292553211308917290253212601849067491258905016425157518379653801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G019082P07AtanP6 : Rat := ((1843903590181998036500331491349456985400151543034422980265552003493161507736281986170648104063557672273525581430971195263333361 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G019082P07AtanH6_exact : hsum (-q11EdgeS005G019082P07AtanDown ^ 2) 6 0 = q11EdgeS005G019082P07AtanH6 := by
  have hBridge1 : q11EdgeS005G019082P07AtanDown = N3.frac (-33277052419) (1099511627776) := by simp only [q11EdgeS005G019082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-33277052419 : Int) * (-33277052419 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1107362217696873751561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G019082P07AtanDown * q11EdgeS005G019082P07AtanDown) = N3.frac (1107362217696873751561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P07AtanDown ^ 2) = (q11EdgeS005G019082P07AtanDown * q11EdgeS005G019082P07AtanDown) := pow_two q11EdgeS005G019082P07AtanDown
  have hBridge8 : (q11EdgeS005G019082P07AtanDown ^ 2) = N3.frac (1107362217696873751561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082P07AtanDown ^ 2)) = N3.frac (-1107362217696873751561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1107362217696873751561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082P07AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G019082P07AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G019082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G019082P07AtanH5_exact : hsum (-q11EdgeS005G019082P07AtanDown ^ 2) 5 1 = q11EdgeS005G019082P07AtanH5 := by
  have hBridge1 : q11EdgeS005G019082P07AtanDown = N3.frac (-33277052419) (1099511627776) := by simp only [q11EdgeS005G019082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-33277052419 : Int) * (-33277052419 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1107362217696873751561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G019082P07AtanDown * q11EdgeS005G019082P07AtanDown) = N3.frac (1107362217696873751561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P07AtanDown ^ 2) = (q11EdgeS005G019082P07AtanDown * q11EdgeS005G019082P07AtanDown) := pow_two q11EdgeS005G019082P07AtanDown
  have hBridge8 : (q11EdgeS005G019082P07AtanDown ^ 2) = N3.frac (1107362217696873751561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082P07AtanDown ^ 2)) = N3.frac (-1107362217696873751561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1107362217696873751561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082P07AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G019082P07AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G019082P07AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G019082P07AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-1107362217696873751561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G019082P07AtanDown ^ 2)) * q11EdgeS005G019082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G019082P07AtanDown ^ 2)) * q11EdgeS005G019082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G019082P07AtanDown ^ 2)) * q11EdgeS005G019082P07AtanH6)) = q11EdgeS005G019082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G019082P07AtanDown ^ 2) 5 0 q11EdgeS005G019082P07AtanH6 q11EdgeS005G019082P07AtanH5 q11EdgeS005G019082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6e5b4e9a3601012d : q11EdgeS005G019082P07AtanH4 = N3.frac (13288217755801649058003887) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G019082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P07AtanH4_exact : hsum (-q11EdgeS005G019082P07AtanDown ^ 2) 4 2 = q11EdgeS005G019082P07AtanH4 := by
  have hBridge1 : q11EdgeS005G019082P07AtanDown = N3.frac (-33277052419) (1099511627776) := by simp only [q11EdgeS005G019082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-33277052419 : Int) * (-33277052419 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1107362217696873751561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G019082P07AtanDown * q11EdgeS005G019082P07AtanDown) = N3.frac (1107362217696873751561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P07AtanDown ^ 2) = (q11EdgeS005G019082P07AtanDown * q11EdgeS005G019082P07AtanDown) := pow_two q11EdgeS005G019082P07AtanDown
  have hBridge8 : (q11EdgeS005G019082P07AtanDown ^ 2) = N3.frac (1107362217696873751561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082P07AtanDown ^ 2)) = N3.frac (-1107362217696873751561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1107362217696873751561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082P07AtanH4 = N3.frac (13288217755801649058003887) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6e5b4e9a3601012d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G019082P07AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G019082P07AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1107362217696873751561 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1107362217696873751561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G019082P07AtanDown ^ 2)) * q11EdgeS005G019082P07AtanH5) = N3.frac (-1107362217696873751561) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1107362217696873751561 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13288217755801649058003887 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G019082P07AtanDown ^ 2)) * q11EdgeS005G019082P07AtanH5)) = N3.frac (13288217755801649058003887) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13288217755801649058003887 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13288217755801649058003887 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G019082P07AtanDown ^ 2)) * q11EdgeS005G019082P07AtanH5)) = q11EdgeS005G019082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G019082P07AtanDown ^ 2) 4 1 q11EdgeS005G019082P07AtanH5 q11EdgeS005G019082P07AtanH4 q11EdgeS005G019082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_331b753ae32eb010 : q11EdgeS005G019082P07AtanH3 = N3.frac (144585658003776264480059593506127166019942649531375) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G019082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P07AtanH3_exact : hsum (-q11EdgeS005G019082P07AtanDown ^ 2) 3 3 = q11EdgeS005G019082P07AtanH3 := by
  have hBridge1 : q11EdgeS005G019082P07AtanDown = N3.frac (-33277052419) (1099511627776) := by simp only [q11EdgeS005G019082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-33277052419 : Int) * (-33277052419 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1107362217696873751561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G019082P07AtanDown * q11EdgeS005G019082P07AtanDown) = N3.frac (1107362217696873751561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P07AtanDown ^ 2) = (q11EdgeS005G019082P07AtanDown * q11EdgeS005G019082P07AtanDown) := pow_two q11EdgeS005G019082P07AtanDown
  have hBridge8 : (q11EdgeS005G019082P07AtanDown ^ 2) = N3.frac (1107362217696873751561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082P07AtanDown ^ 2)) = N3.frac (-1107362217696873751561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1107362217696873751561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082P07AtanH3 = N3.frac (144585658003776264480059593506127166019942649531375) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_331b753ae32eb010
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G019082P07AtanH4 = N3.frac (13288217755801649058003887) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6e5b4e9a3601012d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1107362217696873751561 : Int) * (13288217755801649058003887 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-14714870283303488872172133254978989427810317607 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G019082P07AtanDown ^ 2)) * q11EdgeS005G019082P07AtanH4) = N3.frac (-14714870283303488872172133254978989427810317607) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-14714870283303488872172133254978989427810317607 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144585658003776264480059593506127166019942649531375 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G019082P07AtanDown ^ 2)) * q11EdgeS005G019082P07AtanH4)) = N3.frac (144585658003776264480059593506127166019942649531375) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144585658003776264480059593506127166019942649531375 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144585658003776264480059593506127166019942649531375 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G019082P07AtanDown ^ 2)) * q11EdgeS005G019082P07AtanH4)) = q11EdgeS005G019082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G019082P07AtanDown ^ 2) 3 2 q11EdgeS005G019082P07AtanH4 q11EdgeS005G019082P07AtanH3 q11EdgeS005G019082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_428d7f8b7c1659ff : q11EdgeS005G019082P07AtanH2 = N3.frac (1223624472416949223258617045837391684170190169183693078247376244921661872893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G019082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P07AtanH2_exact : hsum (-q11EdgeS005G019082P07AtanDown ^ 2) 2 4 = q11EdgeS005G019082P07AtanH2 := by
  have hBridge1 : q11EdgeS005G019082P07AtanDown = N3.frac (-33277052419) (1099511627776) := by simp only [q11EdgeS005G019082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-33277052419 : Int) * (-33277052419 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1107362217696873751561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G019082P07AtanDown * q11EdgeS005G019082P07AtanDown) = N3.frac (1107362217696873751561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P07AtanDown ^ 2) = (q11EdgeS005G019082P07AtanDown * q11EdgeS005G019082P07AtanDown) := pow_two q11EdgeS005G019082P07AtanDown
  have hBridge8 : (q11EdgeS005G019082P07AtanDown ^ 2) = N3.frac (1107362217696873751561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082P07AtanDown ^ 2)) = N3.frac (-1107362217696873751561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1107362217696873751561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082P07AtanH2 = N3.frac (1223624472416949223258617045837391684170190169183693078247376244921661872893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_428d7f8b7c1659ff
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G019082P07AtanH3 = N3.frac (144585658003776264480059593506127166019942649531375) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_331b753ae32eb010
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1107362217696873751561 : Int) * (144585658003776264480059593506127166019942649531375 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-160108694894223428521624435490169459651234270222171946179370514824726375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G019082P07AtanDown ^ 2)) * q11EdgeS005G019082P07AtanH3) = N3.frac (-160108694894223428521624435490169459651234270222171946179370514824726375) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-160108694894223428521624435490169459651234270222171946179370514824726375 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223624472416949223258617045837391684170190169183693078247376244921661872893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G019082P07AtanDown ^ 2)) * q11EdgeS005G019082P07AtanH3)) = N3.frac (1223624472416949223258617045837391684170190169183693078247376244921661872893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223624472416949223258617045837391684170190169183693078247376244921661872893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223624472416949223258617045837391684170190169183693078247376244921661872893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G019082P07AtanDown ^ 2)) * q11EdgeS005G019082P07AtanH3)) = q11EdgeS005G019082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G019082P07AtanDown ^ 2) 2 3 q11EdgeS005G019082P07AtanH3 q11EdgeS005G019082P07AtanH2 q11EdgeS005G019082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_292dac5003389437 : q11EdgeS005G019082P07AtanH1 = N3.frac (2465710030979247345149410931719385530271190331489156425361055646513271159387145039308822527969409307) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G019082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P07AtanH1_exact : hsum (-q11EdgeS005G019082P07AtanDown ^ 2) 1 5 = q11EdgeS005G019082P07AtanH1 := by
  have hBridge1 : q11EdgeS005G019082P07AtanDown = N3.frac (-33277052419) (1099511627776) := by simp only [q11EdgeS005G019082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-33277052419 : Int) * (-33277052419 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1107362217696873751561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G019082P07AtanDown * q11EdgeS005G019082P07AtanDown) = N3.frac (1107362217696873751561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P07AtanDown ^ 2) = (q11EdgeS005G019082P07AtanDown * q11EdgeS005G019082P07AtanDown) := pow_two q11EdgeS005G019082P07AtanDown
  have hBridge8 : (q11EdgeS005G019082P07AtanDown ^ 2) = N3.frac (1107362217696873751561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082P07AtanDown ^ 2)) = N3.frac (-1107362217696873751561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1107362217696873751561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082P07AtanH1 = N3.frac (2465710030979247345149410931719385530271190331489156425361055646513271159387145039308822527969409307) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_292dac5003389437
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G019082P07AtanH2 = N3.frac (1223624472416949223258617045837391684170190169183693078247376244921661872893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_428d7f8b7c1659ff
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1107362217696873751561 : Int) * (1223624472416949223258617045837391684170190169183693078247376244921661872893 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-1354995509403800016839138906447162094933391832777523927777410521392623889494795967698682442335973 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G019082P07AtanDown ^ 2)) * q11EdgeS005G019082P07AtanH2) = N3.frac (-1354995509403800016839138906447162094933391832777523927777410521392623889494795967698682442335973) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-1354995509403800016839138906447162094933391832777523927777410521392623889494795967698682442335973 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2465710030979247345149410931719385530271190331489156425361055646513271159387145039308822527969409307 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G019082P07AtanDown ^ 2)) * q11EdgeS005G019082P07AtanH2)) = N3.frac (2465710030979247345149410931719385530271190331489156425361055646513271159387145039308822527969409307) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2465710030979247345149410931719385530271190331489156425361055646513271159387145039308822527969409307 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2465710030979247345149410931719385530271190331489156425361055646513271159387145039308822527969409307 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G019082P07AtanDown ^ 2)) * q11EdgeS005G019082P07AtanH2)) = q11EdgeS005G019082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G019082P07AtanDown ^ 2) 1 4 q11EdgeS005G019082P07AtanH2 q11EdgeS005G019082P07AtanH1 q11EdgeS005G019082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_72421961322cc466 : q11EdgeS005G019082P07AtanH0 = N3.frac (8944765393443035656537093817476892910757695233609962891051565137177228178885040644537875395508305466357512943151355825369613) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G019082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P07AtanH0_exact : hsum (-q11EdgeS005G019082P07AtanDown ^ 2) 0 6 = q11EdgeS005G019082P07AtanH0 := by
  have hBridge1 : q11EdgeS005G019082P07AtanDown = N3.frac (-33277052419) (1099511627776) := by simp only [q11EdgeS005G019082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-33277052419 : Int) * (-33277052419 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1107362217696873751561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G019082P07AtanDown * q11EdgeS005G019082P07AtanDown) = N3.frac (1107362217696873751561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P07AtanDown ^ 2) = (q11EdgeS005G019082P07AtanDown * q11EdgeS005G019082P07AtanDown) := pow_two q11EdgeS005G019082P07AtanDown
  have hBridge8 : (q11EdgeS005G019082P07AtanDown ^ 2) = N3.frac (1107362217696873751561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082P07AtanDown ^ 2)) = N3.frac (-1107362217696873751561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1107362217696873751561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082P07AtanH0 = N3.frac (8944765393443035656537093817476892910757695233609962891051565137177228178885040644537875395508305466357512943151355825369613) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_72421961322cc466
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G019082P07AtanH1 = N3.frac (2465710030979247345149410931719385530271190331489156425361055646513271159387145039308822527969409307) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_292dac5003389437
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1107362217696873751561 : Int) * (2465710030979247345149410931719385530271190331489156425361055646513271159387145039308822527969409307 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-2730434128102606620666113513543233794735338543296580906669533236115831403314094853845753607372119567891547734214239178227 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G019082P07AtanDown ^ 2)) * q11EdgeS005G019082P07AtanH1) = N3.frac (-2730434128102606620666113513543233794735338543296580906669533236115831403314094853845753607372119567891547734214239178227) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-2730434128102606620666113513543233794735338543296580906669533236115831403314094853845753607372119567891547734214239178227 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8944765393443035656537093817476892910757695233609962891051565137177228178885040644537875395508305466357512943151355825369613 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G019082P07AtanDown ^ 2)) * q11EdgeS005G019082P07AtanH1)) = N3.frac (8944765393443035656537093817476892910757695233609962891051565137177228178885040644537875395508305466357512943151355825369613) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8944765393443035656537093817476892910757695233609962891051565137177228178885040644537875395508305466357512943151355825369613 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8944765393443035656537093817476892910757695233609962891051565137177228178885040644537875395508305466357512943151355825369613 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G019082P07AtanDown ^ 2)) * q11EdgeS005G019082P07AtanH1)) = q11EdgeS005G019082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G019082P07AtanDown ^ 2) 0 5 q11EdgeS005G019082P07AtanH1 q11EdgeS005G019082P07AtanH0 q11EdgeS005G019082P07AtanH1_exact hBridge33
theorem q11EdgeS005G019082P07AtanP0_exact : (q11EdgeS005G019082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G019082P07AtanP0 := by
  have hBridge1 : q11EdgeS005G019082P07AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G019082P07AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G019082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_eacd83ae98f4c722 : q11EdgeS005G019082P07AtanP1 = N3.frac (1107362217696873751561) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G019082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P07AtanP1_exact : (q11EdgeS005G019082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G019082P07AtanP1 := by
  have hBridge1 : q11EdgeS005G019082P07AtanP1 = N3.frac (1107362217696873751561) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_eacd83ae98f4c722
  have hBridge2 : q11EdgeS005G019082P07AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G019082P07AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082P07AtanDown = N3.frac (-33277052419) (1099511627776) := by simp only [q11EdgeS005G019082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-33277052419 : Int) * (-33277052419 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1107362217696873751561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G019082P07AtanDown * q11EdgeS005G019082P07AtanDown) = N3.frac (1107362217696873751561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P07AtanDown ^ 2) = (q11EdgeS005G019082P07AtanDown * q11EdgeS005G019082P07AtanDown) := pow_two q11EdgeS005G019082P07AtanDown
  have hBridge10 : (q11EdgeS005G019082P07AtanDown ^ 2) = N3.frac (1107362217696873751561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1107362217696873751561 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1107362217696873751561 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G019082P07AtanP0 * (q11EdgeS005G019082P07AtanDown ^ 2)) = N3.frac (1107362217696873751561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1107362217696873751561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1107362217696873751561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G019082P07AtanP0 * (q11EdgeS005G019082P07AtanDown ^ 2)) = q11EdgeS005G019082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P07AtanDown ^ 2) 0 q11EdgeS005G019082P07AtanP0 q11EdgeS005G019082P07AtanP1 q11EdgeS005G019082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1724d865969908e4 : q11EdgeS005G019082P07AtanP2 = N3.frac (1226251081182538414481025367088702349936721) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G019082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P07AtanP2_exact : (q11EdgeS005G019082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G019082P07AtanP2 := by
  have hBridge1 : q11EdgeS005G019082P07AtanP2 = N3.frac (1226251081182538414481025367088702349936721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1724d865969908e4
  have hBridge2 : q11EdgeS005G019082P07AtanP1 = N3.frac (1107362217696873751561) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_eacd83ae98f4c722
  have hBridge3 : q11EdgeS005G019082P07AtanDown = N3.frac (-33277052419) (1099511627776) := by simp only [q11EdgeS005G019082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-33277052419 : Int) * (-33277052419 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1107362217696873751561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G019082P07AtanDown * q11EdgeS005G019082P07AtanDown) = N3.frac (1107362217696873751561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P07AtanDown ^ 2) = (q11EdgeS005G019082P07AtanDown * q11EdgeS005G019082P07AtanDown) := pow_two q11EdgeS005G019082P07AtanDown
  have hBridge10 : (q11EdgeS005G019082P07AtanDown ^ 2) = N3.frac (1107362217696873751561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1107362217696873751561 : Int) * (1107362217696873751561 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1226251081182538414481025367088702349936721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G019082P07AtanP1 * (q11EdgeS005G019082P07AtanDown ^ 2)) = N3.frac (1226251081182538414481025367088702349936721) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1226251081182538414481025367088702349936721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1226251081182538414481025367088702349936721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G019082P07AtanP1 * (q11EdgeS005G019082P07AtanDown ^ 2)) = q11EdgeS005G019082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P07AtanDown ^ 2) 1 q11EdgeS005G019082P07AtanP1 q11EdgeS005G019082P07AtanP2 q11EdgeS005G019082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_63031584b83641e9 : q11EdgeS005G019082P07AtanP3 = N3.frac (1357904116711484911646781072076973186292148363530136394224971481) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G019082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P07AtanP3_exact : (q11EdgeS005G019082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G019082P07AtanP3 := by
  have hBridge1 : q11EdgeS005G019082P07AtanP3 = N3.frac (1357904116711484911646781072076973186292148363530136394224971481) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_63031584b83641e9
  have hBridge2 : q11EdgeS005G019082P07AtanP2 = N3.frac (1226251081182538414481025367088702349936721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1724d865969908e4
  have hBridge3 : q11EdgeS005G019082P07AtanDown = N3.frac (-33277052419) (1099511627776) := by simp only [q11EdgeS005G019082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-33277052419 : Int) * (-33277052419 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1107362217696873751561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G019082P07AtanDown * q11EdgeS005G019082P07AtanDown) = N3.frac (1107362217696873751561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P07AtanDown ^ 2) = (q11EdgeS005G019082P07AtanDown * q11EdgeS005G019082P07AtanDown) := pow_two q11EdgeS005G019082P07AtanDown
  have hBridge10 : (q11EdgeS005G019082P07AtanDown ^ 2) = N3.frac (1107362217696873751561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1226251081182538414481025367088702349936721 : Int) * (1107362217696873751561 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1357904116711484911646781072076973186292148363530136394224971481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G019082P07AtanP2 * (q11EdgeS005G019082P07AtanDown ^ 2)) = N3.frac (1357904116711484911646781072076973186292148363530136394224971481) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1357904116711484911646781072076973186292148363530136394224971481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1357904116711484911646781072076973186292148363530136394224971481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G019082P07AtanP2 * (q11EdgeS005G019082P07AtanDown ^ 2)) = q11EdgeS005G019082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P07AtanDown ^ 2) 2 q11EdgeS005G019082P07AtanP2 q11EdgeS005G019082P07AtanP3 q11EdgeS005G019082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ee35905ae01e21cc : q11EdgeS005G019082P07AtanP4 = N3.frac (1503691714101344417196087093523132770429953268024666953273003398487510507992704231841) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G019082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P07AtanP4_exact : (q11EdgeS005G019082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G019082P07AtanP4 := by
  have hBridge1 : q11EdgeS005G019082P07AtanP4 = N3.frac (1503691714101344417196087093523132770429953268024666953273003398487510507992704231841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ee35905ae01e21cc
  have hBridge2 : q11EdgeS005G019082P07AtanP3 = N3.frac (1357904116711484911646781072076973186292148363530136394224971481) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_63031584b83641e9
  have hBridge3 : q11EdgeS005G019082P07AtanDown = N3.frac (-33277052419) (1099511627776) := by simp only [q11EdgeS005G019082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-33277052419 : Int) * (-33277052419 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1107362217696873751561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G019082P07AtanDown * q11EdgeS005G019082P07AtanDown) = N3.frac (1107362217696873751561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P07AtanDown ^ 2) = (q11EdgeS005G019082P07AtanDown * q11EdgeS005G019082P07AtanDown) := pow_two q11EdgeS005G019082P07AtanDown
  have hBridge10 : (q11EdgeS005G019082P07AtanDown ^ 2) = N3.frac (1107362217696873751561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1357904116711484911646781072076973186292148363530136394224971481 : Int) * (1107362217696873751561 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1503691714101344417196087093523132770429953268024666953273003398487510507992704231841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G019082P07AtanP3 * (q11EdgeS005G019082P07AtanDown ^ 2)) = N3.frac (1503691714101344417196087093523132770429953268024666953273003398487510507992704231841) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1503691714101344417196087093523132770429953268024666953273003398487510507992704231841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1503691714101344417196087093523132770429953268024666953273003398487510507992704231841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G019082P07AtanP3 * (q11EdgeS005G019082P07AtanDown ^ 2)) = q11EdgeS005G019082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P07AtanDown ^ 2) 3 q11EdgeS005G019082P07AtanP3 q11EdgeS005G019082P07AtanP4 q11EdgeS005G019082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5dd604ebbd093d71 : q11EdgeS005G019082P07AtanP5 = N3.frac (1665131391259678202503826457374062978881823292553211308917290253212601849067491258905016425157518379653801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G019082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P07AtanP5_exact : (q11EdgeS005G019082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G019082P07AtanP5 := by
  have hBridge1 : q11EdgeS005G019082P07AtanP5 = N3.frac (1665131391259678202503826457374062978881823292553211308917290253212601849067491258905016425157518379653801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5dd604ebbd093d71
  have hBridge2 : q11EdgeS005G019082P07AtanP4 = N3.frac (1503691714101344417196087093523132770429953268024666953273003398487510507992704231841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ee35905ae01e21cc
  have hBridge3 : q11EdgeS005G019082P07AtanDown = N3.frac (-33277052419) (1099511627776) := by simp only [q11EdgeS005G019082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-33277052419 : Int) * (-33277052419 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1107362217696873751561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G019082P07AtanDown * q11EdgeS005G019082P07AtanDown) = N3.frac (1107362217696873751561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P07AtanDown ^ 2) = (q11EdgeS005G019082P07AtanDown * q11EdgeS005G019082P07AtanDown) := pow_two q11EdgeS005G019082P07AtanDown
  have hBridge10 : (q11EdgeS005G019082P07AtanDown ^ 2) = N3.frac (1107362217696873751561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1503691714101344417196087093523132770429953268024666953273003398487510507992704231841 : Int) * (1107362217696873751561 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1665131391259678202503826457374062978881823292553211308917290253212601849067491258905016425157518379653801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G019082P07AtanP4 * (q11EdgeS005G019082P07AtanDown ^ 2)) = N3.frac (1665131391259678202503826457374062978881823292553211308917290253212601849067491258905016425157518379653801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1665131391259678202503826457374062978881823292553211308917290253212601849067491258905016425157518379653801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1665131391259678202503826457374062978881823292553211308917290253212601849067491258905016425157518379653801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G019082P07AtanP4 * (q11EdgeS005G019082P07AtanDown ^ 2)) = q11EdgeS005G019082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P07AtanDown ^ 2) 4 q11EdgeS005G019082P07AtanP4 q11EdgeS005G019082P07AtanP5 q11EdgeS005G019082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e590c4fe9dc57247 : q11EdgeS005G019082P07AtanP6 = N3.frac (1843903590181998036500331491349456985400151543034422980265552003493161507736281986170648104063557672273525581430971195263333361) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G019082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P07AtanP6_exact : (q11EdgeS005G019082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G019082P07AtanP6 := by
  have hBridge1 : q11EdgeS005G019082P07AtanP6 = N3.frac (1843903590181998036500331491349456985400151543034422980265552003493161507736281986170648104063557672273525581430971195263333361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e590c4fe9dc57247
  have hBridge2 : q11EdgeS005G019082P07AtanP5 = N3.frac (1665131391259678202503826457374062978881823292553211308917290253212601849067491258905016425157518379653801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5dd604ebbd093d71
  have hBridge3 : q11EdgeS005G019082P07AtanDown = N3.frac (-33277052419) (1099511627776) := by simp only [q11EdgeS005G019082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-33277052419 : Int) * (-33277052419 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1107362217696873751561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G019082P07AtanDown * q11EdgeS005G019082P07AtanDown) = N3.frac (1107362217696873751561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P07AtanDown ^ 2) = (q11EdgeS005G019082P07AtanDown * q11EdgeS005G019082P07AtanDown) := pow_two q11EdgeS005G019082P07AtanDown
  have hBridge10 : (q11EdgeS005G019082P07AtanDown ^ 2) = N3.frac (1107362217696873751561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1665131391259678202503826457374062978881823292553211308917290253212601849067491258905016425157518379653801 : Int) * (1107362217696873751561 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1843903590181998036500331491349456985400151543034422980265552003493161507736281986170648104063557672273525581430971195263333361 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G019082P07AtanP5 * (q11EdgeS005G019082P07AtanDown ^ 2)) = N3.frac (1843903590181998036500331491349456985400151543034422980265552003493161507736281986170648104063557672273525581430971195263333361) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1843903590181998036500331491349456985400151543034422980265552003493161507736281986170648104063557672273525581430971195263333361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1843903590181998036500331491349456985400151543034422980265552003493161507736281986170648104063557672273525581430971195263333361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G019082P07AtanP5 * (q11EdgeS005G019082P07AtanDown ^ 2)) = q11EdgeS005G019082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P07AtanDown ^ 2) 5 q11EdgeS005G019082P07AtanP5 q11EdgeS005G019082P07AtanP6 q11EdgeS005G019082P07AtanP5_exact hBridge19
def q11EdgeS005G019082P07AtanSeries : QI := ⟨((-359843330895499441231437196385723278463682982834790813930923715160995688678503806969882560557664458550119232480419602091465891952910114878043328505005278756567 : Rat) / (3465 * 2 ^ 520)), ((-359843330884682582471882855793781760069627978354972658805674077440535280667132294851620382088197969080233078649257493260870307666349229276210040032934955581737 : Rat) / (3465 * 2 ^ 520))⟩
def q11EdgeS005G019082P07AtanShifted : QI := ⟨((695560829032698914410347304481053711608297187340324129047490936199936392837729689205412317159435938196134269894623956942884872407843075538054814540542865645039813042698354393 : Rat) / (330448150634765625 * 2 ^ 520)), ((695560829033730490449799628636681706119449564241400128200072049479084369201211918444046534615748397052734887151609438095142195686846850771169305270473727333676143123113541927 : Rat) / (330448150634765625 * 2 ^ 520))⟩
def q11EdgeS005G019082P07AtanPositive : QI := ⟨((695560829032698914410347304481053711608297187340324129047490936199936392837729689205412317159435938196134269894623956942884872407843075538054814540542865645039813042698354393 : Rat) / (330448150634765625 * 2 ^ 520)), ((695560829033730490449799628636681706119449564241400128200072049479084369201211918444046534615748397052734887151609438095142195686846850771169305270473727333676143123113541927 : Rat) / (330448150634765625 * 2 ^ 520))⟩
def q11EdgeS005G019082P07AtanValue : QI := ⟨((-674270054073 : Rat) / 1099511627776), ((-674270054071 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_995b1d75a0e5b88c : q11EdgeS005G019082P07AtanSeries.lo = N3.frac (-359843330895499441231437196385723278463682982834790813930923715160995688678503806969882560557664458550119232480419602091465891952910114878043328505005278756567) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G019082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7216ec4e20f5f3a0 : q11EdgeS005G019082P07AtanSeries.hi = N3.frac (-359843330884682582471882855793781760069627978354972658805674077440535280667132294851620382088197969080233078649257493260870307666349229276210040032934955581737) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G019082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P07AtanSeries_exact : atser q11EdgeS005G019082P07AtanRatio = q11EdgeS005G019082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G019082P07AtanRatio q11EdgeS005G019082P07AtanDown q11EdgeS005G019082P07AtanUp q11EdgeS005G019082P07AtanH0 q11EdgeS005G019082P07AtanP6 q11EdgeS005G019082P07AtanSeries
    q11EdgeS005G019082P07AtanDown_exact q11EdgeS005G019082P07AtanUp_exact q11EdgeS005G019082P07AtanH0_exact q11EdgeS005G019082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G019082P07AtanDown = N3.frac (-33277052419) (1099511627776) := by simp only [q11EdgeS005G019082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G019082P07AtanUp = N3.frac (-16638526209) (549755813888) := by simp only [q11EdgeS005G019082P07AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G019082P07AtanH0 = N3.frac (8944765393443035656537093817476892910757695233609962891051565137177228178885040644537875395508305466357512943151355825369613) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_72421961322cc466
  have hBridge7 : q11EdgeS005G019082P07AtanP6 = N3.frac (1843903590181998036500331491349456985400151543034422980265552003493161507736281986170648104063557672273525581430971195263333361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e590c4fe9dc57247
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-33277052419 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G019082P07AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-33277052419 : Int) * (8944765393443035656537093817476892910757695233609962891051565137177228178885040644537875395508305466357512943151355825369613 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-297655426873261056433070950982099383712533313296465185726167719101839547801881406503232425567220238153843199203718634851745621850743847 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G019082P07AtanDown * q11EdgeS005G019082P07AtanH0) = N3.frac (-297655426873261056433070950982099383712533313296465185726167719101839547801881406503232425567220238153843199203718634851745621850743847) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G019082P07AtanDown) = N3.frac (33277052419) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-33277052419) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (33277052419 : Int) * (1843903590181998036500331491349456985400151543034422980265552003493161507736281986170648104063557672273525581430971195263333361 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (61359676426068642410776606348512325150346560588100227835714976560212406600973329681966090038125975567875733679215881494857028762668450259 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G019082P07AtanDown) * q11EdgeS005G019082P07AtanP6) = N3.frac (61359676426068642410776606348512325150346560588100227835714976560212406600973329681966090038125975567875733679215881494857028762668450259) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (61359676426068642410776606348512325150346560588100227835714976560212406600973329681966090038125975567875733679215881494857028762668450259 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (4719975109697587877752046642193255780795889276007709833516536658477877430844102283228160772163536582144287206093529345758232981743726943 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G019082P07AtanDown) * q11EdgeS005G019082P07AtanP6) / (13 : Rat)) = N3.frac (4719975109697587877752046642193255780795889276007709833516536658477877430844102283228160772163536582144287206093529345758232981743726943) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt33 : ((-297655426873261056433070950982099383712533313296465185726167719101839547801881406503232425567220238153843199203718634851745621850743847 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (4719975109697587877752046642193255780795889276007709833516536658477877430844102283228160772163536582144287206093529345758232981743726943 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (-359843330895499441231437196385723278463682982834790813930923715160995688678503806969882560557664458550119232480419602091465891952910114878043328505005278756567 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G019082P07AtanDown * q11EdgeS005G019082P07AtanH0) - (((-q11EdgeS005G019082P07AtanDown) * q11EdgeS005G019082P07AtanP6) / (13 : Rat))) = N3.frac (-359843330895499441231437196385723278463682982834790813930923715160995688678503806969882560557664458550119232480419602091465891952910114878043328505005278756567) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt37 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt38 : ((-297655426873261056433070950982099383712533313296465185726167719101839547801881406503232425567220238153843199203718634851745621850743847 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (4719975109697587877752046642193255780795889276007709833516536658477877430844102283228160772163536582144287206093529345758232981743726943 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (-359843330895499441198727768875518994470861299604391551370008202478262259532234207926630869961914829727348078329326293577205981614681956511938773941521251041577 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G019082P07AtanDown * q11EdgeS005G019082P07AtanH0) + (((-q11EdgeS005G019082P07AtanDown) * q11EdgeS005G019082P07AtanP6) / (13 : Rat))) = N3.frac (-359843330895499441198727768875518994470861299604391551370008202478262259532234207926630869961914829727348078329326293577205981614681956511938773941521251041577) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-16638526209 : Int) * 1099511627776 - (-33277052419 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G019082P07AtanUp - q11EdgeS005G019082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt48 : ((-359843330895499441198727768875518994470861299604391551370008202478262259532234207926630869961914829727348078329326293577205981614681956511938773941521251041577 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 520 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (-359843330884682582471882855793781760069627978354972658805674077440535280667132294851620382088197969080233078649257493260870307666349229276210040032934955581737 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G019082P07AtanDown * q11EdgeS005G019082P07AtanH0) + (((-q11EdgeS005G019082P07AtanDown) * q11EdgeS005G019082P07AtanP6) / (13 : Rat))) + (q11EdgeS005G019082P07AtanUp - q11EdgeS005G019082P07AtanDown)) = N3.frac (-359843330884682582471882855793781760069627978354972658805674077440535280667132294851620382088197969080233078649257493260870307666349229276210040032934955581737) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G019082P07AtanSeries.lo = N3.frac (-359843330895499441231437196385723278463682982834790813930923715160995688678503806969882560557664458550119232480419602091465891952910114878043328505005278756567) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_995b1d75a0e5b88c
  have hBridge53 : q11EdgeS005G019082P07AtanSeries.hi = N3.frac (-359843330884682582471882855793781760069627978354972658805674077440535280667132294851620382088197969080233078649257493260870307666349229276210040032934955581737) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7216ec4e20f5f3a0
  have hInt54 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt56 : (-359843330895499441231437196385723278463682982834790813930923715160995688678503806969882560557664458550119232480419602091465891952910114878043328505005278756567 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (-359843330895499441231437196385723278463682982834790813930923715160995688678503806969882560557664458550119232480419602091465891952910114878043328505005278756567 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G019082P07AtanDown * q11EdgeS005G019082P07AtanH0) - (((-q11EdgeS005G019082P07AtanDown) * q11EdgeS005G019082P07AtanP6) / (13 : Rat))) = q11EdgeS005G019082P07AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt60 : (-359843330884682582471882855793781760069627978354972658805674077440535280667132294851620382088197969080233078649257493260870307666349229276210040032934955581737 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (-359843330884682582471882855793781760069627978354972658805674077440535280667132294851620382088197969080233078649257493260870307666349229276210040032934955581737 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G019082P07AtanDown * q11EdgeS005G019082P07AtanH0) + (((-q11EdgeS005G019082P07AtanDown) * q11EdgeS005G019082P07AtanP6) / (13 : Rat))) + (q11EdgeS005G019082P07AtanUp - q11EdgeS005G019082P07AtanDown)) = q11EdgeS005G019082P07AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_27ae999e3c4ec99a : q11EdgeS005G019082P07AtanShifted.lo = N3.frac (695560829032698914410347304481053711608297187340324129047490936199936392837729689205412317159435938196134269894623956942884872407843075538054814540542865645039813042698354393) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G019082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1557b47108331582 : q11EdgeS005G019082P07AtanShifted.hi = N3.frac (695560829033730490449799628636681706119449564241400128200072049479084369201211918444046534615748397052734887151609438095142195686846850771169305270473727333676143123113541927) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G019082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P07AtanShifted_exact : atanS q11EdgeS005G019082P07AtanReduced = q11EdgeS005G019082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G019082P07AtanReduced q11EdgeS005G019082P07AtanRatio q11EdgeS005G019082P07AtanIndex q11EdgeS005G019082P07AtanSeries q11EdgeS005G019082P07AtanShifted
    q11EdgeS005G019082P07AtanIndex_exact q11EdgeS005G019082P07AtanRatio_exact q11EdgeS005G019082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G019082P07AtanSeries.lo = N3.frac (-359843330895499441231437196385723278463682982834790813930923715160995688678503806969882560557664458550119232480419602091465891952910114878043328505005278756567) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_995b1d75a0e5b88c
  have hBridge9 : q11EdgeS005G019082P07AtanSeries.hi = N3.frac (-359843330884682582471882855793781760069627978354972658805674077440535280667132294851620382088197969080233078649257493260870307666349229276210040032934955581737) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7216ec4e20f5f3a0
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt12 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt13 : ((643501108793284386802 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (-359843330895499441231437196385723278463682982834790813930923715160995688678503806969882560557664458550119232480419602091465891952910114878043328505005278756567 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (695560829032698914410347304481053711608297187340324129047490936199936392837729689205412317159435938196134269894623956942884872407843075538054814540542865645039813042698354393 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G019082P07AtanSeries.lo) = N3.frac (695560829032698914410347304481053711608297187340324129047490936199936392837729689205412317159435938196134269894623956942884872407843075538054814540542865645039813042698354393) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt17 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt18 : ((643501108793284386803 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (-359843330884682582471882855793781760069627978354972658805674077440535280667132294851620382088197969080233078649257493260870307666349229276210040032934955581737 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (695560829033730490449799628636681706119449564241400128200072049479084369201211918444046534615748397052734887151609438095142195686846850771169305270473727333676143123113541927 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G019082P07AtanSeries.hi) = N3.frac (695560829033730490449799628636681706119449564241400128200072049479084369201211918444046534615748397052734887151609438095142195686846850771169305270473727333676143123113541927) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G019082P07AtanShifted.lo = N3.frac (695560829032698914410347304481053711608297187340324129047490936199936392837729689205412317159435938196134269894623956942884872407843075538054814540542865645039813042698354393) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_27ae999e3c4ec99a
  have hBridge21 : q11EdgeS005G019082P07AtanShifted.hi = N3.frac (695560829033730490449799628636681706119449564241400128200072049479084369201211918444046534615748397052734887151609438095142195686846850771169305270473727333676143123113541927) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1557b47108331582
  have hInt22 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt23 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt24 : (695560829032698914410347304481053711608297187340324129047490936199936392837729689205412317159435938196134269894623956942884872407843075538054814540542865645039813042698354393 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (695560829032698914410347304481053711608297187340324129047490936199936392837729689205412317159435938196134269894623956942884872407843075538054814540542865645039813042698354393 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G019082P07AtanSeries.lo) = q11EdgeS005G019082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt27 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt28 : (695560829033730490449799628636681706119449564241400128200072049479084369201211918444046534615748397052734887151609438095142195686846850771169305270473727333676143123113541927 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (695560829033730490449799628636681706119449564241400128200072049479084369201211918444046534615748397052734887151609438095142195686846850771169305270473727333676143123113541927 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G019082P07AtanSeries.hi) = q11EdgeS005G019082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G019082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_77ce0e539a30c700 : q11EdgeS005G019082P07AtanPositive.lo = N3.frac (695560829032698914410347304481053711608297187340324129047490936199936392837729689205412317159435938196134269894623956942884872407843075538054814540542865645039813042698354393) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G019082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6e74564558e49ca2 : q11EdgeS005G019082P07AtanPositive.hi = N3.frac (695560829033730490449799628636681706119449564241400128200072049479084369201211918444046534615748397052734887151609438095142195686846850771169305270473727333676143123113541927) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G019082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P07AtanPositive_exact : atanP q11EdgeS005G019082P07AtanMagnitude = q11EdgeS005G019082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G019082P07AtanMagnitude q11EdgeS005G019082P07AtanReduced q11EdgeS005G019082P07AtanShifted q11EdgeS005G019082P07AtanPositive
    q11EdgeS005G019082P07AtanReduced_exact q11EdgeS005G019082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G019082P07AtanMagnitude = N3.frac (28594756930846836437) (40631400405468750000) := by simp only [q11EdgeS005G019082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (40631400405468750000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (28594756930846836437 : Int) * 1 ≤ (1 : Int) * 40631400405468750000 := by decide +kernel
  have hBridge8 : q11EdgeS005G019082P07AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G019082P07AtanShifted.lo = N3.frac (695560829032698914410347304481053711608297187340324129047490936199936392837729689205412317159435938196134269894623956942884872407843075538054814540542865645039813042698354393) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_27ae999e3c4ec99a
  have hBridge10 : q11EdgeS005G019082P07AtanShifted.hi = N3.frac (695560829033730490449799628636681706119449564241400128200072049479084369201211918444046534615748397052734887151609438095142195686846850771169305270473727333676143123113541927) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1557b47108331582
  have hBridge11 : q11EdgeS005G019082P07AtanPositive.lo = N3.frac (695560829032698914410347304481053711608297187340324129047490936199936392837729689205412317159435938196134269894623956942884872407843075538054814540542865645039813042698354393) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_77ce0e539a30c700
  have hBridge12 : q11EdgeS005G019082P07AtanPositive.hi = N3.frac (695560829033730490449799628636681706119449564241400128200072049479084369201211918444046534615748397052734887151609438095142195686846850771169305270473727333676143123113541927) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6e74564558e49ca2
  have hInt13 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt14 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt15 : (695560829032698914410347304481053711608297187340324129047490936199936392837729689205412317159435938196134269894623956942884872407843075538054814540542865645039813042698354393 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (695560829032698914410347304481053711608297187340324129047490936199936392837729689205412317159435938196134269894623956942884872407843075538054814540542865645039813042698354393 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G019082P07AtanShifted.lo = q11EdgeS005G019082P07AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt18 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt19 : (695560829033730490449799628636681706119449564241400128200072049479084369201211918444046534615748397052734887151609438095142195686846850771169305270473727333676143123113541927 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (695560829033730490449799628636681706119449564241400128200072049479084369201211918444046534615748397052734887151609438095142195686846850771169305270473727333676143123113541927 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G019082P07AtanShifted.hi = q11EdgeS005G019082P07AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G019082P07AtanValue_exact : atanI q11EdgeS005G019082P07AtanArgument = q11EdgeS005G019082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G019082P07AtanArgument q11EdgeS005G019082P07AtanMagnitude q11EdgeS005G019082P07AtanPositive q11EdgeS005G019082P07AtanValue
    q11EdgeS005G019082P07AtanMagnitude_exact q11EdgeS005G019082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G019082P07AtanArgument = N3.frac (-28594756930846836437) (40631400405468750000) := by simp only [q11EdgeS005G019082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (40631400405468750000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-28594756930846836437 : Int) * 1 < (0 : Int) * 40631400405468750000 := by decide +kernel
  have hBridge8 : q11EdgeS005G019082P07AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G019082P07AtanPositive.lo = N3.frac (695560829032698914410347304481053711608297187340324129047490936199936392837729689205412317159435938196134269894623956942884872407843075538054814540542865645039813042698354393) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_77ce0e539a30c700
  have hBridge10 : q11EdgeS005G019082P07AtanPositive.hi = N3.frac (695560829033730490449799628636681706119449564241400128200072049479084369201211918444046534615748397052734887151609438095142195686846850771169305270473727333676143123113541927) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6e74564558e49ca2
  have hBridge11 : (-q11EdgeS005G019082P07AtanPositive.hi) = N3.frac (-695560829033730490449799628636681706119449564241400128200072049479084369201211918444046534615748397052734887151609438095142195686846850771169305270473727333676143123113541927) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (695560829033730490449799628636681706119449564241400128200072049479084369201211918444046534615748397052734887151609438095142195686846850771169305270473727333676143123113541927) (((330448150634765625 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((330448150634765625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt13 : (-674270054073 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) ≤ (-695560829033730490449799628636681706119449564241400128200072049479084369201211918444046534615748397052734887151609438095142195686846850771169305270473727333676143123113541927 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 103982329396897201383877375529021230698391105922736936702851054071183070654159463079654861012448770212148990253431163197796768548265578740958762311566804687881146575406235648 rfl
  have hInt14 : (-695560829033730490449799628636681706119449564241400128200072049479084369201211918444046534615748397052734887151609438095142195686846850771169305270473727333676143123113541927 : Int) * 1099511627776 < ((-674270054073 : Int)+1) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1030247516239115956575692854421741875544675363031185012853109404974127289800060270187398225978477020240633245796768401406897010844883709952019572498151979312118853424593764351 rfl
  have hBridge15 : (rdn (-q11EdgeS005G019082P07AtanPositive.hi)) = N3.frac (-674270054073) 1099511627776 := root129_rdn_cert (-674270054073 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G019082P07AtanPositive.lo) = N3.frac (-695560829032698914410347304481053711608297187340324129047490936199936392837729689205412317159435938196134269894623956942884872407843075538054814540542865645039813042698354393) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (695560829032698914410347304481053711608297187340324129047490936199936392837729689205412317159435938196134269894623956942884872407843075538054814540542865645039813042698354393) (((330448150634765625 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((330448150634765625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt18 : ((-674270054071 : Int)-1) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) < (-695560829032698914410347304481053711608297187340324129047490936199936392837729689205412317159435938196134269894623956942884872407843075538054814540542865645039813042698354393 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 103982334073828171325248142049801436528858991108871440577131164814591624019829312254667577911495421913829242720249213907201699366063850687524566712695389096016969996049580031 rfl
  have hInt19 : (-695560829032698914410347304481053711608297187340324129047490936199936392837729689205412317159435938196134269894623956942884872407843075538054814540542865645039813042698354393 : Int) * 1099511627776 ≤ (-674270054071 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1030247511562184986634322087900961669714207477845050508978829294230718736434390421012385509079430368538952993329950350697492080027085438005453768097023394903983030003950419968 rfl
  have hBridge20 : (rup (-q11EdgeS005G019082P07AtanPositive.lo)) = N3.frac (-674270054071) 1099511627776 := root129_rup_cert (-674270054071 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G019082P07AtanValue.lo = N3.frac (-674270054073) (1099511627776) := by simp only [q11EdgeS005G019082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G019082P07AtanValue.hi = N3.frac (-674270054071) (1099511627776) := by simp only [q11EdgeS005G019082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-674270054073 : Int) * 1099511627776 = (-674270054073 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G019082P07AtanPositive.hi)) = q11EdgeS005G019082P07AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-674270054071 : Int) * 1099511627776 = (-674270054071 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G019082P07AtanPositive.lo)) = q11EdgeS005G019082P07AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G019082P07 : EV := ⟨⟨((-14728341673 : Rat) / 549755813888), ((-29456683089 : Rat) / 1099511627776)⟩, ⟨((369367345551 : Rat) / 2199023255552), ((184683673149 : Rat) / 1099511627776)⟩, ⟨((-674270054073 : Rat) / 1099511627776), ((-674270054071 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G019082P07AtU_exact : edge q11EdgeS005G019082P07U q11EdgeS005G019082Y = q11EdgeS005G019082P07 := by
  refine q11Edge082_exact q11EdgeS005G019082P07U q11EdgeS005G019082Y q11EdgeS005G019082P07LogArgument q11EdgeS005G019082P07AtanArgument q11EdgeS005G019082P07LogValue q11EdgeS005G019082P07AtanValue q11EdgeS005G019082P07
    q11EdgeS005G019082P07LogArgument_exact q11EdgeS005G019082P07AtanArgument_exact q11EdgeS005G019082P07LogValue_exact q11EdgeS005G019082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G019082P07U = N3.frac (-28594756930846836437) (42002473185262575625) := by simp only [q11EdgeS005G019082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G019082Y = N3.frac (65010240648750000) (67203957096420121) := by simp only [q11EdgeS005G019082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (42002473185262575625 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-28594756930846836437 : Int) * 1 < (0 : Int) * 42002473185262575625 := by decide +kernel
  have hBridge19 : q11EdgeS005G019082P07U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (67203957096420121 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 67203957096420121 ≤ (65010240648750000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G019082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G019082P07LogValue.lo = N3.frac (369367345551) (1099511627776) := by simp only [q11EdgeS005G019082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G019082P07LogValue.hi = N3.frac (184683673149) (549755813888) := by simp only [q11EdgeS005G019082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (369367345551 : Int) * (2199023255552 : Int) = (369367345551 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P07LogValue.lo) = N3.frac (369367345551) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (184683673149 : Int) * (1099511627776 : Int) = (184683673149 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P07LogValue.hi) = N3.frac (184683673149) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G019082P07AtanValue.lo = N3.frac (-674270054073) (1099511627776) := by simp only [q11EdgeS005G019082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G019082P07AtanValue.hi = N3.frac (-674270054071) (1099511627776) := by simp only [q11EdgeS005G019082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((184683673149 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-914827954627 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P07LogValue.hi) - (1 : Rat)) = N3.frac (-914827954627) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (42002473185262575625 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (46182207662545846139418050560000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-28594756930846836437 : Int) * (-914827954627 : Int) * (46182207662545846139418050560000 : Int) = (26159282996102843460674326343999 : Int) * 42002473185262575625 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G019082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P07LogValue.hi) - (1 : Rat))) = N3.frac (26159282996102843460674326343999) (46182207662545846139418050560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (67203957096420121 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (4618220766254584613941805056 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (65010240648750000 : Int) * (-674270054073 : Int) * (4618220766254584613941805056 : Int) = (-2739653654845712818741171875 : Int) * 67203957096420121 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G019082Y * q11EdgeS005G019082P07AtanValue.lo) = N3.frac (-2739653654845712818741171875) (4618220766254584613941805056) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (46182207662545846139418050560000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (4618220766254584613941805056 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (46182207662545846139418050560000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((26159282996102843460674326343999 : Int) * 4618220766254584613941805056 + (-2739653654845712818741171875 : Int) * 46182207662545846139418050560000) * (46182207662545846139418050560000 : Int) = (-1237253552354284726737392406001 : Int) * 46182207662545846139418050560000 * 4618220766254584613941805056 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G019082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G019082Y * q11EdgeS005G019082P07AtanValue.lo)) = N3.frac (-1237253552354284726737392406001) (46182207662545846139418050560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((369367345551 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1829655910001 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1829655910001) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (42002473185262575625 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (92364415325091692278836101120000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-28594756930846836437 : Int) * (-1829655910001 : Int) * (92364415325091692278836101120000 : Int) = (52318566013565970348691239506437 : Int) * 42002473185262575625 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G019082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P07LogValue.lo) - (1 : Rat))) = N3.frac (52318566013565970348691239506437) (92364415325091692278836101120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (67203957096420121 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (4618220766254584613941805056 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (65010240648750000 : Int) * (-674270054071 : Int) * (4618220766254584613941805056 : Int) = (-2739653654837586538660078125 : Int) * 67203957096420121 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G019082Y * q11EdgeS005G019082P07AtanValue.hi) = N3.frac (-2739653654837586538660078125) (4618220766254584613941805056) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (92364415325091692278836101120000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (4618220766254584613941805056 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (92364415325091692278836101120000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((52318566013565970348691239506437 : Int) * 4618220766254584613941805056 + (-2739653654837586538660078125 : Int) * 92364415325091692278836101120000) * (92364415325091692278836101120000 : Int) = (-2474507083185760424510322993563 : Int) * 92364415325091692278836101120000 * 4618220766254584613941805056 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G019082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G019082Y * q11EdgeS005G019082P07AtanValue.hi)) = N3.frac (-2474507083185760424510322993563) (92364415325091692278836101120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (46182207662545846139418050560000 : Nat) := by decide +kernel
  have hInt79 : (-29456683346 : Int) * 46182207662545846139418050560000 ≤ (-1237253552354284726737392406001 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-1237253552354284726737392406001 : Int) * 1099511627776 < ((-29456683346 : Int)+1) * 46182207662545846139418050560000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G019082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G019082Y * q11EdgeS005G019082P07AtanValue.lo))) = N3.frac (-29456683346) 1099511627776 := root129_rdn_cert (-29456683346 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (92364415325091692278836101120000 : Nat) := by decide +kernel
  have hInt83 : ((-29456683089 : Int)-1) * 92364415325091692278836101120000 < (-2474507083185760424510322993563 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-2474507083185760424510322993563 : Int) * 1099511627776 ≤ (-29456683089 : Int) * 92364415325091692278836101120000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G019082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G019082Y * q11EdgeS005G019082P07AtanValue.hi))) = N3.frac (-29456683089) 1099511627776 := root129_rup_cert (-29456683089 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G019082P07.g.lo = N3.frac (-14728341673) (549755813888) := by simp only [q11EdgeS005G019082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-29456683346 : Int) * 549755813888 = (-14728341673 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G019082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G019082Y * q11EdgeS005G019082P07AtanValue.lo))) = q11EdgeS005G019082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G019082P07.g.hi = N3.frac (-29456683089) (1099511627776) := by simp only [q11EdgeS005G019082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-29456683089 : Int) * 1099511627776 = (-29456683089 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G019082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G019082Y * q11EdgeS005G019082P07AtanValue.hi))) = q11EdgeS005G019082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G019082P07.l.lo = N3.frac (369367345551) (2199023255552) := by simp only [q11EdgeS005G019082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (369367345551 : Int) * 2199023255552 = (369367345551 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P07LogValue.lo) = q11EdgeS005G019082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G019082P07.l.hi = N3.frac (184683673149) (1099511627776) := by simp only [q11EdgeS005G019082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (184683673149 : Int) * 1099511627776 = (184683673149 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P07LogValue.hi) = q11EdgeS005G019082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G019082P07.a.lo = N3.frac (-674270054073) (1099511627776) := by simp only [q11EdgeS005G019082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-674270054073 : Int) * 1099511627776 = (-674270054073 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G019082P07AtanValue.lo = q11EdgeS005G019082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G019082P07.a.hi = N3.frac (-674270054071) (1099511627776) := by simp only [q11EdgeS005G019082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-674270054071 : Int) * 1099511627776 = (-674270054071 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G019082P07AtanValue.hi = q11EdgeS005G019082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G019082P07_exact : edge (q11EdgeS005G019082X - pinnedEdge 7) q11EdgeS005G019082Y = q11EdgeS005G019082P07 := by
  rw [q11EdgeS005G019082P07U_exact]
  exact q11EdgeS005G019082P07AtU_exact

end Li2Lean.P0.Q11Data
end
