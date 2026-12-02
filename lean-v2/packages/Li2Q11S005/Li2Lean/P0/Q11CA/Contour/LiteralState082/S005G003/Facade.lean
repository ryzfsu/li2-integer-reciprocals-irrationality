/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G003.States48_48
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Globals082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G003.Edges14_14
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G003.Edges15_15
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G003.Edges09_09
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G003.Edges10_10
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G003.Edges11_11
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G003.Edges12_12
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G003.Edges13_13
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G003.Edges00_00
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G003.Edges01_01
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G003.Edges02_02
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G003.Edges03_03
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G003.Edges04_04
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G003.Edges05_05
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G003.Edges06_06
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G003.Edges07_07
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G003.Edges08_08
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

def q11EdgeS005G003082PE : List EV := [q11EdgeS005G003082P00, q11EdgeS005G003082P01, q11EdgeS005G003082P02, q11EdgeS005G003082P03, q11EdgeS005G003082P04, q11EdgeS005G003082P05, q11EdgeS005G003082P06, q11EdgeS005G003082P07, q11EdgeS005G003082P08]
def q11EdgeS005G003082FE : List EV := [q11EdgeS005G003082F00, q11EdgeS005G003082F01, q11EdgeS005G003082F02, q11EdgeS005G003082F03, q11EdgeS005G003082F04]
theorem q11EdgeS005G003082PE_exact : q11PEdges q11EdgeS005G003082X q11EdgeS005G003082Y = q11EdgeS005G003082PE := by
  change [edge (q11EdgeS005G003082X - pinnedEdge 0) q11EdgeS005G003082Y, edge (q11EdgeS005G003082X - pinnedEdge 1) q11EdgeS005G003082Y, edge (q11EdgeS005G003082X - pinnedEdge 2) q11EdgeS005G003082Y, edge (q11EdgeS005G003082X - pinnedEdge 3) q11EdgeS005G003082Y, edge (q11EdgeS005G003082X - pinnedEdge 4) q11EdgeS005G003082Y, edge (q11EdgeS005G003082X - pinnedEdge 5) q11EdgeS005G003082Y, edge (q11EdgeS005G003082X - pinnedEdge 6) q11EdgeS005G003082Y, edge (q11EdgeS005G003082X - pinnedEdge 7) q11EdgeS005G003082Y, edge (q11EdgeS005G003082X - pinnedEdge 8) q11EdgeS005G003082Y] = q11EdgeS005G003082PE
  rw [q11EdgeS005G003082P00_exact, q11EdgeS005G003082P01_exact, q11EdgeS005G003082P02_exact, q11EdgeS005G003082P03_exact, q11EdgeS005G003082P04_exact, q11EdgeS005G003082P05_exact, q11EdgeS005G003082P06_exact, q11EdgeS005G003082P07_exact, q11EdgeS005G003082P08_exact]
  rfl
theorem q11EdgeS005G003082FE_exact : q11FEdges q11EdgeS005G003082X q11EdgeS005G003082Y = q11EdgeS005G003082FE := by
  change [edge (q11EdgeS005G003082X + frequencyEdge 0) q11EdgeS005G003082Y, edge (q11EdgeS005G003082X + frequencyEdge 1) q11EdgeS005G003082Y, edge (q11EdgeS005G003082X + frequencyEdge 2) q11EdgeS005G003082Y, edge (q11EdgeS005G003082X + frequencyEdge 3) q11EdgeS005G003082Y, edge (q11EdgeS005G003082X + frequencyEdge 4) q11EdgeS005G003082Y] = q11EdgeS005G003082FE
  rw [q11EdgeS005G003082F00_exact, q11EdgeS005G003082F01_exact, q11EdgeS005G003082F02_exact, q11EdgeS005G003082F03_exact, q11EdgeS005G003082F04_exact]
  rfl
def q11EdgeS005G003082W : QI := ⟨((-17651115420168120113946254196290408140637158067833013 : Rat) / 3302869118171188847097937920000000000000000000000000), ((-5883705137424392391659158525331920726900823843153699 : Rat) / 1100956372723729615699312640000000000000000000000000)⟩
def q11EdgeS005G003082D : QI := ⟨((12307541099095855868645734519108289640499307007 : Rat) / 4509517302676396505904384573440000000000000000), ((12307541118979422577800147089716415600485281503 : Rat) / 4509517302676396505904384573440000000000000000)⟩
theorem q11EdgeS005G003082WCore_exact : q11WIcore q11EdgeS005G003082X q11EdgeS005G003082PE q11EdgeS005G003082FE q11EdgeS005G003082E0 q11EdgeS005G003082E2 q11LiteralS005G003082FS48 = q11EdgeS005G003082W := by
  exact q11WICore082_exact q11EdgeS005G003082X q11EdgeS005G003082PE q11EdgeS005G003082FE q11EdgeS005G003082E0 q11EdgeS005G003082E2 q11LiteralS005G003082FS48 q11EdgeGlobals082L11 q11EdgeGlobals082L2 q11EdgeGlobals082MLC q11EdgeS005G003082W
    q11EdgeGlobals082L11_eq q11EdgeGlobals082L2_eq q11EdgeGlobals082MLC_eq
    (by
      have hN3W0001 : q11EdgeS005G003082X = (Li2Lean.P0.Q11Data.N3.frac (11550944818861006287649) (8202764188675058005000)) := by unfold q11EdgeS005G003082X Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0002 : q11EdgeS005G003082P00.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (319248515077) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (319248515089) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G003082P00 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0003 : q11EdgeS005G003082P01.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (32213555947) (137438953472)), (Li2Lean.P0.Q11Data.N3.frac (257708447581) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G003082P01 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0004 : q11EdgeS005G003082P02.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (203823915463) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (203823915467) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G003082P02 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0005 : q11EdgeS005G003082P03.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (4920405471) (34359738368)), (Li2Lean.P0.Q11Data.N3.frac (39363243769) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G003082P03 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0006 : q11EdgeS005G003082P04.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (118293183349) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (118293183353) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G003082P04 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0007 : q11EdgeS005G003082P05.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (42919178711) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (42919178715) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G003082P05 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0008 : q11EdgeS005G003082P06.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (3708643451) (68719476736)), (Li2Lean.P0.Q11Data.N3.frac (29669147661) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G003082P06 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0009 : q11EdgeS005G003082P07.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (37772113789) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (18886056899) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G003082P07 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0010 : q11EdgeS005G003082P08.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (2481106167) (137438953472)), (Li2Lean.P0.Q11Data.N3.frac (4962212335) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G003082P08 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0011 : q11EdgeS005G003082F00.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (422829639311) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (211414819657) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G003082F00 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0012 : q11EdgeS005G003082F01.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1914959581479) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (1914959581485) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G003082F01 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0013 : q11EdgeS005G003082F02.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (3316387094803) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (1658193547405) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G003082F02 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0014 : q11EdgeS005G003082F03.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (4979740018539) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (4979740018557) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G003082F03 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0015 : q11EdgeS005G003082F04.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (6857209656945) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (3428604828477) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G003082F04 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0016 : q11EdgeS005G003082E0.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (465292963231) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (465292963237) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G003082E0 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0017 : q11EdgeS005G003082E2.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-50135845475) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (-100271690945) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G003082E2 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0018 : q11LiteralS005G003082FS48.v = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-71559737089) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-71559737009) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11LiteralS005G003082FS48 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0019 : q11EdgeGlobals082L11 = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1257187716482548928405104471) (524288000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (157148464642155793327314923) (65536000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeGlobals082L11 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0020 : q11EdgeGlobals082L2 = ((⟨(Li2Lean.P0.Q11Data.N3.frac (693147180559945309417) (1000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (346573590279972654709) (500000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeGlobals082L2 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0021 : q11EdgeGlobals082MLC = ((⟨(Li2Lean.P0.Q11Data.N3.frac (4462013570425458314171) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (8924027140935469454039) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeGlobals082MLC Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0022 : (2 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (2) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (2)
      have hN3W0023 : (1 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (1) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (1)
      have hN3W0024 : (2 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (2) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (2)
      have hN3W0025 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0026 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0027 : (2 : Int) ≠ 0 := by decide +kernel
      have hN3W0028 : (2 : Int) ≠ 0 := by decide +kernel
      have hN3W0029 : ((1 : Int) * (1)) * (2) = (1) * (1) * (2) := by decide +kernel
      have hN3W0030 : (Li2Lean.P0.Q11Data.N3.frac (1) (1)) / (Li2Lean.P0.Q11Data.N3.frac (2) (1)) = (Li2Lean.P0.Q11Data.N3.frac (1) (2)) := Li2Lean.P0.Q11Data.N3.div hN3W0025 hN3W0028 hN3W0026 hN3W0027 hN3W0029
      have hN3W0031 : ((1 : Rat) / (2 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (1) (2)) := by rw [hN3W0023, hN3W0024]; exact hN3W0030
      have hN3W0032 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0033 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0034 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0035 : ((319248515077 : Int) * (274877906944) - (4962212335) * (1099511627776)) * (1099511627776) = (299399665737) * (1099511627776) * (274877906944) := by decide +kernel
      have hN3W0036 : (Li2Lean.P0.Q11Data.N3.frac (319248515077) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (4962212335) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (299399665737) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0032  hN3W0033 hN3W0034 hN3W0035
      have hN3W0037 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0038 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0039 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0040 : ((319248515089 : Int) * (137438953472) - (2481106167) * (1099511627776)) * (1099511627776) = (299399665753) * (1099511627776) * (137438953472) := by decide +kernel
      have hN3W0041 : (Li2Lean.P0.Q11Data.N3.frac (319248515089) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (2481106167) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (299399665753) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0037  hN3W0038 hN3W0039 hN3W0040
      have hN3W0042 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P00.g q11EdgeS005G003082P08.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (299399665737) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (299399665753) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0002, hN3W0010]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0036, hN3W0041]
      have hN3W0043 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0044 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0045 : (34359738368 : Int) ≠ 0 := by decide +kernel
      have hN3W0046 : ((465292963231 : Int) * (1099511627776) - (-100271690945) * (1099511627776)) * (34359738368) = (17673895443) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0047 : (Li2Lean.P0.Q11Data.N3.frac (465292963231) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-100271690945) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (17673895443) (34359738368)) := Li2Lean.P0.Q11Data.N3.sub hN3W0043  hN3W0044 hN3W0045 hN3W0046
      have hN3W0048 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0049 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0050 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0051 : ((465292963237 : Int) * (549755813888) - (-50135845475) * (1099511627776)) * (1099511627776) = (565564654187) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0052 : (Li2Lean.P0.Q11Data.N3.frac (465292963237) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-50135845475) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (565564654187) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0048  hN3W0049 hN3W0050 hN3W0051
      have hN3W0053 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082E0.g q11EdgeS005G003082E2.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (17673895443) (34359738368)), (Li2Lean.P0.Q11Data.N3.frac (565564654187) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0016, hN3W0017]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0047, hN3W0052]
      have hN3W0054 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0055 : (34359738368 : Int) ≠ 0 := by decide +kernel
      have hN3W0056 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0057 : ((299399665737 : Int) * (34359738368) + (17673895443) * (1099511627776)) * (1099511627776) = (864964319913) * (1099511627776) * (34359738368) := by decide +kernel
      have hN3W0058 : (Li2Lean.P0.Q11Data.N3.frac (299399665737) (1099511627776)) + (Li2Lean.P0.Q11Data.N3.frac (17673895443) (34359738368)) = (Li2Lean.P0.Q11Data.N3.frac (864964319913) (1099511627776)) := Li2Lean.P0.Q11Data.N3.add hN3W0054  hN3W0055 hN3W0056 hN3W0057
      have hN3W0059 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0060 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0061 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0062 : ((299399665753 : Int) * (1099511627776) + (565564654187) * (1099511627776)) * (274877906944) = (216241079985) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0063 : (Li2Lean.P0.Q11Data.N3.frac (299399665753) (1099511627776)) + (Li2Lean.P0.Q11Data.N3.frac (565564654187) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (216241079985) (274877906944)) := Li2Lean.P0.Q11Data.N3.add hN3W0059  hN3W0060 hN3W0061 hN3W0062
      have hN3W0064 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P00.g q11EdgeS005G003082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082E0.g q11EdgeS005G003082E2.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (864964319913) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (216241079985) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0042, hN3W0053]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0058, hN3W0063]
      have hN3W0065 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
      have hN3W0066 : (524288000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0067 : (4300610830952068811325440000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0068 : ((11550944818861006287649 : Int) * (1257187716482548928405104471)) * (4300610830952068811325440000000000000000000000000) = (14521705940039798260638957475185163364957721978679) * (8202764188675058005000) * (524288000000000000000000000) := by decide +kernel
      have hN3W0069 : (Li2Lean.P0.Q11Data.N3.frac (11550944818861006287649) (8202764188675058005000)) * (Li2Lean.P0.Q11Data.N3.frac (1257187716482548928405104471) (524288000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (14521705940039798260638957475185163364957721978679) (4300610830952068811325440000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0065  hN3W0066 hN3W0067 hN3W0068
      have hN3W0070 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
      have hN3W0071 : (65536000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0072 : (537576353869008601415680000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0073 : ((11550944818861006287649 : Int) * (157148464642155793327314923)) * (537576353869008601415680000000000000000000000000) = (1815213243450271501434109984521968921401348286027) * (8202764188675058005000) * (65536000000000000000000000) := by decide +kernel
      have hN3W0074 : (Li2Lean.P0.Q11Data.N3.frac (11550944818861006287649) (8202764188675058005000)) * (Li2Lean.P0.Q11Data.N3.frac (157148464642155793327314923) (65536000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (1815213243450271501434109984521968921401348286027) (537576353869008601415680000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0070  hN3W0071 hN3W0072 hN3W0073
      have hN3W0075 : (0 : Int) < 1 := by decide +kernel
      have hN3W0076 : (0 : Int) < (8202764188675058005000) := by decide +kernel
      have hN3W0077 : (0 : Int) * (8202764188675058005000) ≤ (11550944818861006287649) * 1 := by decide +kernel
      have hN3W0078 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (11550944818861006287649) (8202764188675058005000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0075 hN3W0076 hN3W0077
      have hN3W0079 : (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G003082X q11EdgeGlobals082L11) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (14521705940039798260638957475185163364957721978679) (4300610830952068811325440000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (1815213243450271501434109984521968921401348286027) (537576353869008601415680000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0001, hN3W0019]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0078]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0069, hN3W0074]
      have hN3W0080 : (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1) (2)), (Li2Lean.P0.Q11Data.N3.frac (1) (2))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0031]; rfl
      have hN3W0081 : (2 : Int) ≠ 0 := by decide +kernel
      have hN3W0082 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0083 : (2000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0084 : ((1 : Int) * (693147180559945309417)) * (2000000000000000000000) = (693147180559945309417) * (2) * (1000000000000000000000) := by decide +kernel
      have hN3W0085 : (Li2Lean.P0.Q11Data.N3.frac (1) (2)) * (Li2Lean.P0.Q11Data.N3.frac (693147180559945309417) (1000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (693147180559945309417) (2000000000000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0081  hN3W0082 hN3W0083 hN3W0084
      have hN3W0086 : (2 : Int) ≠ 0 := by decide +kernel
      have hN3W0087 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0088 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0089 : ((1 : Int) * (346573590279972654709)) * (1000000000000000000000) = (346573590279972654709) * (2) * (500000000000000000000) := by decide +kernel
      have hN3W0090 : (Li2Lean.P0.Q11Data.N3.frac (1) (2)) * (Li2Lean.P0.Q11Data.N3.frac (346573590279972654709) (500000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (346573590279972654709) (1000000000000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0086  hN3W0087 hN3W0088 hN3W0089
      have hN3W0091 : (0 : Int) < 1 := by decide +kernel
      have hN3W0092 : (0 : Int) < (2) := by decide +kernel
      have hN3W0093 : (0 : Int) * (2) ≤ (1) * 1 := by decide +kernel
      have hN3W0094 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (1) (2)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0091 hN3W0092 hN3W0093
      have hN3W0095 : (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (693147180559945309417) (2000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (346573590279972654709) (1000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0031, hN3W0020]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0094]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0085, hN3W0090]
      have hN3W0096 : (2 : Int) ≠ 0 := by decide +kernel
      have hN3W0097 : (2000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0098 : (2000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0099 : ((1 : Int) * (2000000000000000000000) + (693147180559945309417) * (2)) * (2000000000000000000000) = (1693147180559945309417) * (2) * (2000000000000000000000) := by decide +kernel
      have hN3W0100 : (Li2Lean.P0.Q11Data.N3.frac (1) (2)) + (Li2Lean.P0.Q11Data.N3.frac (693147180559945309417) (2000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (1693147180559945309417) (2000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0096  hN3W0097 hN3W0098 hN3W0099
      have hN3W0101 : (2 : Int) ≠ 0 := by decide +kernel
      have hN3W0102 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0104 : ((1 : Int) * (1000000000000000000000) + (346573590279972654709) * (2)) * (1000000000000000000000) = (846573590279972654709) * (2) * (1000000000000000000000) := by decide +kernel
      have hN3W0105 : (Li2Lean.P0.Q11Data.N3.frac (1) (2)) + (Li2Lean.P0.Q11Data.N3.frac (346573590279972654709) (1000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (846573590279972654709) (1000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0101  hN3W0102 hN3W0103 hN3W0104
      have hN3W0106 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1693147180559945309417) (2000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (846573590279972654709) (1000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0080, hN3W0095]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0100, hN3W0105]
      have hN3W0107 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0109 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0110 : ((422829639311 : Int) * (1099511627776) - (465292963237) * (549755813888)) * (1099511627776) = (380366315385) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0111 : (Li2Lean.P0.Q11Data.N3.frac (422829639311) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (465292963237) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (380366315385) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0107  hN3W0108 hN3W0109 hN3W0110
      have hN3W0112 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0114 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0115 : ((211414819657 : Int) * (1099511627776) - (465292963231) * (274877906944)) * (1099511627776) = (380366315397) * (274877906944) * (1099511627776) := by decide +kernel
      have hN3W0116 : (Li2Lean.P0.Q11Data.N3.frac (211414819657) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (465292963231) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (380366315397) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0112  hN3W0113 hN3W0114 hN3W0115
      have hN3W0117 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082F00.g q11EdgeS005G003082E0.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (380366315385) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (380366315397) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0011, hN3W0016]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0111, hN3W0116]
      have hN3W0118 : (4300610830952068811325440000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0119 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0120 : (4300610830952068811325440000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0121 : ((14521705940039798260638957475185163364957721978679 : Int) * (1099511627776) + (380366315385) * (4300610830952068811325440000000000000000000000000)) * (4300610830952068811325440000000000000000000000000) = (16009464190475799446253065993273027287076862603679) * (4300610830952068811325440000000000000000000000000) * (1099511627776) := by decide +kernel
      have hN3W0122 : (Li2Lean.P0.Q11Data.N3.frac (14521705940039798260638957475185163364957721978679) (4300610830952068811325440000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (380366315385) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (16009464190475799446253065993273027287076862603679) (4300610830952068811325440000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0118  hN3W0119 hN3W0120 hN3W0121
      have hN3W0123 : (537576353869008601415680000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0125 : (134394088467252150353920000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0126 : ((1815213243450271501434109984521968921401348286027 : Int) * (1099511627776) + (380366315397) * (537576353869008601415680000000000000000000000000)) * (134394088467252150353920000000000000000000000000) = (500295756190159680945895203665893217021784825413) * (537576353869008601415680000000000000000000000000) * (1099511627776) := by decide +kernel
      have hN3W0127 : (Li2Lean.P0.Q11Data.N3.frac (1815213243450271501434109984521968921401348286027) (537576353869008601415680000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (380366315397) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (500295756190159680945895203665893217021784825413) (134394088467252150353920000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0123  hN3W0124 hN3W0125 hN3W0126
      have hN3W0128 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G003082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082F00.g q11EdgeS005G003082E0.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (16009464190475799446253065993273027287076862603679) (4300610830952068811325440000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (500295756190159680945895203665893217021784825413) (134394088467252150353920000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0079, hN3W0117]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0122, hN3W0127]
      have hN3W0129 : (4300610830952068811325440000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0130 : (2000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0131 : (4300610830952068811325440000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0132 : ((16009464190475799446253065993273027287076862603679 : Int) * (2000000000000000000000) + (1693147180559945309417) * (4300610830952068811325440000000000000000000000000)) * (4300610830952068811325440000000000000000000000000) = (19650247742031828888993655218029576734418696843679) * (4300610830952068811325440000000000000000000000000) * (2000000000000000000000) := by decide +kernel
      have hN3W0133 : (Li2Lean.P0.Q11Data.N3.frac (16009464190475799446253065993273027287076862603679) (4300610830952068811325440000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1693147180559945309417) (2000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (19650247742031828888993655218029576734418696843679) (4300610830952068811325440000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0129  hN3W0130 hN3W0131 hN3W0132
      have hN3W0134 : (134394088467252150353920000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0135 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0136 : (134394088467252150353920000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0137 : ((500295756190159680945895203665893217021784825413 : Int) * (1000000000000000000000) + (846573590279972654709) * (134394088467252150353920000000000000000000000000)) * (134394088467252150353920000000000000000000000000) = (614070242176285601031605813983769013326394105413) * (134394088467252150353920000000000000000000000000) * (1000000000000000000000) := by decide +kernel
      have hN3W0138 : (Li2Lean.P0.Q11Data.N3.frac (500295756190159680945895203665893217021784825413) (134394088467252150353920000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (846573590279972654709) (1000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (614070242176285601031605813983769013326394105413) (134394088467252150353920000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0134  hN3W0135 hN3W0136 hN3W0137
      have hN3W0139 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G003082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082F00.g q11EdgeS005G003082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (19650247742031828888993655218029576734418696843679) (4300610830952068811325440000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (614070242176285601031605813983769013326394105413) (134394088467252150353920000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0128, hN3W0106]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0133, hN3W0138]
      have hN3W0140 : Li2Lean.P0.Q11Data.pinnedMassUnits.getD 0 0 = (28 : Nat) := by decide +kernel
      have hN3W0141 : (28 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (28) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (28)
      have hN3W0142 : (3000000000000 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (3000000000000)
      have hN3W0143 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0144 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0145 : (750000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0146 : (3000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0147 : ((28 : Int) * (1)) * (750000000000) = (7) * (1) * (3000000000000) := by decide +kernel
      have hN3W0148 : (Li2Lean.P0.Q11Data.N3.frac (28) (1)) / (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) = (Li2Lean.P0.Q11Data.N3.frac (7) (750000000000)) := Li2Lean.P0.Q11Data.N3.div hN3W0143 hN3W0146 hN3W0144 hN3W0145 hN3W0147
      have hN3W0149 : ((28 : Rat) / (3000000000000 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (7) (750000000000)) := by rw [hN3W0141, hN3W0142]; exact hN3W0148
      have hN3W0150 : (1 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (1) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (1)
      have hN3W0151 : (8 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (8) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (8)
      have hN3W0152 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0153 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0154 : (8 : Int) ≠ 0 := by decide +kernel
      have hN3W0155 : (8 : Int) ≠ 0 := by decide +kernel
      have hN3W0156 : ((1 : Int) * (1)) * (8) = (1) * (1) * (8) := by decide +kernel
      have hN3W0157 : (Li2Lean.P0.Q11Data.N3.frac (1) (1)) / (Li2Lean.P0.Q11Data.N3.frac (8) (1)) = (Li2Lean.P0.Q11Data.N3.frac (1) (8)) := Li2Lean.P0.Q11Data.N3.div hN3W0152 hN3W0155 hN3W0153 hN3W0154 hN3W0156
      have hN3W0158 : ((1 : Rat) / (8 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (1) (8)) := by rw [hN3W0150, hN3W0151]; exact hN3W0157
      have hN3W0159 : (750000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0160 : (8 : Int) ≠ 0 := by decide +kernel
      have hN3W0161 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0162 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0163 : ((7 : Int) * (8)) * (93750000000) = (7) * (750000000000) * (1) := by decide +kernel
      have hN3W0164 : (Li2Lean.P0.Q11Data.N3.frac (7) (750000000000)) / (Li2Lean.P0.Q11Data.N3.frac (1) (8)) = (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) := Li2Lean.P0.Q11Data.N3.div hN3W0159 hN3W0162 hN3W0160 hN3W0161 hN3W0163
      have hN3W0165 : (Li2Lean.P0.Q11Data.q11RhoPQ 0) = (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) := by unfold Li2Lean.P0.Q11Data.q11RhoPQ Li2Lean.P0.Q11Data.q11DensityQ; rw [hN3W0140]; change ((28 : Rat) / (3000000000000 : Rat)) / ((1 : Rat) / (8 : Rat)) = _; rw [hN3W0149, hN3W0158]; exact hN3W0164
      have hN3W0166 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0167 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0168 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0169 : ((319248515077 : Int) * (1099511627776) - (257708447581) * (1099511627776)) * (137438953472) = (7692508437) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0170 : (Li2Lean.P0.Q11Data.N3.frac (319248515077) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (257708447581) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (7692508437) (137438953472)) := Li2Lean.P0.Q11Data.N3.sub hN3W0166  hN3W0167 hN3W0168 hN3W0169
      have hN3W0171 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0172 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0173 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0174 : ((319248515089 : Int) * (137438953472) - (32213555947) * (1099511627776)) * (1099511627776) = (61540067513) * (1099511627776) * (137438953472) := by decide +kernel
      have hN3W0175 : (Li2Lean.P0.Q11Data.N3.frac (319248515089) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (32213555947) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (61540067513) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0171  hN3W0172 hN3W0173 hN3W0174
      have hN3W0176 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P00.g q11EdgeS005G003082P01.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (7692508437) (137438953472)), (Li2Lean.P0.Q11Data.N3.frac (61540067513) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0002, hN3W0003]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0170, hN3W0175]
      have hN3W0177 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0178 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0179 : (4294967296000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0180 : ((7 : Int) * (7692508437)) * (4294967296000000000000) = (17949186353) * (93750000000) * (137438953472) := by decide +kernel
      have hN3W0181 : (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (7692508437) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (17949186353) (4294967296000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0177  hN3W0178 hN3W0179 hN3W0180
      have hN3W0182 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0183 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0184 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0185 : ((7 : Int) * (61540067513)) * (103079215104000000000000) = (430780472591) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0186 : (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (61540067513) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (430780472591) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0182  hN3W0183 hN3W0184 hN3W0185
      have hN3W0187 : (0 : Int) < 1 := by decide +kernel
      have hN3W0188 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0189 : (0 : Int) * (93750000000) ≤ (7) * 1 := by decide +kernel
      have hN3W0190 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0187 hN3W0188 hN3W0189
      have hN3W0191 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P00.g q11EdgeS005G003082P01.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (17949186353) (4294967296000000000000)), (Li2Lean.P0.Q11Data.N3.frac (430780472591) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0165, hN3W0176]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0190]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0181, hN3W0186]
      have hN3W0192 : Li2Lean.P0.Q11Data.pinnedMassUnits.getD 1 0 = (0 : Nat) := by decide +kernel
      have hN3W0193 : (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (0)
      have hN3W0194 : (3000000000000 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (3000000000000)
      have hN3W0195 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0196 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0197 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0198 : (3000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0199 : ((0 : Int) * (1)) * (1) = (0) * (1) * (3000000000000) := by decide +kernel
      have hN3W0200 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) / (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.div hN3W0195 hN3W0198 hN3W0196 hN3W0197 hN3W0199
      have hN3W0201 : ((0 : Rat) / (3000000000000 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := by rw [hN3W0193, hN3W0194]; exact hN3W0200
      have hN3W0202 : (1 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (1) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (1)
      have hN3W0203 : (8 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (8) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (8)
      have hN3W0204 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0205 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0206 : (8 : Int) ≠ 0 := by decide +kernel
      have hN3W0207 : (8 : Int) ≠ 0 := by decide +kernel
      have hN3W0208 : ((1 : Int) * (1)) * (8) = (1) * (1) * (8) := by decide +kernel
      have hN3W0209 : (Li2Lean.P0.Q11Data.N3.frac (1) (1)) / (Li2Lean.P0.Q11Data.N3.frac (8) (1)) = (Li2Lean.P0.Q11Data.N3.frac (1) (8)) := Li2Lean.P0.Q11Data.N3.div hN3W0204 hN3W0207 hN3W0205 hN3W0206 hN3W0208
      have hN3W0210 : ((1 : Rat) / (8 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (1) (8)) := by rw [hN3W0202, hN3W0203]; exact hN3W0209
      have hN3W0211 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0212 : (8 : Int) ≠ 0 := by decide +kernel
      have hN3W0213 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0214 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0215 : ((0 : Int) * (8)) * (1) = (0) * (1) * (1) := by decide +kernel
      have hN3W0216 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) / (Li2Lean.P0.Q11Data.N3.frac (1) (8)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.div hN3W0211 hN3W0214 hN3W0212 hN3W0213 hN3W0215
      have hN3W0217 : (Li2Lean.P0.Q11Data.q11RhoPQ 1) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := by unfold Li2Lean.P0.Q11Data.q11RhoPQ Li2Lean.P0.Q11Data.q11DensityQ; rw [hN3W0192]; change ((0 : Rat) / (3000000000000 : Rat)) / ((1 : Rat) / (8 : Rat)) = _; rw [hN3W0201, hN3W0210]; exact hN3W0216
      have hN3W0218 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0219 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0220 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0221 : ((32213555947 : Int) * (1099511627776) - (203823915467) * (137438953472)) * (1099511627776) = (53884532109) * (137438953472) * (1099511627776) := by decide +kernel
      have hN3W0222 : (Li2Lean.P0.Q11Data.N3.frac (32213555947) (137438953472)) - (Li2Lean.P0.Q11Data.N3.frac (203823915467) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (53884532109) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0218  hN3W0219 hN3W0220 hN3W0221
      have hN3W0223 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0224 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0225 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0226 : ((257708447581 : Int) * (1099511627776) - (203823915463) * (1099511627776)) * (549755813888) = (26942266059) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0227 : (Li2Lean.P0.Q11Data.N3.frac (257708447581) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (203823915463) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (26942266059) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0223  hN3W0224 hN3W0225 hN3W0226
      have hN3W0228 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P01.g q11EdgeS005G003082P02.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (53884532109) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (26942266059) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0003, hN3W0004]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0222, hN3W0227]
      have hN3W0229 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0230 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0231 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0232 : ((0 : Int) * (53884532109)) * (1) = (0) * (1) * (1099511627776) := by decide +kernel
      have hN3W0233 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (53884532109) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0229  hN3W0230 hN3W0231 hN3W0232
      have hN3W0234 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0235 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0236 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0237 : ((0 : Int) * (26942266059)) * (1) = (0) * (1) * (549755813888) := by decide +kernel
      have hN3W0238 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (26942266059) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0234  hN3W0235 hN3W0236 hN3W0237
      have hN3W0239 : (0 : Int) < 1 := by decide +kernel
      have hN3W0240 : (0 : Int) < (1) := by decide +kernel
      have hN3W0241 : (0 : Int) * (1) ≤ (0) * 1 := by decide +kernel
      have hN3W0242 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0239 hN3W0240 hN3W0241
      have hN3W0243 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P01.g q11EdgeS005G003082P02.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0217, hN3W0228]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0242]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0233, hN3W0238]
      have hN3W0244 : Li2Lean.P0.Q11Data.pinnedMassUnits.getD 2 0 = (107702656325 : Nat) := by decide +kernel
      have hN3W0245 : (107702656325 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (107702656325) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (107702656325)
      have hN3W0246 : (3000000000000 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (3000000000000)
      have hN3W0247 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0248 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0249 : (120000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0250 : (3000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0251 : ((107702656325 : Int) * (1)) * (120000000000) = (4308106253) * (1) * (3000000000000) := by decide +kernel
      have hN3W0252 : (Li2Lean.P0.Q11Data.N3.frac (107702656325) (1)) / (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) = (Li2Lean.P0.Q11Data.N3.frac (4308106253) (120000000000)) := Li2Lean.P0.Q11Data.N3.div hN3W0247 hN3W0250 hN3W0248 hN3W0249 hN3W0251
      have hN3W0253 : ((107702656325 : Rat) / (3000000000000 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (4308106253) (120000000000)) := by rw [hN3W0245, hN3W0246]; exact hN3W0252
      have hN3W0254 : (1 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (1) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (1)
      have hN3W0255 : (8 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (8) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (8)
      have hN3W0256 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0257 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0258 : (8 : Int) ≠ 0 := by decide +kernel
      have hN3W0259 : (8 : Int) ≠ 0 := by decide +kernel
      have hN3W0260 : ((1 : Int) * (1)) * (8) = (1) * (1) * (8) := by decide +kernel
      have hN3W0261 : (Li2Lean.P0.Q11Data.N3.frac (1) (1)) / (Li2Lean.P0.Q11Data.N3.frac (8) (1)) = (Li2Lean.P0.Q11Data.N3.frac (1) (8)) := Li2Lean.P0.Q11Data.N3.div hN3W0256 hN3W0259 hN3W0257 hN3W0258 hN3W0260
      have hN3W0262 : ((1 : Rat) / (8 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (1) (8)) := by rw [hN3W0254, hN3W0255]; exact hN3W0261
      have hN3W0263 : (120000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0264 : (8 : Int) ≠ 0 := by decide +kernel
      have hN3W0265 : (15000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0266 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0267 : ((4308106253 : Int) * (8)) * (15000000000) = (4308106253) * (120000000000) * (1) := by decide +kernel
      have hN3W0268 : (Li2Lean.P0.Q11Data.N3.frac (4308106253) (120000000000)) / (Li2Lean.P0.Q11Data.N3.frac (1) (8)) = (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) := Li2Lean.P0.Q11Data.N3.div hN3W0263 hN3W0266 hN3W0264 hN3W0265 hN3W0267
      have hN3W0269 : (Li2Lean.P0.Q11Data.q11RhoPQ 2) = (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) := by unfold Li2Lean.P0.Q11Data.q11RhoPQ Li2Lean.P0.Q11Data.q11DensityQ; rw [hN3W0244]; change ((107702656325 : Rat) / (3000000000000 : Rat)) / ((1 : Rat) / (8 : Rat)) = _; rw [hN3W0253, hN3W0262]; exact hN3W0268
      have hN3W0270 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0271 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0272 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0273 : ((203823915463 : Int) * (274877906944) - (39363243769) * (1099511627776)) * (1099511627776) = (46370940387) * (1099511627776) * (274877906944) := by decide +kernel
      have hN3W0274 : (Li2Lean.P0.Q11Data.N3.frac (203823915463) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (39363243769) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (46370940387) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0270  hN3W0271 hN3W0272 hN3W0273
      have hN3W0275 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0276 : (34359738368 : Int) ≠ 0 := by decide +kernel
      have hN3W0277 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0278 : ((203823915467 : Int) * (34359738368) - (4920405471) * (1099511627776)) * (1099511627776) = (46370940395) * (1099511627776) * (34359738368) := by decide +kernel
      have hN3W0279 : (Li2Lean.P0.Q11Data.N3.frac (203823915467) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (4920405471) (34359738368)) = (Li2Lean.P0.Q11Data.N3.frac (46370940395) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0275  hN3W0276 hN3W0277 hN3W0278
      have hN3W0280 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P02.g q11EdgeS005G003082P03.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (46370940387) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (46370940395) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0004, hN3W0005]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0274, hN3W0279]
      have hN3W0281 : (15000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0282 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0283 : (5497558138880000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0284 : ((4308106253 : Int) * (46370940387)) * (5497558138880000000000) = (66590312746241646637) * (15000000000) * (1099511627776) := by decide +kernel
      have hN3W0285 : (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) * (Li2Lean.P0.Q11Data.N3.frac (46370940387) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (66590312746241646637) (5497558138880000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0281  hN3W0282 hN3W0283 hN3W0284
      have hN3W0286 : (15000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0287 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0288 : (3298534883328000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0289 : ((4308106253 : Int) * (46370940395)) * (3298534883328000000000) = (39954187654637957987) * (15000000000) * (1099511627776) := by decide +kernel
      have hN3W0290 : (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) * (Li2Lean.P0.Q11Data.N3.frac (46370940395) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (39954187654637957987) (3298534883328000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0286  hN3W0287 hN3W0288 hN3W0289
      have hN3W0291 : (0 : Int) < 1 := by decide +kernel
      have hN3W0292 : (0 : Int) < (15000000000) := by decide +kernel
      have hN3W0293 : (0 : Int) * (15000000000) ≤ (4308106253) * 1 := by decide +kernel
      have hN3W0294 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0291 hN3W0292 hN3W0293
      have hN3W0295 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P02.g q11EdgeS005G003082P03.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (66590312746241646637) (5497558138880000000000)), (Li2Lean.P0.Q11Data.N3.frac (39954187654637957987) (3298534883328000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0269, hN3W0280]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0294]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0285, hN3W0290]
      have hN3W0296 : Li2Lean.P0.Q11Data.pinnedMassUnits.getD 3 0 = (206939134529 : Nat) := by decide +kernel
      have hN3W0297 : (206939134529 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (206939134529) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (206939134529)
      have hN3W0298 : (3000000000000 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (3000000000000)
      have hN3W0299 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0300 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0301 : (3000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0302 : (3000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0303 : ((206939134529 : Int) * (1)) * (3000000000000) = (206939134529) * (1) * (3000000000000) := by decide +kernel
      have hN3W0304 : (Li2Lean.P0.Q11Data.N3.frac (206939134529) (1)) / (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) = (Li2Lean.P0.Q11Data.N3.frac (206939134529) (3000000000000)) := Li2Lean.P0.Q11Data.N3.div hN3W0299 hN3W0302 hN3W0300 hN3W0301 hN3W0303
      have hN3W0305 : ((206939134529 : Rat) / (3000000000000 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (206939134529) (3000000000000)) := by rw [hN3W0297, hN3W0298]; exact hN3W0304
      have hN3W0306 : (1 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (1) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (1)
      have hN3W0307 : (8 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (8) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (8)
      have hN3W0308 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0309 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0310 : (8 : Int) ≠ 0 := by decide +kernel
      have hN3W0311 : (8 : Int) ≠ 0 := by decide +kernel
      have hN3W0312 : ((1 : Int) * (1)) * (8) = (1) * (1) * (8) := by decide +kernel
      have hN3W0313 : (Li2Lean.P0.Q11Data.N3.frac (1) (1)) / (Li2Lean.P0.Q11Data.N3.frac (8) (1)) = (Li2Lean.P0.Q11Data.N3.frac (1) (8)) := Li2Lean.P0.Q11Data.N3.div hN3W0308 hN3W0311 hN3W0309 hN3W0310 hN3W0312
      have hN3W0314 : ((1 : Rat) / (8 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (1) (8)) := by rw [hN3W0306, hN3W0307]; exact hN3W0313
      have hN3W0315 : (3000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0316 : (8 : Int) ≠ 0 := by decide +kernel
      have hN3W0317 : (375000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0318 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0319 : ((206939134529 : Int) * (8)) * (375000000000) = (206939134529) * (3000000000000) * (1) := by decide +kernel
      have hN3W0320 : (Li2Lean.P0.Q11Data.N3.frac (206939134529) (3000000000000)) / (Li2Lean.P0.Q11Data.N3.frac (1) (8)) = (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) := Li2Lean.P0.Q11Data.N3.div hN3W0315 hN3W0318 hN3W0316 hN3W0317 hN3W0319
      have hN3W0321 : (Li2Lean.P0.Q11Data.q11RhoPQ 3) = (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) := by unfold Li2Lean.P0.Q11Data.q11RhoPQ Li2Lean.P0.Q11Data.q11DensityQ; rw [hN3W0296]; change ((206939134529 : Rat) / (3000000000000 : Rat)) / ((1 : Rat) / (8 : Rat)) = _; rw [hN3W0305, hN3W0314]; exact hN3W0320
      have hN3W0322 : (34359738368 : Int) ≠ 0 := by decide +kernel
      have hN3W0323 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0324 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0325 : ((4920405471 : Int) * (1099511627776) - (118293183353) * (34359738368)) * (1099511627776) = (39159791719) * (34359738368) * (1099511627776) := by decide +kernel
      have hN3W0326 : (Li2Lean.P0.Q11Data.N3.frac (4920405471) (34359738368)) - (Li2Lean.P0.Q11Data.N3.frac (118293183353) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (39159791719) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0322  hN3W0323 hN3W0324 hN3W0325
      have hN3W0327 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0328 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0329 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0330 : ((39363243769 : Int) * (1099511627776) - (118293183349) * (274877906944)) * (1099511627776) = (39159791727) * (274877906944) * (1099511627776) := by decide +kernel
      have hN3W0331 : (Li2Lean.P0.Q11Data.N3.frac (39363243769) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (118293183349) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (39159791727) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0327  hN3W0328 hN3W0329 hN3W0330
      have hN3W0332 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P03.g q11EdgeS005G003082P04.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (39159791719) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (39159791727) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0005, hN3W0006]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0326, hN3W0331]
      have hN3W0333 : (375000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0334 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0335 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0336 : ((206939134529 : Int) * (39159791719)) * (412316860416000000000000) = (8103693406665761165351) * (375000000000) * (1099511627776) := by decide +kernel
      have hN3W0337 : (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) * (Li2Lean.P0.Q11Data.N3.frac (39159791719) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (8103693406665761165351) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0333  hN3W0334 hN3W0335 hN3W0336
      have hN3W0338 : (375000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0339 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0340 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0341 : ((206939134529 : Int) * (39159791727)) * (137438953472000000000000) = (2701231136107091413861) * (375000000000) * (1099511627776) := by decide +kernel
      have hN3W0342 : (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) * (Li2Lean.P0.Q11Data.N3.frac (39159791727) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (2701231136107091413861) (137438953472000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0338  hN3W0339 hN3W0340 hN3W0341
      have hN3W0343 : (0 : Int) < 1 := by decide +kernel
      have hN3W0344 : (0 : Int) < (375000000000) := by decide +kernel
      have hN3W0345 : (0 : Int) * (375000000000) ≤ (206939134529) * 1 := by decide +kernel
      have hN3W0346 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0343 hN3W0344 hN3W0345
      have hN3W0347 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P03.g q11EdgeS005G003082P04.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (8103693406665761165351) (412316860416000000000000)), (Li2Lean.P0.Q11Data.N3.frac (2701231136107091413861) (137438953472000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0321, hN3W0332]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0346]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0337, hN3W0342]
      have hN3W0348 : Li2Lean.P0.Q11Data.pinnedMassUnits.getD 4 0 = (260854191850 : Nat) := by decide +kernel
      have hN3W0349 : (260854191850 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (260854191850) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (260854191850)
      have hN3W0350 : (3000000000000 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (3000000000000)
      have hN3W0351 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0352 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0353 : (60000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0354 : (3000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0355 : ((260854191850 : Int) * (1)) * (60000000000) = (5217083837) * (1) * (3000000000000) := by decide +kernel
      have hN3W0356 : (Li2Lean.P0.Q11Data.N3.frac (260854191850) (1)) / (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) = (Li2Lean.P0.Q11Data.N3.frac (5217083837) (60000000000)) := Li2Lean.P0.Q11Data.N3.div hN3W0351 hN3W0354 hN3W0352 hN3W0353 hN3W0355
      have hN3W0357 : ((260854191850 : Rat) / (3000000000000 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (5217083837) (60000000000)) := by rw [hN3W0349, hN3W0350]; exact hN3W0356
      have hN3W0358 : (1 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (1) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (1)
      have hN3W0359 : (8 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (8) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (8)
      have hN3W0360 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0361 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0362 : (8 : Int) ≠ 0 := by decide +kernel
      have hN3W0363 : (8 : Int) ≠ 0 := by decide +kernel
      have hN3W0364 : ((1 : Int) * (1)) * (8) = (1) * (1) * (8) := by decide +kernel
      have hN3W0365 : (Li2Lean.P0.Q11Data.N3.frac (1) (1)) / (Li2Lean.P0.Q11Data.N3.frac (8) (1)) = (Li2Lean.P0.Q11Data.N3.frac (1) (8)) := Li2Lean.P0.Q11Data.N3.div hN3W0360 hN3W0363 hN3W0361 hN3W0362 hN3W0364
      have hN3W0366 : ((1 : Rat) / (8 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (1) (8)) := by rw [hN3W0358, hN3W0359]; exact hN3W0365
      have hN3W0367 : (60000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0368 : (8 : Int) ≠ 0 := by decide +kernel
      have hN3W0369 : (7500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0370 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0371 : ((5217083837 : Int) * (8)) * (7500000000) = (5217083837) * (60000000000) * (1) := by decide +kernel
      have hN3W0372 : (Li2Lean.P0.Q11Data.N3.frac (5217083837) (60000000000)) / (Li2Lean.P0.Q11Data.N3.frac (1) (8)) = (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) := Li2Lean.P0.Q11Data.N3.div hN3W0367 hN3W0370 hN3W0368 hN3W0369 hN3W0371
      have hN3W0373 : (Li2Lean.P0.Q11Data.q11RhoPQ 4) = (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) := by unfold Li2Lean.P0.Q11Data.q11RhoPQ Li2Lean.P0.Q11Data.q11DensityQ; rw [hN3W0348]; change ((260854191850 : Rat) / (3000000000000 : Rat)) / ((1 : Rat) / (8 : Rat)) = _; rw [hN3W0357, hN3W0366]; exact hN3W0372
      have hN3W0374 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0375 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0376 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0377 : ((118293183349 : Int) * (549755813888) - (42919178715) * (1099511627776)) * (1099511627776) = (32454825919) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0378 : (Li2Lean.P0.Q11Data.N3.frac (118293183349) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (42919178715) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (32454825919) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0374  hN3W0375 hN3W0376 hN3W0377
      have hN3W0379 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0380 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0381 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0382 : ((118293183353 : Int) * (549755813888) - (42919178711) * (1099511627776)) * (1099511627776) = (32454825931) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0383 : (Li2Lean.P0.Q11Data.N3.frac (118293183353) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (42919178711) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (32454825931) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0379  hN3W0380 hN3W0381 hN3W0382
      have hN3W0384 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P04.g q11EdgeS005G003082P05.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (32454825919) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (32454825931) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0006, hN3W0007]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0378, hN3W0383]
      have hN3W0385 : (7500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0386 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0387 : (8246337208320000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0388 : ((5217083837 : Int) * (32454825919)) * (8246337208320000000000) = (169319547734663571203) * (7500000000) * (1099511627776) := by decide +kernel
      have hN3W0389 : (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) * (Li2Lean.P0.Q11Data.N3.frac (32454825919) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (169319547734663571203) (8246337208320000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0385  hN3W0386 hN3W0387 hN3W0388
      have hN3W0390 : (7500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0391 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0392 : (8246337208320000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0393 : ((5217083837 : Int) * (32454825931)) * (8246337208320000000000) = (169319547797268577247) * (7500000000) * (1099511627776) := by decide +kernel
      have hN3W0394 : (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) * (Li2Lean.P0.Q11Data.N3.frac (32454825931) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (169319547797268577247) (8246337208320000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0390  hN3W0391 hN3W0392 hN3W0393
      have hN3W0395 : (0 : Int) < 1 := by decide +kernel
      have hN3W0396 : (0 : Int) < (7500000000) := by decide +kernel
      have hN3W0397 : (0 : Int) * (7500000000) ≤ (5217083837) * 1 := by decide +kernel
      have hN3W0398 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0395 hN3W0396 hN3W0397
      have hN3W0399 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P04.g q11EdgeS005G003082P05.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (169319547734663571203) (8246337208320000000000)), (Li2Lean.P0.Q11Data.N3.frac (169319547797268577247) (8246337208320000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0373, hN3W0384]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0398]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0389, hN3W0394]
      have hN3W0400 : Li2Lean.P0.Q11Data.pinnedMassUnits.getD 5 0 = (321658806124 : Nat) := by decide +kernel
      have hN3W0401 : (321658806124 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (321658806124) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (321658806124)
      have hN3W0402 : (3000000000000 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (3000000000000)
      have hN3W0403 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0404 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0405 : (750000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0406 : (3000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0407 : ((321658806124 : Int) * (1)) * (750000000000) = (80414701531) * (1) * (3000000000000) := by decide +kernel
      have hN3W0408 : (Li2Lean.P0.Q11Data.N3.frac (321658806124) (1)) / (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) = (Li2Lean.P0.Q11Data.N3.frac (80414701531) (750000000000)) := Li2Lean.P0.Q11Data.N3.div hN3W0403 hN3W0406 hN3W0404 hN3W0405 hN3W0407
      have hN3W0409 : ((321658806124 : Rat) / (3000000000000 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (80414701531) (750000000000)) := by rw [hN3W0401, hN3W0402]; exact hN3W0408
      have hN3W0410 : (1 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (1) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (1)
      have hN3W0411 : (8 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (8) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (8)
      have hN3W0412 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0413 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0414 : (8 : Int) ≠ 0 := by decide +kernel
      have hN3W0415 : (8 : Int) ≠ 0 := by decide +kernel
      have hN3W0416 : ((1 : Int) * (1)) * (8) = (1) * (1) * (8) := by decide +kernel
      have hN3W0417 : (Li2Lean.P0.Q11Data.N3.frac (1) (1)) / (Li2Lean.P0.Q11Data.N3.frac (8) (1)) = (Li2Lean.P0.Q11Data.N3.frac (1) (8)) := Li2Lean.P0.Q11Data.N3.div hN3W0412 hN3W0415 hN3W0413 hN3W0414 hN3W0416
      have hN3W0418 : ((1 : Rat) / (8 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (1) (8)) := by rw [hN3W0410, hN3W0411]; exact hN3W0417
      have hN3W0419 : (750000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0420 : (8 : Int) ≠ 0 := by decide +kernel
      have hN3W0421 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0422 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0423 : ((80414701531 : Int) * (8)) * (93750000000) = (80414701531) * (750000000000) * (1) := by decide +kernel
      have hN3W0424 : (Li2Lean.P0.Q11Data.N3.frac (80414701531) (750000000000)) / (Li2Lean.P0.Q11Data.N3.frac (1) (8)) = (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) := Li2Lean.P0.Q11Data.N3.div hN3W0419 hN3W0422 hN3W0420 hN3W0421 hN3W0423
      have hN3W0425 : (Li2Lean.P0.Q11Data.q11RhoPQ 5) = (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) := by unfold Li2Lean.P0.Q11Data.q11RhoPQ Li2Lean.P0.Q11Data.q11DensityQ; rw [hN3W0400]; change ((321658806124 : Rat) / (3000000000000 : Rat)) / ((1 : Rat) / (8 : Rat)) = _; rw [hN3W0409, hN3W0418]; exact hN3W0424
      have hN3W0426 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0427 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0428 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0429 : ((42919178711 : Int) * (549755813888) - (29669147661) * (549755813888)) * (274877906944) = (6625015525) * (549755813888) * (549755813888) := by decide +kernel
      have hN3W0430 : (Li2Lean.P0.Q11Data.N3.frac (42919178711) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (29669147661) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (6625015525) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0426  hN3W0427 hN3W0428 hN3W0429
      have hN3W0431 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0432 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0433 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0434 : ((42919178715 : Int) * (68719476736) - (3708643451) * (549755813888)) * (549755813888) = (13250031107) * (549755813888) * (68719476736) := by decide +kernel
      have hN3W0435 : (Li2Lean.P0.Q11Data.N3.frac (42919178715) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (3708643451) (68719476736)) = (Li2Lean.P0.Q11Data.N3.frac (13250031107) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0431  hN3W0432 hN3W0433 hN3W0434
      have hN3W0436 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P05.g q11EdgeS005G003082P06.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (6625015525) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (13250031107) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0007, hN3W0008]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0430, hN3W0435]
      have hN3W0437 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0438 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0439 : (1030792151040000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0440 : ((80414701531 : Int) * (6625015525)) * (1030792151040000000000) = (21309945843244650751) * (93750000000) * (274877906944) := by decide +kernel
      have hN3W0441 : (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (6625015525) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (21309945843244650751) (1030792151040000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0437  hN3W0438 hN3W0439 hN3W0440
      have hN3W0442 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0443 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0444 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0445 : ((80414701531 : Int) * (13250031107)) * (51539607552000000000000) = (1065497296745870524817) * (93750000000) * (549755813888) := by decide +kernel
      have hN3W0446 : (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (13250031107) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (1065497296745870524817) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0442  hN3W0443 hN3W0444 hN3W0445
      have hN3W0447 : (0 : Int) < 1 := by decide +kernel
      have hN3W0448 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0449 : (0 : Int) * (93750000000) ≤ (80414701531) * 1 := by decide +kernel
      have hN3W0450 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0447 hN3W0448 hN3W0449
      have hN3W0451 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P05.g q11EdgeS005G003082P06.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (21309945843244650751) (1030792151040000000000)), (Li2Lean.P0.Q11Data.N3.frac (1065497296745870524817) (51539607552000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0425, hN3W0436]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0450]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0441, hN3W0446]
      have hN3W0452 : Li2Lean.P0.Q11Data.pinnedMassUnits.getD 6 0 = (374999999996 : Nat) := by decide +kernel
      have hN3W0453 : (374999999996 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (374999999996) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (374999999996)
      have hN3W0454 : (3000000000000 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (3000000000000)
      have hN3W0455 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0456 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0457 : (750000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0458 : (3000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0459 : ((374999999996 : Int) * (1)) * (750000000000) = (93749999999) * (1) * (3000000000000) := by decide +kernel
      have hN3W0460 : (Li2Lean.P0.Q11Data.N3.frac (374999999996) (1)) / (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) = (Li2Lean.P0.Q11Data.N3.frac (93749999999) (750000000000)) := Li2Lean.P0.Q11Data.N3.div hN3W0455 hN3W0458 hN3W0456 hN3W0457 hN3W0459
      have hN3W0461 : ((374999999996 : Rat) / (3000000000000 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (93749999999) (750000000000)) := by rw [hN3W0453, hN3W0454]; exact hN3W0460
      have hN3W0462 : (1 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (1) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (1)
      have hN3W0463 : (8 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (8) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (8)
      have hN3W0464 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0465 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0466 : (8 : Int) ≠ 0 := by decide +kernel
      have hN3W0467 : (8 : Int) ≠ 0 := by decide +kernel
      have hN3W0468 : ((1 : Int) * (1)) * (8) = (1) * (1) * (8) := by decide +kernel
      have hN3W0469 : (Li2Lean.P0.Q11Data.N3.frac (1) (1)) / (Li2Lean.P0.Q11Data.N3.frac (8) (1)) = (Li2Lean.P0.Q11Data.N3.frac (1) (8)) := Li2Lean.P0.Q11Data.N3.div hN3W0464 hN3W0467 hN3W0465 hN3W0466 hN3W0468
      have hN3W0470 : ((1 : Rat) / (8 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (1) (8)) := by rw [hN3W0462, hN3W0463]; exact hN3W0469
      have hN3W0471 : (750000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0472 : (8 : Int) ≠ 0 := by decide +kernel
      have hN3W0473 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0474 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0475 : ((93749999999 : Int) * (8)) * (93750000000) = (93749999999) * (750000000000) * (1) := by decide +kernel
      have hN3W0476 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (750000000000)) / (Li2Lean.P0.Q11Data.N3.frac (1) (8)) = (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) := Li2Lean.P0.Q11Data.N3.div hN3W0471 hN3W0474 hN3W0472 hN3W0473 hN3W0475
      have hN3W0477 : (Li2Lean.P0.Q11Data.q11RhoPQ 6) = (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) := by unfold Li2Lean.P0.Q11Data.q11RhoPQ Li2Lean.P0.Q11Data.q11DensityQ; rw [hN3W0452]; change ((374999999996 : Rat) / (3000000000000 : Rat)) / ((1 : Rat) / (8 : Rat)) = _; rw [hN3W0461, hN3W0470]; exact hN3W0476
      have hN3W0478 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0479 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0480 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0481 : ((3708643451 : Int) * (549755813888) - (18886056899) * (68719476736)) * (549755813888) = (10783090709) * (68719476736) * (549755813888) := by decide +kernel
      have hN3W0482 : (Li2Lean.P0.Q11Data.N3.frac (3708643451) (68719476736)) - (Li2Lean.P0.Q11Data.N3.frac (18886056899) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (10783090709) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0478  hN3W0479 hN3W0480 hN3W0481
      have hN3W0483 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0484 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0485 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0486 : ((29669147661 : Int) * (1099511627776) - (37772113789) * (549755813888)) * (1099511627776) = (21566181533) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0487 : (Li2Lean.P0.Q11Data.N3.frac (29669147661) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (37772113789) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (21566181533) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0483  hN3W0484 hN3W0485 hN3W0486
      have hN3W0488 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P06.g q11EdgeS005G003082P07.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (10783090709) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (21566181533) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0008, hN3W0009]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0482, hN3W0487]
      have hN3W0489 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0490 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0491 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0492 : ((93749999999 : Int) * (10783090709)) * (51539607552000000000000) = (1010914753957966909291) * (93750000000) * (549755813888) := by decide +kernel
      have hN3W0493 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (10783090709) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (1010914753957966909291) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0489  hN3W0490 hN3W0491 hN3W0492
      have hN3W0494 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0495 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0496 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0497 : ((93749999999 : Int) * (21566181533)) * (103079215104000000000000) = (2021829518697183818467) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0498 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (21566181533) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (2021829518697183818467) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0494  hN3W0495 hN3W0496 hN3W0497
      have hN3W0499 : (0 : Int) < 1 := by decide +kernel
      have hN3W0500 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0501 : (0 : Int) * (93750000000) ≤ (93749999999) * 1 := by decide +kernel
      have hN3W0502 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0499 hN3W0500 hN3W0501
      have hN3W0503 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P06.g q11EdgeS005G003082P07.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1010914753957966909291) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (2021829518697183818467) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0477, hN3W0488]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0502]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0493, hN3W0498]
      have hN3W0504 : Li2Lean.P0.Q11Data.pinnedMassUnits.getD 7 0 = (374999999996 : Nat) := by decide +kernel
      have hN3W0505 : (374999999996 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (374999999996) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (374999999996)
      have hN3W0506 : (3000000000000 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (3000000000000)
      have hN3W0507 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0508 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0509 : (750000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0510 : (3000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0511 : ((374999999996 : Int) * (1)) * (750000000000) = (93749999999) * (1) * (3000000000000) := by decide +kernel
      have hN3W0512 : (Li2Lean.P0.Q11Data.N3.frac (374999999996) (1)) / (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) = (Li2Lean.P0.Q11Data.N3.frac (93749999999) (750000000000)) := Li2Lean.P0.Q11Data.N3.div hN3W0507 hN3W0510 hN3W0508 hN3W0509 hN3W0511
      have hN3W0513 : ((374999999996 : Rat) / (3000000000000 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (93749999999) (750000000000)) := by rw [hN3W0505, hN3W0506]; exact hN3W0512
      have hN3W0514 : (1 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (1) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (1)
      have hN3W0515 : (8 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (8) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (8)
      have hN3W0516 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0517 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0518 : (8 : Int) ≠ 0 := by decide +kernel
      have hN3W0519 : (8 : Int) ≠ 0 := by decide +kernel
      have hN3W0520 : ((1 : Int) * (1)) * (8) = (1) * (1) * (8) := by decide +kernel
      have hN3W0521 : (Li2Lean.P0.Q11Data.N3.frac (1) (1)) / (Li2Lean.P0.Q11Data.N3.frac (8) (1)) = (Li2Lean.P0.Q11Data.N3.frac (1) (8)) := Li2Lean.P0.Q11Data.N3.div hN3W0516 hN3W0519 hN3W0517 hN3W0518 hN3W0520
      have hN3W0522 : ((1 : Rat) / (8 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (1) (8)) := by rw [hN3W0514, hN3W0515]; exact hN3W0521
      have hN3W0523 : (750000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0524 : (8 : Int) ≠ 0 := by decide +kernel
      have hN3W0525 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0526 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0527 : ((93749999999 : Int) * (8)) * (93750000000) = (93749999999) * (750000000000) * (1) := by decide +kernel
      have hN3W0528 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (750000000000)) / (Li2Lean.P0.Q11Data.N3.frac (1) (8)) = (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) := Li2Lean.P0.Q11Data.N3.div hN3W0523 hN3W0526 hN3W0524 hN3W0525 hN3W0527
      have hN3W0529 : (Li2Lean.P0.Q11Data.q11RhoPQ 7) = (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) := by unfold Li2Lean.P0.Q11Data.q11RhoPQ Li2Lean.P0.Q11Data.q11DensityQ; rw [hN3W0504]; change ((374999999996 : Rat) / (3000000000000 : Rat)) / ((1 : Rat) / (8 : Rat)) = _; rw [hN3W0513, hN3W0522]; exact hN3W0528
      have hN3W0530 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0531 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0532 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0533 : ((37772113789 : Int) * (274877906944) - (4962212335) * (1099511627776)) * (1099511627776) = (17923264449) * (1099511627776) * (274877906944) := by decide +kernel
      have hN3W0534 : (Li2Lean.P0.Q11Data.N3.frac (37772113789) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (4962212335) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (17923264449) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0530  hN3W0531 hN3W0532 hN3W0533
      have hN3W0535 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0536 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0537 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0538 : ((18886056899 : Int) * (137438953472) - (2481106167) * (549755813888)) * (549755813888) = (8961632231) * (549755813888) * (137438953472) := by decide +kernel
      have hN3W0539 : (Li2Lean.P0.Q11Data.N3.frac (18886056899) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (2481106167) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (8961632231) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0535  hN3W0536 hN3W0537 hN3W0538
      have hN3W0540 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P07.g q11EdgeS005G003082P08.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (17923264449) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (8961632231) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0009, hN3W0010]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0534, hN3W0539]
      have hN3W0541 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0542 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0543 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0544 : ((93749999999 : Int) * (17923264449)) * (34359738368000000000000) = (560102014025275578517) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0545 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (17923264449) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (560102014025275578517) (34359738368000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0541  hN3W0542 hN3W0543 hN3W0544
      have hN3W0546 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0547 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0548 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0549 : ((93749999999 : Int) * (8961632231)) * (51539607552000000000000) = (840153021647288367769) * (93750000000) * (549755813888) := by decide +kernel
      have hN3W0550 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (8961632231) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (840153021647288367769) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0546  hN3W0547 hN3W0548 hN3W0549
      have hN3W0551 : (0 : Int) < 1 := by decide +kernel
      have hN3W0552 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0553 : (0 : Int) * (93750000000) ≤ (93749999999) * 1 := by decide +kernel
      have hN3W0554 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0551 hN3W0552 hN3W0553
      have hN3W0555 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P07.g q11EdgeS005G003082P08.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (560102014025275578517) (34359738368000000000000)), (Li2Lean.P0.Q11Data.N3.frac (840153021647288367769) (51539607552000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0529, hN3W0540]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0554]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0545, hN3W0550]
      have hN3W0556 : Li2Lean.P0.Q11Data.frequencyMassUnits.getD 0 0 = (2334546252656 : Nat) := by decide +kernel
      have hN3W0557 : (2334546252656 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (2334546252656) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (2334546252656)
      have hN3W0558 : (3000000000000 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (3000000000000)
      have hN3W0559 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0560 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0561 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0562 : (3000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0563 : ((2334546252656 : Int) * (1)) * (187500000000) = (145909140791) * (1) * (3000000000000) := by decide +kernel
      have hN3W0564 : (Li2Lean.P0.Q11Data.N3.frac (2334546252656) (1)) / (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) = (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) := Li2Lean.P0.Q11Data.N3.div hN3W0559 hN3W0562 hN3W0560 hN3W0561 hN3W0563
      have hN3W0565 : ((2334546252656 : Rat) / (3000000000000 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) := by rw [hN3W0557, hN3W0558]; exact hN3W0564
      have hN3W0566 : (1 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (1) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (1)
      have hN3W0567 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0568 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0569 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0570 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0571 : ((145909140791 : Int) * (1)) * (187500000000) = (145909140791) * (187500000000) * (1) := by decide +kernel
      have hN3W0572 : (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) / (Li2Lean.P0.Q11Data.N3.frac (1) (1)) = (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) := Li2Lean.P0.Q11Data.N3.div hN3W0567 hN3W0570 hN3W0568 hN3W0569 hN3W0571
      have hN3W0573 : (Li2Lean.P0.Q11Data.q11RhoFQ 0) = (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) := by unfold Li2Lean.P0.Q11Data.q11RhoFQ Li2Lean.P0.Q11Data.q11DensityQ; rw [hN3W0556]; change ((2334546252656 : Rat) / (3000000000000 : Rat)) / (1 : Rat) = _; rw [hN3W0565, hN3W0566]; exact hN3W0572
      have hN3W0574 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0575 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0576 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0577 : ((1914959581479 : Int) * (274877906944) - (211414819657) * (1099511627776)) * (1099511627776) = (1069300302851) * (1099511627776) * (274877906944) := by decide +kernel
      have hN3W0578 : (Li2Lean.P0.Q11Data.N3.frac (1914959581479) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (211414819657) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (1069300302851) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0574  hN3W0575 hN3W0576 hN3W0577
      have hN3W0579 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0580 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0581 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0582 : ((1914959581485 : Int) * (549755813888) - (422829639311) * (1099511627776)) * (1099511627776) = (1069300302863) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0583 : (Li2Lean.P0.Q11Data.N3.frac (1914959581485) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (422829639311) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (1069300302863) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0579  hN3W0580 hN3W0581 hN3W0582
      have hN3W0584 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082F01.g q11EdgeS005G003082F00.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1069300302851) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (1069300302863) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0012, hN3W0011]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0578, hN3W0583]
      have hN3W0585 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0586 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0587 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0588 : ((145909140791 : Int) * (1069300302851)) * (206158430208000000000000) = (156020688436545497695141) * (187500000000) * (1099511627776) := by decide +kernel
      have hN3W0589 : (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) * (Li2Lean.P0.Q11Data.N3.frac (1069300302851) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (156020688436545497695141) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0585  hN3W0586 hN3W0587 hN3W0588
      have hN3W0590 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0591 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0592 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0593 : ((145909140791 : Int) * (1069300302863)) * (206158430208000000000000) = (156020688438296407384633) * (187500000000) * (1099511627776) := by decide +kernel
      have hN3W0594 : (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) * (Li2Lean.P0.Q11Data.N3.frac (1069300302863) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (156020688438296407384633) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0590  hN3W0591 hN3W0592 hN3W0593
      have hN3W0595 : (0 : Int) < 1 := by decide +kernel
      have hN3W0596 : (0 : Int) < (187500000000) := by decide +kernel
      have hN3W0597 : (0 : Int) * (187500000000) ≤ (145909140791) * 1 := by decide +kernel
      have hN3W0598 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0595 hN3W0596 hN3W0597
      have hN3W0599 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082F01.g q11EdgeS005G003082F00.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (156020688436545497695141) (206158430208000000000000)), (Li2Lean.P0.Q11Data.N3.frac (156020688438296407384633) (206158430208000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0573, hN3W0584]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0598]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0589, hN3W0594]
      have hN3W0600 : Li2Lean.P0.Q11Data.frequencyMassUnits.getD 1 0 = (652078675810 : Nat) := by decide +kernel
      have hN3W0601 : (652078675810 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (652078675810) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (652078675810)
      have hN3W0602 : (3000000000000 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (3000000000000)
      have hN3W0603 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0604 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0605 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0606 : (3000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0607 : ((652078675810 : Int) * (1)) * (300000000000) = (65207867581) * (1) * (3000000000000) := by decide +kernel
      have hN3W0608 : (Li2Lean.P0.Q11Data.N3.frac (652078675810) (1)) / (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) = (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) := Li2Lean.P0.Q11Data.N3.div hN3W0603 hN3W0606 hN3W0604 hN3W0605 hN3W0607
      have hN3W0609 : ((652078675810 : Rat) / (3000000000000 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) := by rw [hN3W0601, hN3W0602]; exact hN3W0608
      have hN3W0610 : (1 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (1) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (1)
      have hN3W0611 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0612 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0613 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0614 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0615 : ((65207867581 : Int) * (1)) * (300000000000) = (65207867581) * (300000000000) * (1) := by decide +kernel
      have hN3W0616 : (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) / (Li2Lean.P0.Q11Data.N3.frac (1) (1)) = (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) := Li2Lean.P0.Q11Data.N3.div hN3W0611 hN3W0614 hN3W0612 hN3W0613 hN3W0615
      have hN3W0617 : (Li2Lean.P0.Q11Data.q11RhoFQ 1) = (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) := by unfold Li2Lean.P0.Q11Data.q11RhoFQ Li2Lean.P0.Q11Data.q11DensityQ; rw [hN3W0600]; change ((652078675810 : Rat) / (3000000000000 : Rat)) / (1 : Rat) = _; rw [hN3W0609, hN3W0610]; exact hN3W0616
      have hN3W0618 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0619 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0620 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0621 : ((3316387094803 : Int) * (1099511627776) - (1914959581485) * (1099511627776)) * (549755813888) = (700713756659) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0622 : (Li2Lean.P0.Q11Data.N3.frac (3316387094803) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (1914959581485) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (700713756659) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0618  hN3W0619 hN3W0620 hN3W0621
      have hN3W0623 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0624 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0625 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0626 : ((1658193547405 : Int) * (1099511627776) - (1914959581479) * (549755813888)) * (1099511627776) = (1401427513331) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0627 : (Li2Lean.P0.Q11Data.N3.frac (1658193547405) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (1914959581479) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (1401427513331) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0623  hN3W0624 hN3W0625 hN3W0626
      have hN3W0628 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082F02.g q11EdgeS005G003082F01.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (700713756659) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (1401427513331) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0013, hN3W0012]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0622, hN3W0627]
      have hN3W0629 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0630 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0631 : (164926744166400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0632 : ((65207867581 : Int) * (700713756659)) * (164926744166400000000000) = (45692049856405128971879) * (300000000000) * (549755813888) := by decide +kernel
      have hN3W0633 : (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) * (Li2Lean.P0.Q11Data.N3.frac (700713756659) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (45692049856405128971879) (164926744166400000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0629  hN3W0630 hN3W0631 hN3W0632
      have hN3W0634 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0635 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0636 : (329853488332800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0637 : ((65207867581 : Int) * (1401427513331)) * (329853488332800000000000) = (91384099713657960222311) * (300000000000) * (1099511627776) := by decide +kernel
      have hN3W0638 : (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) * (Li2Lean.P0.Q11Data.N3.frac (1401427513331) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (91384099713657960222311) (329853488332800000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0634  hN3W0635 hN3W0636 hN3W0637
      have hN3W0639 : (0 : Int) < 1 := by decide +kernel
      have hN3W0640 : (0 : Int) < (300000000000) := by decide +kernel
      have hN3W0641 : (0 : Int) * (300000000000) ≤ (65207867581) * 1 := by decide +kernel
      have hN3W0642 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0639 hN3W0640 hN3W0641
      have hN3W0643 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082F02.g q11EdgeS005G003082F01.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (45692049856405128971879) (164926744166400000000000)), (Li2Lean.P0.Q11Data.N3.frac (91384099713657960222311) (329853488332800000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0617, hN3W0628]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0642]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0633, hN3W0638]
      have hN3W0644 : Li2Lean.P0.Q11Data.frequencyMassUnits.getD 2 0 = (13375071534 : Nat) := by decide +kernel
      have hN3W0645 : (13375071534 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (13375071534) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (13375071534)
      have hN3W0646 : (3000000000000 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (3000000000000)
      have hN3W0647 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0648 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0649 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0650 : (3000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0651 : ((13375071534 : Int) * (1)) * (500000000000) = (2229178589) * (1) * (3000000000000) := by decide +kernel
      have hN3W0652 : (Li2Lean.P0.Q11Data.N3.frac (13375071534) (1)) / (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) = (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) := Li2Lean.P0.Q11Data.N3.div hN3W0647 hN3W0650 hN3W0648 hN3W0649 hN3W0651
      have hN3W0653 : ((13375071534 : Rat) / (3000000000000 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) := by rw [hN3W0645, hN3W0646]; exact hN3W0652
      have hN3W0654 : (1 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (1) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (1)
      have hN3W0655 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0656 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0657 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0658 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0659 : ((2229178589 : Int) * (1)) * (500000000000) = (2229178589) * (500000000000) * (1) := by decide +kernel
      have hN3W0660 : (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) / (Li2Lean.P0.Q11Data.N3.frac (1) (1)) = (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) := Li2Lean.P0.Q11Data.N3.div hN3W0655 hN3W0658 hN3W0656 hN3W0657 hN3W0659
      have hN3W0661 : (Li2Lean.P0.Q11Data.q11RhoFQ 2) = (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) := by unfold Li2Lean.P0.Q11Data.q11RhoFQ Li2Lean.P0.Q11Data.q11DensityQ; rw [hN3W0644]; change ((13375071534 : Rat) / (3000000000000 : Rat)) / (1 : Rat) = _; rw [hN3W0653, hN3W0654]; exact hN3W0660
      have hN3W0662 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0663 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0664 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0665 : ((4979740018539 : Int) * (549755813888) - (1658193547405) * (1099511627776)) * (1099511627776) = (1663352923729) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0666 : (Li2Lean.P0.Q11Data.N3.frac (4979740018539) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (1658193547405) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (1663352923729) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0662  hN3W0663 hN3W0664 hN3W0665
      have hN3W0667 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0668 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0669 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0670 : ((4979740018557 : Int) * (1099511627776) - (3316387094803) * (1099511627776)) * (549755813888) = (831676461877) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0671 : (Li2Lean.P0.Q11Data.N3.frac (4979740018557) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (3316387094803) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (831676461877) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0667  hN3W0668 hN3W0669 hN3W0670
      have hN3W0672 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082F03.g q11EdgeS005G003082F02.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1663352923729) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (831676461877) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0014, hN3W0013]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0666, hN3W0671]
      have hN3W0673 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0674 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0675 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0676 : ((2229178589 : Int) * (1663352923729)) * (549755813888000000000000) = (3707910723527236838381) * (500000000000) * (1099511627776) := by decide +kernel
      have hN3W0677 : (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) * (Li2Lean.P0.Q11Data.N3.frac (1663352923729) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (3707910723527236838381) (549755813888000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0673  hN3W0674 hN3W0675 hN3W0676
      have hN3W0678 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0679 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0680 : (274877906944000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0681 : ((2229178589 : Int) * (831676461877)) * (274877906944000000000000) = (1853955361791483151553) * (500000000000) * (549755813888) := by decide +kernel
      have hN3W0682 : (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) * (Li2Lean.P0.Q11Data.N3.frac (831676461877) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (1853955361791483151553) (274877906944000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0678  hN3W0679 hN3W0680 hN3W0681
      have hN3W0683 : (0 : Int) < 1 := by decide +kernel
      have hN3W0684 : (0 : Int) < (500000000000) := by decide +kernel
      have hN3W0685 : (0 : Int) * (500000000000) ≤ (2229178589) * 1 := by decide +kernel
      have hN3W0686 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0683 hN3W0684 hN3W0685
      have hN3W0687 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082F03.g q11EdgeS005G003082F02.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (3707910723527236838381) (549755813888000000000000)), (Li2Lean.P0.Q11Data.N3.frac (1853955361791483151553) (274877906944000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0661, hN3W0672]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0686]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0677, hN3W0682]
      have hN3W0688 : Li2Lean.P0.Q11Data.frequencyMassUnits.getD 3 0 = (0 : Nat) := by decide +kernel
      have hN3W0689 : (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (0)
      have hN3W0690 : (3000000000000 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (3000000000000)
      have hN3W0691 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0692 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0693 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0694 : (3000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0695 : ((0 : Int) * (1)) * (1) = (0) * (1) * (3000000000000) := by decide +kernel
      have hN3W0696 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) / (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.div hN3W0691 hN3W0694 hN3W0692 hN3W0693 hN3W0695
      have hN3W0697 : ((0 : Rat) / (3000000000000 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := by rw [hN3W0689, hN3W0690]; exact hN3W0696
      have hN3W0698 : (1 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (1) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (1)
      have hN3W0699 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0700 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0701 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0702 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0703 : ((0 : Int) * (1)) * (1) = (0) * (1) * (1) := by decide +kernel
      have hN3W0704 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) / (Li2Lean.P0.Q11Data.N3.frac (1) (1)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.div hN3W0699 hN3W0702 hN3W0700 hN3W0701 hN3W0703
      have hN3W0705 : (Li2Lean.P0.Q11Data.q11RhoFQ 3) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := by unfold Li2Lean.P0.Q11Data.q11RhoFQ Li2Lean.P0.Q11Data.q11DensityQ; rw [hN3W0688]; change ((0 : Rat) / (3000000000000 : Rat)) / (1 : Rat) = _; rw [hN3W0697, hN3W0698]; exact hN3W0704
      have hN3W0706 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0707 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0708 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0709 : ((6857209656945 : Int) * (1099511627776) - (4979740018557) * (1099511627776)) * (274877906944) = (469367409597) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0710 : (Li2Lean.P0.Q11Data.N3.frac (6857209656945) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (4979740018557) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (469367409597) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0706  hN3W0707 hN3W0708 hN3W0709
      have hN3W0711 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0712 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0713 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0714 : ((3428604828477 : Int) * (1099511627776) - (4979740018539) * (549755813888)) * (1099511627776) = (1877469638415) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0715 : (Li2Lean.P0.Q11Data.N3.frac (3428604828477) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (4979740018539) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (1877469638415) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0711  hN3W0712 hN3W0713 hN3W0714
      have hN3W0716 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082F04.g q11EdgeS005G003082F03.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (469367409597) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (1877469638415) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0015, hN3W0014]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0710, hN3W0715]
      have hN3W0717 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0718 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0719 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0720 : ((0 : Int) * (469367409597)) * (1) = (0) * (1) * (274877906944) := by decide +kernel
      have hN3W0721 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (469367409597) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0717  hN3W0718 hN3W0719 hN3W0720
      have hN3W0722 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0723 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0724 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0725 : ((0 : Int) * (1877469638415)) * (1) = (0) * (1) * (1099511627776) := by decide +kernel
      have hN3W0726 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (1877469638415) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0722  hN3W0723 hN3W0724 hN3W0725
      have hN3W0727 : (0 : Int) < 1 := by decide +kernel
      have hN3W0728 : (0 : Int) < (1) := by decide +kernel
      have hN3W0729 : (0 : Int) * (1) ≤ (0) * 1 := by decide +kernel
      have hN3W0730 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0727 hN3W0728 hN3W0729
      have hN3W0731 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082F04.g q11EdgeS005G003082F03.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0705, hN3W0716]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0730]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0721, hN3W0726]
      have hN3W0732 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0733 : (134394088467252150353920000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0734 : (537576353869008601415680000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0735 : ((864964319913 : Int) * (134394088467252150353920000000000000000000000000) - (614070242176285601031605813983769013326394105413) * (1099511627776)) * (537576353869008601415680000000000000000000000000) = (-2033380152034245828446605367581907088919590093527) * (1099511627776) * (134394088467252150353920000000000000000000000000) := by decide +kernel
      have hN3W0736 : (Li2Lean.P0.Q11Data.N3.frac (864964319913) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (614070242176285601031605813983769013326394105413) (134394088467252150353920000000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-2033380152034245828446605367581907088919590093527) (537576353869008601415680000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0732  hN3W0733 hN3W0734 hN3W0735
      have hN3W0737 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0738 : (4300610830952068811325440000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0739 : (4300610830952068811325440000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0740 : ((216241079985 : Int) * (4300610830952068811325440000000000000000000000000) - (19650247742031828888993655218029576734418696843679) * (274877906944)) * (4300610830952068811325440000000000000000000000000) = (-16267041208559048948896381334353047803754634343679) * (274877906944) * (4300610830952068811325440000000000000000000000000) := by decide +kernel
      have hN3W0741 : (Li2Lean.P0.Q11Data.N3.frac (216241079985) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (19650247742031828888993655218029576734418696843679) (4300610830952068811325440000000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-16267041208559048948896381334353047803754634343679) (4300610830952068811325440000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0737  hN3W0738 hN3W0739 hN3W0740
      have hN3W0742 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P00.g q11EdgeS005G003082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082E0.g q11EdgeS005G003082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G003082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082F00.g q11EdgeS005G003082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-2033380152034245828446605367581907088919590093527) (537576353869008601415680000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-16267041208559048948896381334353047803754634343679) (4300610830952068811325440000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0064, hN3W0139]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0736, hN3W0741]
      have hN3W0743 : (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (0)
      have hN3W0744 : (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0743]; rfl
      have hN3W0745 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0746 : (4294967296000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0747 : (4294967296000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0748 : ((0 : Int) * (4294967296000000000000) + (17949186353) * (1)) * (4294967296000000000000) = (17949186353) * (1) * (4294967296000000000000) := by decide +kernel
      have hN3W0749 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (17949186353) (4294967296000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (17949186353) (4294967296000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0745  hN3W0746 hN3W0747 hN3W0748
      have hN3W0750 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0751 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0752 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0753 : ((0 : Int) * (103079215104000000000000) + (430780472591) * (1)) * (103079215104000000000000) = (430780472591) * (1) * (103079215104000000000000) := by decide +kernel
      have hN3W0754 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (430780472591) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (430780472591) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0750  hN3W0751 hN3W0752 hN3W0753
      have hN3W0755 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P00.g q11EdgeS005G003082P01.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (17949186353) (4294967296000000000000)), (Li2Lean.P0.Q11Data.N3.frac (430780472591) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0744, hN3W0191]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0749, hN3W0754]
      have hN3W0756 : (4294967296000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0757 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0758 : (4294967296000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0759 : ((17949186353 : Int) * (1) + (0) * (4294967296000000000000)) * (4294967296000000000000) = (17949186353) * (4294967296000000000000) * (1) := by decide +kernel
      have hN3W0760 : (Li2Lean.P0.Q11Data.N3.frac (17949186353) (4294967296000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (17949186353) (4294967296000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0756  hN3W0757 hN3W0758 hN3W0759
      have hN3W0761 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0762 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0763 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0764 : ((430780472591 : Int) * (1) + (0) * (103079215104000000000000)) * (103079215104000000000000) = (430780472591) * (103079215104000000000000) * (1) := by decide +kernel
      have hN3W0765 : (Li2Lean.P0.Q11Data.N3.frac (430780472591) (103079215104000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (430780472591) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0761  hN3W0762 hN3W0763 hN3W0764
      have hN3W0766 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P00.g q11EdgeS005G003082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P01.g q11EdgeS005G003082P02.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (17949186353) (4294967296000000000000)), (Li2Lean.P0.Q11Data.N3.frac (430780472591) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0755, hN3W0243]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0760, hN3W0765]
      have hN3W0767 : (4294967296000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0768 : (5497558138880000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0769 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0770 : ((17949186353 : Int) * (5497558138880000000000) + (66590312746241646637) * (4294967296000000000000)) * (137438953472000000000000) = (1664757819230415129221) * (4294967296000000000000) * (5497558138880000000000) := by decide +kernel
      have hN3W0771 : (Li2Lean.P0.Q11Data.N3.frac (17949186353) (4294967296000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (66590312746241646637) (5497558138880000000000)) = (Li2Lean.P0.Q11Data.N3.frac (1664757819230415129221) (137438953472000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0767  hN3W0768 hN3W0769 hN3W0770
      have hN3W0772 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0773 : (3298534883328000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0774 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0775 : ((430780472591 : Int) * (3298534883328000000000) + (39954187654637957987) * (103079215104000000000000)) * (137438953472000000000000) = (1664757819517622212913) * (103079215104000000000000) * (3298534883328000000000) := by decide +kernel
      have hN3W0776 : (Li2Lean.P0.Q11Data.N3.frac (430780472591) (103079215104000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (39954187654637957987) (3298534883328000000000)) = (Li2Lean.P0.Q11Data.N3.frac (1664757819517622212913) (137438953472000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0772  hN3W0773 hN3W0774 hN3W0775
      have hN3W0777 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P00.g q11EdgeS005G003082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P01.g q11EdgeS005G003082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P02.g q11EdgeS005G003082P03.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1664757819230415129221) (137438953472000000000000)), (Li2Lean.P0.Q11Data.N3.frac (1664757819517622212913) (137438953472000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0766, hN3W0295]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0771, hN3W0776]
      have hN3W0778 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0779 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0780 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0781 : ((1664757819230415129221 : Int) * (412316860416000000000000) + (8103693406665761165351) * (137438953472000000000000)) * (206158430208000000000000) = (6548983432178503276507) * (137438953472000000000000) * (412316860416000000000000) := by decide +kernel
      have hN3W0782 : (Li2Lean.P0.Q11Data.N3.frac (1664757819230415129221) (137438953472000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (8103693406665761165351) (412316860416000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (6548983432178503276507) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0778  hN3W0779 hN3W0780 hN3W0781
      have hN3W0783 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0784 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0785 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0786 : ((1664757819517622212913 : Int) * (137438953472000000000000) + (2701231136107091413861) * (137438953472000000000000)) * (68719476736000000000000) = (2182994477812356813387) * (137438953472000000000000) * (137438953472000000000000) := by decide +kernel
      have hN3W0787 : (Li2Lean.P0.Q11Data.N3.frac (1664757819517622212913) (137438953472000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (2701231136107091413861) (137438953472000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (2182994477812356813387) (68719476736000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0783  hN3W0784 hN3W0785 hN3W0786
      have hN3W0788 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P00.g q11EdgeS005G003082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P01.g q11EdgeS005G003082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P02.g q11EdgeS005G003082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P03.g q11EdgeS005G003082P04.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (6548983432178503276507) (206158430208000000000000)), (Li2Lean.P0.Q11Data.N3.frac (2182994477812356813387) (68719476736000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0777, hN3W0347]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0782, hN3W0787]
      have hN3W0789 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0790 : (8246337208320000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0791 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0792 : ((6548983432178503276507 : Int) * (8246337208320000000000) + (169319547734663571203) * (206158430208000000000000)) * (34359738368000000000000) = (1796995354257515426097) * (206158430208000000000000) * (8246337208320000000000) := by decide +kernel
      have hN3W0793 : (Li2Lean.P0.Q11Data.N3.frac (6548983432178503276507) (206158430208000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (169319547734663571203) (8246337208320000000000)) = (Li2Lean.P0.Q11Data.N3.frac (1796995354257515426097) (34359738368000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0789  hN3W0790 hN3W0791 hN3W0792
      have hN3W0794 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0795 : (8246337208320000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0796 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0797 : ((2182994477812356813387 : Int) * (8246337208320000000000) + (169319547797268577247) * (68719476736000000000000)) * (25769803776000000000000) = (1347746516046098108917) * (68719476736000000000000) * (8246337208320000000000) := by decide +kernel
      have hN3W0798 : (Li2Lean.P0.Q11Data.N3.frac (2182994477812356813387) (68719476736000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (169319547797268577247) (8246337208320000000000)) = (Li2Lean.P0.Q11Data.N3.frac (1347746516046098108917) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0794  hN3W0795 hN3W0796 hN3W0797
      have hN3W0799 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P00.g q11EdgeS005G003082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P01.g q11EdgeS005G003082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P02.g q11EdgeS005G003082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P03.g q11EdgeS005G003082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P04.g q11EdgeS005G003082P05.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1796995354257515426097) (34359738368000000000000)), (Li2Lean.P0.Q11Data.N3.frac (1347746516046098108917) (25769803776000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0788, hN3W0399]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0793, hN3W0798]
      have hN3W0800 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0801 : (1030792151040000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0802 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0803 : ((1796995354257515426097 : Int) * (1030792151040000000000) + (21309945843244650751) * (34359738368000000000000)) * (103079215104000000000000) = (7521980647097011353391) * (34359738368000000000000) * (1030792151040000000000) := by decide +kernel
      have hN3W0804 : (Li2Lean.P0.Q11Data.N3.frac (1796995354257515426097) (34359738368000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (21309945843244650751) (1030792151040000000000)) = (Li2Lean.P0.Q11Data.N3.frac (7521980647097011353391) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0800  hN3W0801 hN3W0802 hN3W0803
      have hN3W0805 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0806 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0807 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0808 : ((1347746516046098108917 : Int) * (51539607552000000000000) + (1065497296745870524817) * (25769803776000000000000)) * (51539607552000000000000) = (3760990328838066742651) * (25769803776000000000000) * (51539607552000000000000) := by decide +kernel
      have hN3W0809 : (Li2Lean.P0.Q11Data.N3.frac (1347746516046098108917) (25769803776000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1065497296745870524817) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (3760990328838066742651) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0805  hN3W0806 hN3W0807 hN3W0808
      have hN3W0810 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P00.g q11EdgeS005G003082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P01.g q11EdgeS005G003082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P02.g q11EdgeS005G003082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P03.g q11EdgeS005G003082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P04.g q11EdgeS005G003082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P05.g q11EdgeS005G003082P06.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (7521980647097011353391) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (3760990328838066742651) (51539607552000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0799, hN3W0451]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0804, hN3W0809]
      have hN3W0811 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0812 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0813 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0814 : ((7521980647097011353391 : Int) * (51539607552000000000000) + (1010914753957966909291) * (103079215104000000000000)) * (34359738368000000000000) = (3181270051670981723991) * (103079215104000000000000) * (51539607552000000000000) := by decide +kernel
      have hN3W0815 : (Li2Lean.P0.Q11Data.N3.frac (7521980647097011353391) (103079215104000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1010914753957966909291) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (3181270051670981723991) (34359738368000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0811  hN3W0812 hN3W0813 hN3W0814
      have hN3W0816 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0817 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0818 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0819 : ((3760990328838066742651 : Int) * (103079215104000000000000) + (2021829518697183818467) * (51539607552000000000000)) * (34359738368000000000000) = (3181270058791105767923) * (51539607552000000000000) * (103079215104000000000000) := by decide +kernel
      have hN3W0820 : (Li2Lean.P0.Q11Data.N3.frac (3760990328838066742651) (51539607552000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (2021829518697183818467) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (3181270058791105767923) (34359738368000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0816  hN3W0817 hN3W0818 hN3W0819
      have hN3W0821 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P00.g q11EdgeS005G003082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P01.g q11EdgeS005G003082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P02.g q11EdgeS005G003082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P03.g q11EdgeS005G003082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P04.g q11EdgeS005G003082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P05.g q11EdgeS005G003082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P06.g q11EdgeS005G003082P07.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (3181270051670981723991) (34359738368000000000000)), (Li2Lean.P0.Q11Data.N3.frac (3181270058791105767923) (34359738368000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0810, hN3W0503]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0815, hN3W0820]
      have hN3W0822 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0823 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0824 : (8589934592000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0825 : ((3181270051670981723991 : Int) * (34359738368000000000000) + (560102014025275578517) * (34359738368000000000000)) * (8589934592000000000000) = (935343016424064325627) * (34359738368000000000000) * (34359738368000000000000) := by decide +kernel
      have hN3W0826 : (Li2Lean.P0.Q11Data.N3.frac (3181270051670981723991) (34359738368000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (560102014025275578517) (34359738368000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (935343016424064325627) (8589934592000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0822  hN3W0823 hN3W0824 hN3W0825
      have hN3W0827 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0828 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0829 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0830 : ((3181270058791105767923 : Int) * (51539607552000000000000) + (840153021647288367769) * (34359738368000000000000)) * (103079215104000000000000) = (11224116219667894039307) * (34359738368000000000000) * (51539607552000000000000) := by decide +kernel
      have hN3W0831 : (Li2Lean.P0.Q11Data.N3.frac (3181270058791105767923) (34359738368000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (840153021647288367769) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (11224116219667894039307) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0827  hN3W0828 hN3W0829 hN3W0830
      have hN3W0832 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P00.g q11EdgeS005G003082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P01.g q11EdgeS005G003082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P02.g q11EdgeS005G003082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P03.g q11EdgeS005G003082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P04.g q11EdgeS005G003082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P05.g q11EdgeS005G003082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P06.g q11EdgeS005G003082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P07.g q11EdgeS005G003082P08.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (935343016424064325627) (8589934592000000000000)), (Li2Lean.P0.Q11Data.N3.frac (11224116219667894039307) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0821, hN3W0555]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0826, hN3W0831]
      have hN3W0833 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0834 : (8589934592000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0835 : (4294967296000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0836 : ((2 : Int) * (935343016424064325627)) * (4294967296000000000000) = (935343016424064325627) * (1) * (8589934592000000000000) := by decide +kernel
      have hN3W0837 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (935343016424064325627) (8589934592000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (935343016424064325627) (4294967296000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0833  hN3W0834 hN3W0835 hN3W0836
      have hN3W0838 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0839 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0840 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0841 : ((2 : Int) * (11224116219667894039307)) * (51539607552000000000000) = (11224116219667894039307) * (1) * (103079215104000000000000) := by decide +kernel
      have hN3W0842 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (11224116219667894039307) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (11224116219667894039307) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0838  hN3W0839 hN3W0840 hN3W0841
      have hN3W0843 : (0 : Int) < 1 := by decide +kernel
      have hN3W0844 : (0 : Int) < (1) := by decide +kernel
      have hN3W0845 : (0 : Int) * (1) ≤ (2) * 1 := by decide +kernel
      have hN3W0846 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0843 hN3W0844 hN3W0845
      have hN3W0847 : (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P00.g q11EdgeS005G003082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P01.g q11EdgeS005G003082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P02.g q11EdgeS005G003082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P03.g q11EdgeS005G003082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P04.g q11EdgeS005G003082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P05.g q11EdgeS005G003082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P06.g q11EdgeS005G003082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P07.g q11EdgeS005G003082P08.g)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (935343016424064325627) (4294967296000000000000)), (Li2Lean.P0.Q11Data.N3.frac (11224116219667894039307) (51539607552000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0022, hN3W0832]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0846]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0837, hN3W0842]
      have hN3W0848 : (537576353869008601415680000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0849 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0850 : (103214659942849651471810560000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0851 : ((-2033380152034245828446605367581907088919590093527 : Int) * (51539607552000000000000) - (11224116219667894039307) * (537576353869008601415680000000000000000000000000)) * (103214659942849651471810560000000000000000000000000) = (-412886718335159835776138678390775471375914569441559) * (537576353869008601415680000000000000000000000000) * (51539607552000000000000) := by decide +kernel
      have hN3W0852 : (Li2Lean.P0.Q11Data.N3.frac (-2033380152034245828446605367581907088919590093527) (537576353869008601415680000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (11224116219667894039307) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-412886718335159835776138678390775471375914569441559) (103214659942849651471810560000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0848  hN3W0849 hN3W0850 hN3W0851
      have hN3W0853 : (4300610830952068811325440000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0854 : (4294967296000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0855 : (8601221661904137622650880000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0856 : ((-16267041208559048948896381334353047803754634343679 : Int) * (4294967296000000000000) - (935343016424064325627) * (4300610830952068811325440000000000000000000000000)) * (8601221661904137622650880000000000000000000000000) = (-34407226508732019153241844051402734522093008921733) * (4300610830952068811325440000000000000000000000000) * (4294967296000000000000) := by decide +kernel
      have hN3W0857 : (Li2Lean.P0.Q11Data.N3.frac (-16267041208559048948896381334353047803754634343679) (4300610830952068811325440000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (935343016424064325627) (4294967296000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-34407226508732019153241844051402734522093008921733) (8601221661904137622650880000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0853  hN3W0854 hN3W0855 hN3W0856
      have hN3W0858 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P00.g q11EdgeS005G003082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082E0.g q11EdgeS005G003082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G003082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082F00.g q11EdgeS005G003082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P00.g q11EdgeS005G003082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P01.g q11EdgeS005G003082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P02.g q11EdgeS005G003082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P03.g q11EdgeS005G003082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P04.g q11EdgeS005G003082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P05.g q11EdgeS005G003082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P06.g q11EdgeS005G003082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P07.g q11EdgeS005G003082P08.g))))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-412886718335159835776138678390775471375914569441559) (103214659942849651471810560000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-34407226508732019153241844051402734522093008921733) (8601221661904137622650880000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0742, hN3W0847]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0852, hN3W0857]
      have hN3W0859 : (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (0)
      have hN3W0860 : (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0859]; rfl
      have hN3W0861 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0862 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0863 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0864 : ((0 : Int) * (206158430208000000000000) + (156020688436545497695141) * (1)) * (206158430208000000000000) = (156020688436545497695141) * (1) * (206158430208000000000000) := by decide +kernel
      have hN3W0865 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (156020688436545497695141) (206158430208000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (156020688436545497695141) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0861  hN3W0862 hN3W0863 hN3W0864
      have hN3W0866 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0867 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0868 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0869 : ((0 : Int) * (206158430208000000000000) + (156020688438296407384633) * (1)) * (206158430208000000000000) = (156020688438296407384633) * (1) * (206158430208000000000000) := by decide +kernel
      have hN3W0870 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (156020688438296407384633) (206158430208000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (156020688438296407384633) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0866  hN3W0867 hN3W0868 hN3W0869
      have hN3W0871 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082F01.g q11EdgeS005G003082F00.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (156020688436545497695141) (206158430208000000000000)), (Li2Lean.P0.Q11Data.N3.frac (156020688438296407384633) (206158430208000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0860, hN3W0599]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0865, hN3W0870]
      have hN3W0872 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0873 : (164926744166400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0874 : (824633720832000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0875 : ((156020688436545497695141 : Int) * (164926744166400000000000) + (45692049856405128971879) * (206158430208000000000000)) * (824633720832000000000000) = (852543003028207635639959) * (206158430208000000000000) * (164926744166400000000000) := by decide +kernel
      have hN3W0876 : (Li2Lean.P0.Q11Data.N3.frac (156020688436545497695141) (206158430208000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (45692049856405128971879) (164926744166400000000000)) = (Li2Lean.P0.Q11Data.N3.frac (852543003028207635639959) (824633720832000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0872  hN3W0873 hN3W0874 hN3W0875
      have hN3W0877 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0878 : (329853488332800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0879 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0880 : ((156020688438296407384633 : Int) * (329853488332800000000000) + (91384099713657960222311) * (206158430208000000000000)) * (549755813888000000000000) = (568362002024887020062873) * (206158430208000000000000) * (329853488332800000000000) := by decide +kernel
      have hN3W0881 : (Li2Lean.P0.Q11Data.N3.frac (156020688438296407384633) (206158430208000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (91384099713657960222311) (329853488332800000000000)) = (Li2Lean.P0.Q11Data.N3.frac (568362002024887020062873) (549755813888000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0877  hN3W0878 hN3W0879 hN3W0880
      have hN3W0882 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082F01.g q11EdgeS005G003082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082F02.g q11EdgeS005G003082F01.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (852543003028207635639959) (824633720832000000000000)), (Li2Lean.P0.Q11Data.N3.frac (568362002024887020062873) (549755813888000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0871, hN3W0643]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0876, hN3W0881]
      have hN3W0883 : (824633720832000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0884 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0885 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0886 : ((852543003028207635639959 : Int) * (549755813888000000000000) + (3707910723527236838381) * (824633720832000000000000)) * (1649267441664000000000000) = (1716209738226996981795061) * (824633720832000000000000) * (549755813888000000000000) := by decide +kernel
      have hN3W0887 : (Li2Lean.P0.Q11Data.N3.frac (852543003028207635639959) (824633720832000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (3707910723527236838381) (549755813888000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (1716209738226996981795061) (1649267441664000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0883  hN3W0884 hN3W0885 hN3W0886
      have hN3W0888 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0889 : (274877906944000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0890 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0891 : ((568362002024887020062873 : Int) * (274877906944000000000000) + (1853955361791483151553) * (549755813888000000000000)) * (549755813888000000000000) = (572069912748469986365979) * (549755813888000000000000) * (274877906944000000000000) := by decide +kernel
      have hN3W0892 : (Li2Lean.P0.Q11Data.N3.frac (568362002024887020062873) (549755813888000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1853955361791483151553) (274877906944000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (572069912748469986365979) (549755813888000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0888  hN3W0889 hN3W0890 hN3W0891
      have hN3W0893 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082F01.g q11EdgeS005G003082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082F02.g q11EdgeS005G003082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082F03.g q11EdgeS005G003082F02.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1716209738226996981795061) (1649267441664000000000000)), (Li2Lean.P0.Q11Data.N3.frac (572069912748469986365979) (549755813888000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0882, hN3W0687]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0887, hN3W0892]
      have hN3W0894 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0895 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0896 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0897 : ((1716209738226996981795061 : Int) * (1) + (0) * (1649267441664000000000000)) * (1649267441664000000000000) = (1716209738226996981795061) * (1649267441664000000000000) * (1) := by decide +kernel
      have hN3W0898 : (Li2Lean.P0.Q11Data.N3.frac (1716209738226996981795061) (1649267441664000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (1716209738226996981795061) (1649267441664000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0894  hN3W0895 hN3W0896 hN3W0897
      have hN3W0899 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0900 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0901 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0902 : ((572069912748469986365979 : Int) * (1) + (0) * (549755813888000000000000)) * (549755813888000000000000) = (572069912748469986365979) * (549755813888000000000000) * (1) := by decide +kernel
      have hN3W0903 : (Li2Lean.P0.Q11Data.N3.frac (572069912748469986365979) (549755813888000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (572069912748469986365979) (549755813888000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0899  hN3W0900 hN3W0901 hN3W0902
      have hN3W0904 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082F01.g q11EdgeS005G003082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082F02.g q11EdgeS005G003082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082F03.g q11EdgeS005G003082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082F04.g q11EdgeS005G003082F03.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1716209738226996981795061) (1649267441664000000000000)), (Li2Lean.P0.Q11Data.N3.frac (572069912748469986365979) (549755813888000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0893, hN3W0731]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0898, hN3W0903]
      have hN3W0905 : (103214659942849651471810560000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0906 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0907 : (3302869118171188847097937920000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0908 : ((-412886718335159835776138678390775471375914569441559 : Int) * (549755813888000000000000) - (572069912748469986365979) * (103214659942849651471810560000000000000000000000000)) * (3302869118171188847097937920000000000000000000000000) = (-16649304620791238741401042458425699105229384630333013) * (103214659942849651471810560000000000000000000000000) * (549755813888000000000000) := by decide +kernel
      have hN3W0909 : (Li2Lean.P0.Q11Data.N3.frac (-412886718335159835776138678390775471375914569441559) (103214659942849651471810560000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (572069912748469986365979) (549755813888000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-16649304620791238741401042458425699105229384630333013) (3302869118171188847097937920000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0905  hN3W0906 hN3W0907 hN3W0908
      have hN3W0910 : (8601221661904137622650880000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0911 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0912 : (3302869118171188847097937920000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0913 : ((-34407226508732019153241844051402734522093008921733 : Int) * (1649267441664000000000000) - (1716209738226996981795061) * (8601221661904137622650880000000000000000000000000)) * (3302869118171188847097937920000000000000000000000000) = (-16649304613382345007945869860305804157439112154461097) * (8601221661904137622650880000000000000000000000000) * (1649267441664000000000000) := by decide +kernel
      have hN3W0914 : (Li2Lean.P0.Q11Data.N3.frac (-34407226508732019153241844051402734522093008921733) (8601221661904137622650880000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (1716209738226996981795061) (1649267441664000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-16649304613382345007945869860305804157439112154461097) (3302869118171188847097937920000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0910  hN3W0911 hN3W0912 hN3W0913
      have hN3W0915 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P00.g q11EdgeS005G003082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082E0.g q11EdgeS005G003082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G003082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082F00.g q11EdgeS005G003082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P00.g q11EdgeS005G003082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P01.g q11EdgeS005G003082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P02.g q11EdgeS005G003082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P03.g q11EdgeS005G003082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P04.g q11EdgeS005G003082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P05.g q11EdgeS005G003082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P06.g q11EdgeS005G003082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P07.g q11EdgeS005G003082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082F01.g q11EdgeS005G003082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082F02.g q11EdgeS005G003082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082F03.g q11EdgeS005G003082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082F04.g q11EdgeS005G003082F03.g)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-16649304620791238741401042458425699105229384630333013) (3302869118171188847097937920000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-16649304613382345007945869860305804157439112154461097) (3302869118171188847097937920000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0858, hN3W0904]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0909, hN3W0914]
      have hN3W0916 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0917 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0918 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0919 : ((4462013570425458314171 : Int) * (1099511627776) - (-71559737009) * (51539607552000000000000)) * (51539607552000000000000) = (7816376242722333314171) * (51539607552000000000000) * (1099511627776) := by decide +kernel
      have hN3W0920 : (Li2Lean.P0.Q11Data.N3.frac (4462013570425458314171) (51539607552000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (-71559737009) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (7816376242722333314171) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0916  hN3W0917 hN3W0918 hN3W0919
      have hN3W0921 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0922 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0923 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0924 : ((8924027140935469454039 : Int) * (1099511627776) - (-71559737089) * (103079215104000000000000)) * (103079215104000000000000) = (15632752493029219454039) * (103079215104000000000000) * (1099511627776) := by decide +kernel
      have hN3W0925 : (Li2Lean.P0.Q11Data.N3.frac (8924027140935469454039) (103079215104000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (-71559737089) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (15632752493029219454039) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0921  hN3W0922 hN3W0923 hN3W0924
      have hN3W0926 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G003082FS48.v) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (7816376242722333314171) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (15632752493029219454039) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0021, hN3W0018]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0920, hN3W0925]
      have hN3W0927 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0928 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0929 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0930 : ((2 : Int) * (7816376242722333314171)) * (25769803776000000000000) = (7816376242722333314171) * (1) * (51539607552000000000000) := by decide +kernel
      have hN3W0931 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (7816376242722333314171) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (7816376242722333314171) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0927  hN3W0928 hN3W0929 hN3W0930
      have hN3W0932 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0933 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0934 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0935 : ((2 : Int) * (15632752493029219454039)) * (51539607552000000000000) = (15632752493029219454039) * (1) * (103079215104000000000000) := by decide +kernel
      have hN3W0936 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (15632752493029219454039) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (15632752493029219454039) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0932  hN3W0933 hN3W0934 hN3W0935
      have hN3W0937 : (0 : Int) < 1 := by decide +kernel
      have hN3W0938 : (0 : Int) < (1) := by decide +kernel
      have hN3W0939 : (0 : Int) * (1) ≤ (2) * 1 := by decide +kernel
      have hN3W0940 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0937 hN3W0938 hN3W0939
      have hN3W0941 : (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G003082FS48.v)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (7816376242722333314171) (25769803776000000000000)), (Li2Lean.P0.Q11Data.N3.frac (15632752493029219454039) (51539607552000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0022, hN3W0926]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0940]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0931, hN3W0936]
      have hN3W0942 : (3302869118171188847097937920000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0943 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0944 : (3302869118171188847097937920000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0945 : ((-16649304620791238741401042458425699105229384630333013 : Int) * (51539607552000000000000) - (15632752493029219454039) * (3302869118171188847097937920000000000000000000000000)) * (3302869118171188847097937920000000000000000000000000) = (-17651115420168120113946254196290408140637158067833013) * (3302869118171188847097937920000000000000000000000000) * (51539607552000000000000) := by decide +kernel
      have hN3W0946 : (Li2Lean.P0.Q11Data.N3.frac (-16649304620791238741401042458425699105229384630333013) (3302869118171188847097937920000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (15632752493029219454039) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-17651115420168120113946254196290408140637158067833013) (3302869118171188847097937920000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0942  hN3W0943 hN3W0944 hN3W0945
      have hN3W0947 : (3302869118171188847097937920000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0948 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0949 : (1100956372723729615699312640000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0950 : ((-16649304613382345007945869860305804157439112154461097 : Int) * (25769803776000000000000) - (7816376242722333314171) * (3302869118171188847097937920000000000000000000000000)) * (1100956372723729615699312640000000000000000000000000) = (-5883705137424392391659158525331920726900823843153699) * (3302869118171188847097937920000000000000000000000000) * (25769803776000000000000) := by decide +kernel
      have hN3W0951 : (Li2Lean.P0.Q11Data.N3.frac (-16649304613382345007945869860305804157439112154461097) (3302869118171188847097937920000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (7816376242722333314171) (25769803776000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-5883705137424392391659158525331920726900823843153699) (1100956372723729615699312640000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0947  hN3W0948 hN3W0949 hN3W0950
      have hN3W0952 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P00.g q11EdgeS005G003082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082E0.g q11EdgeS005G003082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G003082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082F00.g q11EdgeS005G003082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P00.g q11EdgeS005G003082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P01.g q11EdgeS005G003082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P02.g q11EdgeS005G003082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P03.g q11EdgeS005G003082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P04.g q11EdgeS005G003082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P05.g q11EdgeS005G003082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P06.g q11EdgeS005G003082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P07.g q11EdgeS005G003082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082F01.g q11EdgeS005G003082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082F02.g q11EdgeS005G003082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082F03.g q11EdgeS005G003082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082F04.g q11EdgeS005G003082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G003082FS48.v))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-17651115420168120113946254196290408140637158067833013) (3302869118171188847097937920000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-5883705137424392391659158525331920726900823843153699) (1100956372723729615699312640000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0915, hN3W0941]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0946, hN3W0951]
      have hN3W0953 : q11EdgeS005G003082W = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-17651115420168120113946254196290408140637158067833013) (3302869118171188847097937920000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-5883705137424392391659158525331920726900823843153699) (1100956372723729615699312640000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G003082W Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      change q11QIFields082 (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P00.g q11EdgeS005G003082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082E0.g q11EdgeS005G003082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G003082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082F00.g q11EdgeS005G003082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P00.g q11EdgeS005G003082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P01.g q11EdgeS005G003082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P02.g q11EdgeS005G003082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P03.g q11EdgeS005G003082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P04.g q11EdgeS005G003082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P05.g q11EdgeS005G003082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P06.g q11EdgeS005G003082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P07.g q11EdgeS005G003082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082F01.g q11EdgeS005G003082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082F02.g q11EdgeS005G003082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082F03.g q11EdgeS005G003082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082F04.g q11EdgeS005G003082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G003082FS48.v))) q11EdgeS005G003082W
      have hN3FieldEquality : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P00.g q11EdgeS005G003082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082E0.g q11EdgeS005G003082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G003082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082F00.g q11EdgeS005G003082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P00.g q11EdgeS005G003082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P01.g q11EdgeS005G003082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P02.g q11EdgeS005G003082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P03.g q11EdgeS005G003082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P04.g q11EdgeS005G003082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P05.g q11EdgeS005G003082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P06.g q11EdgeS005G003082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082P07.g q11EdgeS005G003082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082F01.g q11EdgeS005G003082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082F02.g q11EdgeS005G003082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082F03.g q11EdgeS005G003082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G003082F04.g q11EdgeS005G003082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G003082FS48.v))) = q11EdgeS005G003082W := hN3W0952.trans hN3W0953.symm
      rw [hN3FieldEquality]
      exact ⟨rfl, rfl⟩)
theorem q11EdgeS005G003082DCore_exact : q11DIcore q11EdgeS005G003082Xp q11EdgeS005G003082Yp q11EdgeS005G003082PE q11EdgeS005G003082FE q11EdgeS005G003082E0 q11EdgeS005G003082E2 q11LiteralS005G003082FS48 = q11EdgeS005G003082D := by
  refine q11DICore082_exact q11EdgeS005G003082Xp q11EdgeS005G003082Yp q11EdgeS005G003082PE q11EdgeS005G003082FE q11EdgeS005G003082E0 q11EdgeS005G003082E2 q11LiteralS005G003082FS48 q11EdgeGlobals082L11 q11EdgeS005G003082D
    q11EdgeGlobals082L11_eq ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hBridge5 : q11EdgeS005G003082Xp = N3.frac (-2046163174913400000) (1640552837735011601) := by simp only [q11EdgeS005G003082Xp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11EdgeS005G003082Yp = N3.frac (82313400158682343371) (328110567547002320200) := by simp only [q11EdgeS005G003082Yp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11EdgeGlobals082L11.lo = N3.frac (1257187716482548928405104471) (524288000000000000000000000) := by simp only [q11EdgeGlobals082L11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11EdgeGlobals082L11.hi = N3.frac (157148464642155793327314923) (65536000000000000000000000) := by simp only [q11EdgeGlobals082L11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G003082FS48.c0 = N3.frac (-7986753938831840360217771057844642092726079523309168750871047866779616707430848508017117093399043325093118107793786790196369662662073838674106632504575665233969625790816649930002030940402856399387386979652486271338116161868118162565029057359291414584919755109577936265446019100757211496894697053715829728559443644027117377520705422023781997233188402169330126430233174544115114972840878453963300862533118536381063470427771992066065287874541245641971298789753168496676844766167502618920873581772142786641806038096128505117663941613905551124354185971848281640886565601879436791550389382659426390431701421616817767535881305882740969367995106229570052774907643660280263225226298768458456699593652028033272799696932647969203301904855091078752058998238147681892327738508289881630178486390982006041627304422265872640018142603033078716214305361893873212053617328008626925995719763199) (20870395284315095934512337319582821339425465808425662840562644094126641842339895730516880746921509550136523380919941408371171135971722083045430135287545834628056878024473413137186014564396687052455237103661511081067590954920597816173067120262008162103089143306250589879381672556515647404484361555564528435870165662659991751785479269136700080468000890027522430547326592794763236080137261887622989954080440798133810523651110382229750431043516820013834693882055509607184615481844940646660725527862397779923437345456809012985416156039820950946355319152823427605009784456947606112010245298085865391709987808601266428317193942804815434950827651119683342120641499118853244359797907734667446125276450337498294408388374481514059053205103900044512480154932918000936961687704871731522167683089905628087383330145861739073627906396826741078556164257600059062022105838199373074004280236801) := by simp only [q11LiteralS005G003082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G003082FS48.c1 = N3.frac (-33734907783731639301564122512849512211850095615436903739608868873548577733977942877537476313935542477271267933016157219209765495482468860875847295339150656776016345729907851597833490572624352182170699524335775601053179950031429542133206020870084554564805727443739294641373388240002542695001502298199805203168523285263633472994378691689118586020163742823477122434528474800742955765244032129190954585129463370513061072306599129984166978492680147028154587558661617718415608637869016214928824859739652301003579628520496877809246965327605933528438236684211659964420397183018283202840377487493177781497797847135592377403329226472934543856036531224661293885651479985432077785303499952487711778696816462603584506667087341799011133295687268477341139287846124953985966614318294904199270742876441334431568906722042803101327869909943629799111592907318925593081105646654169409151803934545089852140762128401) (34238986208334534888718670052437077412377206046847295720712230178768914088150840376275492532813038584119921725667677366160999343524010714011294147317553689237937210311262138789113506962241829337093133595440649896149223551625256674048037175879727430799616939217428043326788770092835508220140834852436665428452307345995790726635214286513539583990382961854791094964106300314994410934523934906354524515367222808144548434018334620986622462920825203682650284846030190177142001798742484699856104099665054397531607879801288427927793583402403464549175670554627998962845628497869736861782923238346712862918750937667470907659128066852628154798439081895161921582207903544491133635509118701712202192875140789593124704504396061345180592566360594802616974543142487474283473262394931048025414307768612239959395768816719289238215414082836062232899519416405808764965520518443670777705501052947089852140762128401) := by simp only [q11LiteralS005G003082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : q11LiteralS005G003082FS48.s0 = N3.frac (19281731271960925181314296257630014543099611845557965323734105396627514026992264532101460964227068964926517177328766557988140702137111897295864300510296387398296452386329012264558493746970537260512083828693932767052676924642720659056995652832045564591679907051338384622327508926294270306381075246874658875525402155683136978168914898802884010323960115427951749802391299726997672831035272184681883269302160723152512042263530318710473575107963124912361648589257552554365796506480740835056521614202826089644707430416568055573321617510291364780687912254346633752395262755205767292686074296329684347697027421246207586563734197113203073474142379646379892700503134813520231048369947818026470142256355573451467427393711814221485049906723545129167712845528511737496129652001933714352503782668892718832620930207207399774867744252991801620848805118984431061015026547552949096096000000000) (20870395284315095934512337319582821339425465808425662840562644094126641842339895730516880746921509550136523380919941408371171135971722083045430135287545834628056878024473413137186014564396687052455237103661511081067590954920597816173067120262008162103089143306250589879381672556515647404484361555564528435870165662659991751785479269136700080468000890027522430547326592794763236080137261887622989954080440798133810523651110382229750431043516820013834693882055509607184615481844940646660725527862397779923437345456809012985416156039820950946355319152823427605009784456947606112010245298085865391709987808601266428317193942804815434950827651119683342120641499118853244359797907734667446125276450337498294408388374481514059053205103900044512480154932918000936961687704871731522167683089905628087383330145861739073627906396826741078556164257600059062022105838199373074004280236801) := by simp only [q11LiteralS005G003082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge12 : q11LiteralS005G003082FS48.s1 = N3.frac (-5853560745191335786166709055952160441237356250875089676878839971815987456646142347820028356212810822891567742170956556324269999780621771364079817627680512149661674254733820227814789840237207275932886146570374663945593490748348807424201467115983514414534898606062677257560520418513284468413821158991639608929349420072556492249327339435824016980276444301394853867551726980665438835343526834680090613978284100497946592642710366050410459482928611774620330825382652957890364950399490008067103482518912201175044690507984781015012079915940786516759914369047433006023947040718709293526293639986483564550046382360978190551030372274990051114510516100605708844569546304316663005027108380004709964642518149894274189130115222069849432738310708506243392673500232667229841003495193353754378393136470193874890460246001989806929994695166199205738912107431762935891060120261680788818342383656378472398000000000) (34238986208334534888718670052437077412377206046847295720712230178768914088150840376275492532813038584119921725667677366160999343524010714011294147317553689237937210311262138789113506962241829337093133595440649896149223551625256674048037175879727430799616939217428043326788770092835508220140834852436665428452307345995790726635214286513539583990382961854791094964106300314994410934523934906354524515367222808144548434018334620986622462920825203682650284846030190177142001798742484699856104099665054397531607879801288427927793583402403464549175670554627998962845628497869736861782923238346712862918750937667470907659128066852628154798439081895161921582207903544491133635509118701712202192875140789593124704504396061345180592566360594802616974543142487474283473262394931048025414307768612239959395768816719289238215414082836062232899519416405808764965520518443670777705501052947089852140762128401) := by simp only [q11LiteralS005G003082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge13 : q11LiteralS005G003082FS48.v.lo = N3.frac (-71559737089) (1099511627776) := by simp only [q11LiteralS005G003082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge14 : q11LiteralS005G003082FS48.v.hi = N3.frac (-71559737009) (1099511627776) := by simp only [q11LiteralS005G003082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralS005G003082FS48.d.lo = N3.frac (93994356425) (274877906944) := by simp only [q11LiteralS005G003082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralS005G003082FS48.d.hi = N3.frac (375977426591) (1099511627776) := by simp only [q11LiteralS005G003082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11EdgeS005G003082P00.g.lo = N3.frac (319248515077) (1099511627776) := by simp only [q11EdgeS005G003082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11EdgeS005G003082P00.g.hi = N3.frac (319248515089) (1099511627776) := by simp only [q11EdgeS005G003082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11EdgeS005G003082P00.l.lo = N3.frac (523065456889) (1099511627776) := by simp only [q11EdgeS005G003082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11EdgeS005G003082P00.l.hi = N3.frac (1046130913791) (2199023255552) := by simp only [q11EdgeS005G003082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11EdgeS005G003082P00.a.lo = N3.frac (883363662357) (1099511627776) := by simp only [q11EdgeS005G003082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : q11EdgeS005G003082P00.a.hi = N3.frac (110420457795) (137438953472) := by simp only [q11EdgeS005G003082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11EdgeS005G003082PE.getD 0 dflt).g.lo = q11EdgeS005G003082P00.g.lo := by rfl
  have hBridge24 : (q11EdgeS005G003082PE.getD 0 dflt).g.lo = N3.frac (319248515077) (1099511627776) := hBridge23.trans hBridge17
  have hBridge25 : (q11EdgeS005G003082PE.getD 0 dflt).g.hi = q11EdgeS005G003082P00.g.hi := by rfl
  have hBridge26 : (q11EdgeS005G003082PE.getD 0 dflt).g.hi = N3.frac (319248515089) (1099511627776) := hBridge25.trans hBridge18
  have hBridge27 : (q11EdgeS005G003082PE.getD 0 dflt).l.lo = q11EdgeS005G003082P00.l.lo := by rfl
  have hBridge28 : (q11EdgeS005G003082PE.getD 0 dflt).l.lo = N3.frac (523065456889) (1099511627776) := hBridge27.trans hBridge19
  have hBridge29 : (q11EdgeS005G003082PE.getD 0 dflt).l.hi = q11EdgeS005G003082P00.l.hi := by rfl
  have hBridge30 : (q11EdgeS005G003082PE.getD 0 dflt).l.hi = N3.frac (1046130913791) (2199023255552) := hBridge29.trans hBridge20
  have hBridge31 : (q11EdgeS005G003082PE.getD 0 dflt).a.lo = q11EdgeS005G003082P00.a.lo := by rfl
  have hBridge32 : (q11EdgeS005G003082PE.getD 0 dflt).a.lo = N3.frac (883363662357) (1099511627776) := hBridge31.trans hBridge21
  have hBridge33 : (q11EdgeS005G003082PE.getD 0 dflt).a.hi = q11EdgeS005G003082P00.a.hi := by rfl
  have hBridge34 : (q11EdgeS005G003082PE.getD 0 dflt).a.hi = N3.frac (110420457795) (137438953472) := hBridge33.trans hBridge22
  have hInt35 : 0 < (1640552837735011601 : Int) := by decide +kernel
  have hInt36 : 0 < (1 : Int) := by decide +kernel
  have hInt37 : (-2046163174913400000 : Int) * 1 < (0 : Int) * 1640552837735011601 := by decide +kernel
  have hBridge38 : q11EdgeS005G003082Xp < (0 : Rat) := by simpa only [hBridge5, hBridge1] using N3.lt hInt35 hInt36 hInt37
  have hInt39 : (1640552837735011601 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (56368966283454956323804807168 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (-2046163174913400000 : Int) * (1046130913791 : Int) * (56368966283454956323804807168 : Int) = (-33446164874025764207667178125 : Int) * 1640552837735011601 * 2199023255552 := by decide +kernel
  have hBridge43 : (q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 0 dflt).l.hi) = N3.frac (-33446164874025764207667178125) (56368966283454956323804807168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge30).trans (N3.mul hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1640552837735011601 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (28184483141727478161902403584 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (-2046163174913400000 : Int) * (523065456889 : Int) * (28184483141727478161902403584 : Int) = (-16723082436805068656381446875 : Int) * 1640552837735011601 * 1099511627776 := by decide +kernel
  have hBridge48 : (q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 0 dflt).l.lo) = N3.frac (-16723082436805068656381446875) (28184483141727478161902403584) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge28).trans (N3.mul hInt44 hInt45 hInt46 hInt47)
  have hInt49 : 0 < (1 : Int) := by decide +kernel
  have hInt50 : 0 < (328110567547002320200 : Int) := by decide +kernel
  have hInt51 : (0 : Int) * 328110567547002320200 ≤ (82313400158682343371 : Int) * 1 := by decide +kernel
  have hBridge52 : (0 : Rat) ≤ q11EdgeS005G003082Yp := by simpa only [hBridge1, hBridge6] using N3.le hInt49 hInt50 hInt51
  have hInt53 : (328110567547002320200 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt56 : (82313400158682343371 : Int) * (883363662357 : Int) * (360761384214111720472350765875200 : Int) = (72712666625230899791597581185447 : Int) * 328110567547002320200 * 1099511627776 := by decide +kernel
  have hBridge57 : (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 0 dflt).a.lo) = N3.frac (72712666625230899791597581185447) (360761384214111720472350765875200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge32).trans (N3.mul hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (328110567547002320200 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (9019034605352793011808769146880 : Int) ≠ 0 := by decide +kernel
  have hInt61 : (82313400158682343371 : Int) * (110420457795 : Int) * (9019034605352793011808769146880 : Int) = (1817816665636945999801840705389 : Int) * 328110567547002320200 * 137438953472 := by decide +kernel
  have hBridge62 : (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 0 dflt).a.hi) = N3.frac (1817816665636945999801840705389) (9019034605352793011808769146880) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge34).trans (N3.mul hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (56368966283454956323804807168 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt66 : ((-33446164874025764207667178125 : Int) * 360761384214111720472350765875200 + (72712666625230899791597581185447 : Int) * 56368966283454956323804807168) * (360761384214111720472350765875200 : Int) = (-141342788568533991137472358814553 : Int) * 56368966283454956323804807168 * 360761384214111720472350765875200 := by decide +kernel
  have hBridge67 : ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 0 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 0 dflt).a.lo)) = N3.frac (-141342788568533991137472358814553) (360761384214111720472350765875200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge43 hBridge57).trans (N3.add hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (28184483141727478161902403584 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (9019034605352793011808769146880 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (9019034605352793011808769146880 : Int) ≠ 0 := by decide +kernel
  have hInt71 : ((-16723082436805068656381446875 : Int) * 9019034605352793011808769146880 + (1817816665636945999801840705389 : Int) * 28184483141727478161902403584) * (9019034605352793011808769146880 : Int) = (-3533569714140675970240222294611 : Int) * 28184483141727478161902403584 * 9019034605352793011808769146880 := by decide +kernel
  have hBridge72 : ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 0 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 0 dflt).a.hi)) = N3.frac (-3533569714140675970240222294611) (9019034605352793011808769146880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge48 hBridge62).trans (N3.add hInt68 hInt69 hInt70 hInt71)
  have hBridge73 : q11EdgeS005G003082P01.g.lo = N3.frac (32213555947) (137438953472) := by simp only [q11EdgeS005G003082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge74 : q11EdgeS005G003082P01.g.hi = N3.frac (257708447581) (1099511627776) := by simp only [q11EdgeS005G003082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge75 : q11EdgeS005G003082P01.l.lo = N3.frac (230799732189) (549755813888) := by simp only [q11EdgeS005G003082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge76 : q11EdgeS005G003082P01.l.hi = N3.frac (461599464379) (1099511627776) := by simp only [q11EdgeS005G003082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge77 : q11EdgeS005G003082P01.a.lo = N3.frac (205156189635) (274877906944) := by simp only [q11EdgeS005G003082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge78 : q11EdgeS005G003082P01.a.hi = N3.frac (410312379271) (549755813888) := by simp only [q11EdgeS005G003082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge79 : (q11EdgeS005G003082PE.getD 1 dflt).g.lo = q11EdgeS005G003082P01.g.lo := by rfl
  have hBridge80 : (q11EdgeS005G003082PE.getD 1 dflt).g.lo = N3.frac (32213555947) (137438953472) := hBridge79.trans hBridge73
  have hBridge81 : (q11EdgeS005G003082PE.getD 1 dflt).g.hi = q11EdgeS005G003082P01.g.hi := by rfl
  have hBridge82 : (q11EdgeS005G003082PE.getD 1 dflt).g.hi = N3.frac (257708447581) (1099511627776) := hBridge81.trans hBridge74
  have hBridge83 : (q11EdgeS005G003082PE.getD 1 dflt).l.lo = q11EdgeS005G003082P01.l.lo := by rfl
  have hBridge84 : (q11EdgeS005G003082PE.getD 1 dflt).l.lo = N3.frac (230799732189) (549755813888) := hBridge83.trans hBridge75
  have hBridge85 : (q11EdgeS005G003082PE.getD 1 dflt).l.hi = q11EdgeS005G003082P01.l.hi := by rfl
  have hBridge86 : (q11EdgeS005G003082PE.getD 1 dflt).l.hi = N3.frac (461599464379) (1099511627776) := hBridge85.trans hBridge76
  have hBridge87 : (q11EdgeS005G003082PE.getD 1 dflt).a.lo = q11EdgeS005G003082P01.a.lo := by rfl
  have hBridge88 : (q11EdgeS005G003082PE.getD 1 dflt).a.lo = N3.frac (205156189635) (274877906944) := hBridge87.trans hBridge77
  have hBridge89 : (q11EdgeS005G003082PE.getD 1 dflt).a.hi = q11EdgeS005G003082P01.a.hi := by rfl
  have hBridge90 : (q11EdgeS005G003082PE.getD 1 dflt).a.hi = N3.frac (410312379271) (549755813888) := hBridge89.trans hBridge78
  have hInt91 : (1640552837735011601 : Int) ≠ 0 := by decide +kernel
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (28184483141727478161902403584 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-2046163174913400000 : Int) * (461599464379 : Int) * (28184483141727478161902403584 : Int) = (-14757934774563430151715290625 : Int) * 1640552837735011601 * 1099511627776 := by decide +kernel
  have hBridge95 : (q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 1 dflt).l.hi) = N3.frac (-14757934774563430151715290625) (28184483141727478161902403584) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge86).trans (N3.mul hInt91 hInt92 hInt93 hInt94)
  have hInt96 : (1640552837735011601 : Int) ≠ 0 := by decide +kernel
  have hInt97 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (14092241570863739080951201792 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-2046163174913400000 : Int) * (230799732189 : Int) * (14092241570863739080951201792 : Int) = (-7378967387265729426053634375 : Int) * 1640552837735011601 * 549755813888 := by decide +kernel
  have hBridge100 : (q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 1 dflt).l.lo) = N3.frac (-7378967387265729426053634375) (14092241570863739080951201792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge84).trans (N3.mul hInt96 hInt97 hInt98 hInt99)
  have hInt101 : (328110567547002320200 : Int) ≠ 0 := by decide +kernel
  have hInt102 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (18038069210705586023617538293760 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (82313400158682343371 : Int) * (205156189635 : Int) * (18038069210705586023617538293760 : Int) = (3377420706491254785669412231917 : Int) * 328110567547002320200 * 274877906944 := by decide +kernel
  have hBridge105 : (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 1 dflt).a.lo) = N3.frac (3377420706491254785669412231917) (18038069210705586023617538293760) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge88).trans (N3.mul hInt101 hInt102 hInt103 hInt104)
  have hInt106 : (328110567547002320200 : Int) ≠ 0 := by decide +kernel
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (180380692107055860236175382937600 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (82313400158682343371 : Int) * (410312379271 : Int) * (180380692107055860236175382937600 : Int) = (33774207064994861256852804662541 : Int) * 328110567547002320200 * 549755813888 := by decide +kernel
  have hBridge110 : (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 1 dflt).a.hi) = N3.frac (33774207064994861256852804662541) (180380692107055860236175382937600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge90).trans (N3.mul hInt106 hInt107 hInt108 hInt109)
  have hInt111 : (28184483141727478161902403584 : Int) ≠ 0 := by decide +kernel
  have hInt112 : (18038069210705586023617538293760 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (18038069210705586023617538293760 : Int) ≠ 0 := by decide +kernel
  have hInt114 : ((-14757934774563430151715290625 : Int) * 18038069210705586023617538293760 + (3377420706491254785669412231917 : Int) * 28184483141727478161902403584) * (18038069210705586023617538293760 : Int) = (-6067657549229340511428373768083 : Int) * 28184483141727478161902403584 * 18038069210705586023617538293760 := by decide +kernel
  have hBridge115 : ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 1 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 1 dflt).a.lo)) = N3.frac (-6067657549229340511428373768083) (18038069210705586023617538293760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge95 hBridge105).trans (N3.add hInt111 hInt112 hInt113 hInt114)
  have hInt116 : (14092241570863739080951201792 : Int) ≠ 0 := by decide +kernel
  have hInt117 : (180380692107055860236175382937600 : Int) ≠ 0 := by decide +kernel
  have hInt118 : (180380692107055860236175382937600 : Int) ≠ 0 := by decide +kernel
  have hInt119 : ((-7378967387265729426053634375 : Int) * 180380692107055860236175382937600 + (33774207064994861256852804662541 : Int) * 14092241570863739080951201792) * (180380692107055860236175382937600 : Int) = (-60676575492006475396633715337459 : Int) * 14092241570863739080951201792 * 180380692107055860236175382937600 := by decide +kernel
  have hBridge120 : ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 1 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 1 dflt).a.hi)) = N3.frac (-60676575492006475396633715337459) (180380692107055860236175382937600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge100 hBridge110).trans (N3.add hInt116 hInt117 hInt118 hInt119)
  have hBridge121 : q11EdgeS005G003082P02.g.lo = N3.frac (203823915463) (1099511627776) := by simp only [q11EdgeS005G003082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge122 : q11EdgeS005G003082P02.g.hi = N3.frac (203823915467) (1099511627776) := by simp only [q11EdgeS005G003082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge123 : q11EdgeS005G003082P02.l.lo = N3.frac (100184238065) (274877906944) := by simp only [q11EdgeS005G003082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge124 : q11EdgeS005G003082P02.l.hi = N3.frac (400736952261) (1099511627776) := by simp only [q11EdgeS005G003082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge125 : q11EdgeS005G003082P02.a.lo = N3.frac (750493100047) (1099511627776) := by simp only [q11EdgeS005G003082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge126 : q11EdgeS005G003082P02.a.hi = N3.frac (750493100049) (1099511627776) := by simp only [q11EdgeS005G003082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge127 : (q11EdgeS005G003082PE.getD 2 dflt).g.lo = q11EdgeS005G003082P02.g.lo := by rfl
  have hBridge128 : (q11EdgeS005G003082PE.getD 2 dflt).g.lo = N3.frac (203823915463) (1099511627776) := hBridge127.trans hBridge121
  have hBridge129 : (q11EdgeS005G003082PE.getD 2 dflt).g.hi = q11EdgeS005G003082P02.g.hi := by rfl
  have hBridge130 : (q11EdgeS005G003082PE.getD 2 dflt).g.hi = N3.frac (203823915467) (1099511627776) := hBridge129.trans hBridge122
  have hBridge131 : (q11EdgeS005G003082PE.getD 2 dflt).l.lo = q11EdgeS005G003082P02.l.lo := by rfl
  have hBridge132 : (q11EdgeS005G003082PE.getD 2 dflt).l.lo = N3.frac (100184238065) (274877906944) := hBridge131.trans hBridge123
  have hBridge133 : (q11EdgeS005G003082PE.getD 2 dflt).l.hi = q11EdgeS005G003082P02.l.hi := by rfl
  have hBridge134 : (q11EdgeS005G003082PE.getD 2 dflt).l.hi = N3.frac (400736952261) (1099511627776) := hBridge133.trans hBridge124
  have hBridge135 : (q11EdgeS005G003082PE.getD 2 dflt).a.lo = q11EdgeS005G003082P02.a.lo := by rfl
  have hBridge136 : (q11EdgeS005G003082PE.getD 2 dflt).a.lo = N3.frac (750493100047) (1099511627776) := hBridge135.trans hBridge125
  have hBridge137 : (q11EdgeS005G003082PE.getD 2 dflt).a.hi = q11EdgeS005G003082P02.a.hi := by rfl
  have hBridge138 : (q11EdgeS005G003082PE.getD 2 dflt).a.hi = N3.frac (750493100049) (1099511627776) := hBridge137.trans hBridge126
  have hInt139 : (1640552837735011601 : Int) ≠ 0 := by decide +kernel
  have hInt140 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt141 : (28184483141727478161902403584 : Int) ≠ 0 := by decide +kernel
  have hInt142 : (-2046163174913400000 : Int) * (400736952261 : Int) * (28184483141727478161902403584 : Int) = (-12812081164741990134518709375 : Int) * 1640552837735011601 * 1099511627776 := by decide +kernel
  have hBridge143 : (q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 2 dflt).l.hi) = N3.frac (-12812081164741990134518709375) (28184483141727478161902403584) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge134).trans (N3.mul hInt139 hInt140 hInt141 hInt142)
  have hInt144 : (1640552837735011601 : Int) ≠ 0 := by decide +kernel
  have hInt145 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt146 : (7046120785431869540475600896 : Int) ≠ 0 := by decide +kernel
  have hInt147 : (-2046163174913400000 : Int) * (100184238065 : Int) * (7046120785431869540475600896 : Int) = (-3203020291177504708727671875 : Int) * 1640552837735011601 * 274877906944 := by decide +kernel
  have hBridge148 : (q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 2 dflt).l.lo) = N3.frac (-3203020291177504708727671875) (7046120785431869540475600896) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge132).trans (N3.mul hInt144 hInt145 hInt146 hInt147)
  have hInt149 : (328110567547002320200 : Int) ≠ 0 := by decide +kernel
  have hInt150 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt151 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt152 : (82313400158682343371 : Int) * (750493100047 : Int) * (360761384214111720472350765875200 : Int) = (61775638860498733599224310238437 : Int) * 328110567547002320200 * 1099511627776 := by decide +kernel
  have hBridge153 : (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 2 dflt).a.lo) = N3.frac (61775638860498733599224310238437) (360761384214111720472350765875200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge136).trans (N3.mul hInt149 hInt150 hInt151 hInt152)
  have hInt154 : (328110567547002320200 : Int) ≠ 0 := by decide +kernel
  have hInt155 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt156 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt157 : (82313400158682343371 : Int) * (750493100049 : Int) * (360761384214111720472350765875200 : Int) = (61775638860663360399541674925179 : Int) * 328110567547002320200 * 1099511627776 := by decide +kernel
  have hBridge158 : (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 2 dflt).a.hi) = N3.frac (61775638860663360399541674925179) (360761384214111720472350765875200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge138).trans (N3.mul hInt154 hInt155 hInt156 hInt157)
  have hInt159 : (28184483141727478161902403584 : Int) ≠ 0 := by decide +kernel
  have hInt160 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt161 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt162 : ((-12812081164741990134518709375 : Int) * 360761384214111720472350765875200 + (61775638860498733599224310238437 : Int) * 28184483141727478161902403584) * (360761384214111720472350765875200 : Int) = (-102219000048198740122615169761563 : Int) * 28184483141727478161902403584 * 360761384214111720472350765875200 := by decide +kernel
  have hBridge163 : ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 2 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 2 dflt).a.lo)) = N3.frac (-102219000048198740122615169761563) (360761384214111720472350765875200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge143 hBridge153).trans (N3.add hInt159 hInt160 hInt161 hInt162)
  have hInt164 : (7046120785431869540475600896 : Int) ≠ 0 := by decide +kernel
  have hInt165 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt166 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt167 : ((-3203020291177504708727671875 : Int) * 360761384214111720472350765875200 + (61775638860663360399541674925179 : Int) * 7046120785431869540475600896) * (360761384214111720472350765875200 : Int) = (-102219000047624880687315125074821 : Int) * 7046120785431869540475600896 * 360761384214111720472350765875200 := by decide +kernel
  have hBridge168 : ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 2 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 2 dflt).a.hi)) = N3.frac (-102219000047624880687315125074821) (360761384214111720472350765875200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge148 hBridge158).trans (N3.add hInt164 hInt165 hInt166 hInt167)
  have hBridge169 : q11EdgeS005G003082P03.g.lo = N3.frac (4920405471) (34359738368) := by simp only [q11EdgeS005G003082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge170 : q11EdgeS005G003082P03.g.hi = N3.frac (39363243769) (274877906944) := by simp only [q11EdgeS005G003082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge171 : q11EdgeS005G003082P03.l.lo = N3.frac (170797733475) (549755813888) := by simp only [q11EdgeS005G003082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge172 : q11EdgeS005G003082P03.l.hi = N3.frac (341595466951) (1099511627776) := by simp only [q11EdgeS005G003082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge173 : q11EdgeS005G003082P03.a.lo = N3.frac (672260765105) (1099511627776) := by simp only [q11EdgeS005G003082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge174 : q11EdgeS005G003082P03.a.hi = N3.frac (672260765107) (1099511627776) := by simp only [q11EdgeS005G003082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge175 : (q11EdgeS005G003082PE.getD 3 dflt).g.lo = q11EdgeS005G003082P03.g.lo := by rfl
  have hBridge176 : (q11EdgeS005G003082PE.getD 3 dflt).g.lo = N3.frac (4920405471) (34359738368) := hBridge175.trans hBridge169
  have hBridge177 : (q11EdgeS005G003082PE.getD 3 dflt).g.hi = q11EdgeS005G003082P03.g.hi := by rfl
  have hBridge178 : (q11EdgeS005G003082PE.getD 3 dflt).g.hi = N3.frac (39363243769) (274877906944) := hBridge177.trans hBridge170
  have hBridge179 : (q11EdgeS005G003082PE.getD 3 dflt).l.lo = q11EdgeS005G003082P03.l.lo := by rfl
  have hBridge180 : (q11EdgeS005G003082PE.getD 3 dflt).l.lo = N3.frac (170797733475) (549755813888) := hBridge179.trans hBridge171
  have hBridge181 : (q11EdgeS005G003082PE.getD 3 dflt).l.hi = q11EdgeS005G003082P03.l.hi := by rfl
  have hBridge182 : (q11EdgeS005G003082PE.getD 3 dflt).l.hi = N3.frac (341595466951) (1099511627776) := hBridge181.trans hBridge172
  have hBridge183 : (q11EdgeS005G003082PE.getD 3 dflt).a.lo = q11EdgeS005G003082P03.a.lo := by rfl
  have hBridge184 : (q11EdgeS005G003082PE.getD 3 dflt).a.lo = N3.frac (672260765105) (1099511627776) := hBridge183.trans hBridge173
  have hBridge185 : (q11EdgeS005G003082PE.getD 3 dflt).a.hi = q11EdgeS005G003082P03.a.hi := by rfl
  have hBridge186 : (q11EdgeS005G003082PE.getD 3 dflt).a.hi = N3.frac (672260765107) (1099511627776) := hBridge185.trans hBridge174
  have hInt187 : (1640552837735011601 : Int) ≠ 0 := by decide +kernel
  have hInt188 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt189 : (28184483141727478161902403584 : Int) ≠ 0 := by decide +kernel
  have hInt190 : (-2046163174913400000 : Int) * (341595466951 : Int) * (28184483141727478161902403584 : Int) = (-10921251018632555656047553125 : Int) * 1640552837735011601 * 1099511627776 := by decide +kernel
  have hBridge191 : (q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 3 dflt).l.hi) = N3.frac (-10921251018632555656047553125) (28184483141727478161902403584) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge182).trans (N3.mul hInt187 hInt188 hInt189 hInt190)
  have hInt192 : (1640552837735011601 : Int) ≠ 0 := by decide +kernel
  have hInt193 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt194 : (14092241570863739080951201792 : Int) ≠ 0 := by decide +kernel
  have hInt195 : (-2046163174913400000 : Int) * (170797733475 : Int) * (14092241570863739080951201792 : Int) = (-5460625509300292178219765625 : Int) * 1640552837735011601 * 549755813888 := by decide +kernel
  have hBridge196 : (q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 3 dflt).l.lo) = N3.frac (-5460625509300292178219765625) (14092241570863739080951201792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge180).trans (N3.mul hInt192 hInt193 hInt194 hInt195)
  have hInt197 : (328110567547002320200 : Int) ≠ 0 := by decide +kernel
  have hInt198 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt199 : (72152276842822344094470153175040 : Int) ≠ 0 := by decide +kernel
  have hInt200 : (82313400158682343371 : Int) * (672260765105 : Int) * (72152276842822344094470153175040 : Int) = (11067213873813964112648556973791 : Int) * 328110567547002320200 * 1099511627776 := by decide +kernel
  have hBridge201 : (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 3 dflt).a.lo) = N3.frac (11067213873813964112648556973791) (72152276842822344094470153175040) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge184).trans (N3.mul hInt197 hInt198 hInt199 hInt200)
  have hInt202 : (328110567547002320200 : Int) ≠ 0 := by decide +kernel
  have hInt203 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt204 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt205 : (82313400158682343371 : Int) * (672260765107 : Int) * (360761384214111720472350765875200 : Int) = (55336069369234447363560149555697 : Int) * 328110567547002320200 * 1099511627776 := by decide +kernel
  have hBridge206 : (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 3 dflt).a.hi) = N3.frac (55336069369234447363560149555697) (360761384214111720472350765875200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge186).trans (N3.mul hInt202 hInt203 hInt204 hInt205)
  have hInt207 : (28184483141727478161902403584 : Int) ≠ 0 := by decide +kernel
  have hInt208 : (72152276842822344094470153175040 : Int) ≠ 0 := by decide +kernel
  have hInt209 : (72152276842822344094470153175040 : Int) ≠ 0 := by decide +kernel
  have hInt210 : ((-10921251018632555656047553125 : Int) * 72152276842822344094470153175040 + (11067213873813964112648556973791 : Int) * 28184483141727478161902403584) * (72152276842822344094470153175040 : Int) = (-16891188733885378366833179026209 : Int) * 28184483141727478161902403584 * 72152276842822344094470153175040 := by decide +kernel
  have hBridge211 : ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 3 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 3 dflt).a.lo)) = N3.frac (-16891188733885378366833179026209) (72152276842822344094470153175040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge191 hBridge201).trans (N3.add hInt207 hInt208 hInt209 hInt210)
  have hInt212 : (14092241570863739080951201792 : Int) ≠ 0 := by decide +kernel
  have hInt213 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt214 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt215 : ((-5460625509300292178219765625 : Int) * 360761384214111720472350765875200 + (55336069369234447363560149555697 : Int) * 14092241570863739080951201792) * (360761384214111720472350765875200 : Int) = (-84455943668853032398865850444303 : Int) * 14092241570863739080951201792 * 360761384214111720472350765875200 := by decide +kernel
  have hBridge216 : ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 3 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 3 dflt).a.hi)) = N3.frac (-84455943668853032398865850444303) (360761384214111720472350765875200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge196 hBridge206).trans (N3.add hInt212 hInt213 hInt214 hInt215)
  have hBridge217 : q11EdgeS005G003082P04.g.lo = N3.frac (118293183349) (1099511627776) := by simp only [q11EdgeS005G003082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge218 : q11EdgeS005G003082P04.g.hi = N3.frac (118293183353) (1099511627776) := by simp only [q11EdgeS005G003082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge219 : q11EdgeS005G003082P04.l.lo = N3.frac (285630534547) (1099511627776) := by simp only [q11EdgeS005G003082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge220 : q11EdgeS005G003082P04.l.hi = N3.frac (71407633637) (274877906944) := by simp only [q11EdgeS005G003082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge221 : q11EdgeS005G003082P04.a.lo = N3.frac (585377213463) (1099511627776) := by simp only [q11EdgeS005G003082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge222 : q11EdgeS005G003082P04.a.hi = N3.frac (585377213465) (1099511627776) := by simp only [q11EdgeS005G003082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge223 : (q11EdgeS005G003082PE.getD 4 dflt).g.lo = q11EdgeS005G003082P04.g.lo := by rfl
  have hBridge224 : (q11EdgeS005G003082PE.getD 4 dflt).g.lo = N3.frac (118293183349) (1099511627776) := hBridge223.trans hBridge217
  have hBridge225 : (q11EdgeS005G003082PE.getD 4 dflt).g.hi = q11EdgeS005G003082P04.g.hi := by rfl
  have hBridge226 : (q11EdgeS005G003082PE.getD 4 dflt).g.hi = N3.frac (118293183353) (1099511627776) := hBridge225.trans hBridge218
  have hBridge227 : (q11EdgeS005G003082PE.getD 4 dflt).l.lo = q11EdgeS005G003082P04.l.lo := by rfl
  have hBridge228 : (q11EdgeS005G003082PE.getD 4 dflt).l.lo = N3.frac (285630534547) (1099511627776) := hBridge227.trans hBridge219
  have hBridge229 : (q11EdgeS005G003082PE.getD 4 dflt).l.hi = q11EdgeS005G003082P04.l.hi := by rfl
  have hBridge230 : (q11EdgeS005G003082PE.getD 4 dflt).l.hi = N3.frac (71407633637) (274877906944) := hBridge229.trans hBridge220
  have hBridge231 : (q11EdgeS005G003082PE.getD 4 dflt).a.lo = q11EdgeS005G003082P04.a.lo := by rfl
  have hBridge232 : (q11EdgeS005G003082PE.getD 4 dflt).a.lo = N3.frac (585377213463) (1099511627776) := hBridge231.trans hBridge221
  have hBridge233 : (q11EdgeS005G003082PE.getD 4 dflt).a.hi = q11EdgeS005G003082P04.a.hi := by rfl
  have hBridge234 : (q11EdgeS005G003082PE.getD 4 dflt).a.hi = N3.frac (585377213465) (1099511627776) := hBridge233.trans hBridge222
  have hInt235 : (1640552837735011601 : Int) ≠ 0 := by decide +kernel
  have hInt236 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt237 : (7046120785431869540475600896 : Int) ≠ 0 := by decide +kernel
  have hInt238 : (-2046163174913400000 : Int) * (71407633637 : Int) * (7046120785431869540475600896 : Int) = (-2282994849308387756281809375 : Int) * 1640552837735011601 * 274877906944 := by decide +kernel
  have hBridge239 : (q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 4 dflt).l.hi) = N3.frac (-2282994849308387756281809375) (7046120785431869540475600896) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge230).trans (N3.mul hInt235 hInt236 hInt237 hInt238)
  have hInt240 : (1640552837735011601 : Int) ≠ 0 := by decide +kernel
  have hInt241 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt242 : (28184483141727478161902403584 : Int) ≠ 0 := by decide +kernel
  have hInt243 : (-2046163174913400000 : Int) * (285630534547 : Int) * (28184483141727478161902403584 : Int) = (-9131979397201579725519215625 : Int) * 1640552837735011601 * 1099511627776 := by decide +kernel
  have hBridge244 : (q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 4 dflt).l.lo) = N3.frac (-9131979397201579725519215625) (28184483141727478161902403584) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge228).trans (N3.mul hInt240 hInt241 hInt242 hInt243)
  have hInt245 : (328110567547002320200 : Int) ≠ 0 := by decide +kernel
  have hInt246 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt247 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt248 : (82313400158682343371 : Int) * (585377213463 : Int) * (360761384214111720472350765875200 : Int) = (48184388815554332188294930003773 : Int) * 328110567547002320200 * 1099511627776 := by decide +kernel
  have hBridge249 : (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 4 dflt).a.lo) = N3.frac (48184388815554332188294930003773) (360761384214111720472350765875200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge232).trans (N3.mul hInt245 hInt246 hInt247 hInt248)
  have hInt250 : (328110567547002320200 : Int) ≠ 0 := by decide +kernel
  have hInt251 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt252 : (72152276842822344094470153175040 : Int) ≠ 0 := by decide +kernel
  have hInt253 : (82313400158682343371 : Int) * (585377213465 : Int) * (72152276842822344094470153175040 : Int) = (9636877763143791797722458938103 : Int) * 328110567547002320200 * 1099511627776 := by decide +kernel
  have hBridge254 : (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 4 dflt).a.hi) = N3.frac (9636877763143791797722458938103) (72152276842822344094470153175040) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge234).trans (N3.mul hInt250 hInt251 hInt252 hInt253)
  have hInt255 : (7046120785431869540475600896 : Int) ≠ 0 := by decide +kernel
  have hInt256 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt257 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt258 : ((-2282994849308387756281809375 : Int) * 360761384214111720472350765875200 + (48184388815554332188294930003773 : Int) * 7046120785431869540475600896) * (360761384214111720472350765875200 : Int) = (-68704947469035120933333709996227 : Int) * 7046120785431869540475600896 * 360761384214111720472350765875200 := by decide +kernel
  have hBridge259 : ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 4 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 4 dflt).a.lo)) = N3.frac (-68704947469035120933333709996227) (360761384214111720472350765875200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge239 hBridge249).trans (N3.add hInt255 hInt256 hInt257 hInt258)
  have hInt260 : (28184483141727478161902403584 : Int) ≠ 0 := by decide +kernel
  have hInt261 : (72152276842822344094470153175040 : Int) ≠ 0 := by decide +kernel
  have hInt262 : (72152276842822344094470153175040 : Int) ≠ 0 := by decide +kernel
  have hInt263 : ((-9131979397201579725519215625 : Int) * 72152276842822344094470153175040 + (9636877763143791797722458938103 : Int) * 28184483141727478161902403584) * (72152276842822344094470153175040 : Int) = (-13740989493692252299606733061897 : Int) * 28184483141727478161902403584 * 72152276842822344094470153175040 := by decide +kernel
  have hBridge264 : ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 4 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 4 dflt).a.hi)) = N3.frac (-13740989493692252299606733061897) (72152276842822344094470153175040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge244 hBridge254).trans (N3.add hInt260 hInt261 hInt262 hInt263)
  have hBridge265 : q11EdgeS005G003082P05.g.lo = N3.frac (42919178711) (549755813888) := by simp only [q11EdgeS005G003082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge266 : q11EdgeS005G003082P05.g.hi = N3.frac (42919178715) (549755813888) := by simp only [q11EdgeS005G003082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge267 : q11EdgeS005G003082P05.l.lo = N3.frac (469286240811) (2199023255552) := by simp only [q11EdgeS005G003082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge268 : q11EdgeS005G003082P05.l.hi = N3.frac (234643120415) (1099511627776) := by simp only [q11EdgeS005G003082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge269 : q11EdgeS005G003082P05.a.lo = N3.frac (244798051135) (549755813888) := by simp only [q11EdgeS005G003082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge270 : q11EdgeS005G003082P05.a.hi = N3.frac (3824969549) (8589934592) := by simp only [q11EdgeS005G003082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge271 : (q11EdgeS005G003082PE.getD 5 dflt).g.lo = q11EdgeS005G003082P05.g.lo := by rfl
  have hBridge272 : (q11EdgeS005G003082PE.getD 5 dflt).g.lo = N3.frac (42919178711) (549755813888) := hBridge271.trans hBridge265
  have hBridge273 : (q11EdgeS005G003082PE.getD 5 dflt).g.hi = q11EdgeS005G003082P05.g.hi := by rfl
  have hBridge274 : (q11EdgeS005G003082PE.getD 5 dflt).g.hi = N3.frac (42919178715) (549755813888) := hBridge273.trans hBridge266
  have hBridge275 : (q11EdgeS005G003082PE.getD 5 dflt).l.lo = q11EdgeS005G003082P05.l.lo := by rfl
  have hBridge276 : (q11EdgeS005G003082PE.getD 5 dflt).l.lo = N3.frac (469286240811) (2199023255552) := hBridge275.trans hBridge267
  have hBridge277 : (q11EdgeS005G003082PE.getD 5 dflt).l.hi = q11EdgeS005G003082P05.l.hi := by rfl
  have hBridge278 : (q11EdgeS005G003082PE.getD 5 dflt).l.hi = N3.frac (234643120415) (1099511627776) := hBridge277.trans hBridge268
  have hBridge279 : (q11EdgeS005G003082PE.getD 5 dflt).a.lo = q11EdgeS005G003082P05.a.lo := by rfl
  have hBridge280 : (q11EdgeS005G003082PE.getD 5 dflt).a.lo = N3.frac (244798051135) (549755813888) := hBridge279.trans hBridge269
  have hBridge281 : (q11EdgeS005G003082PE.getD 5 dflt).a.hi = q11EdgeS005G003082P05.a.hi := by rfl
  have hBridge282 : (q11EdgeS005G003082PE.getD 5 dflt).a.hi = N3.frac (3824969549) (8589934592) := hBridge281.trans hBridge270
  have hInt283 : (1640552837735011601 : Int) ≠ 0 := by decide +kernel
  have hInt284 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt285 : (28184483141727478161902403584 : Int) ≠ 0 := by decide +kernel
  have hInt286 : (-2046163174913400000 : Int) * (234643120415 : Int) * (28184483141727478161902403584 : Int) = (-7501845503749119115579078125 : Int) * 1640552837735011601 * 1099511627776 := by decide +kernel
  have hBridge287 : (q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 5 dflt).l.hi) = N3.frac (-7501845503749119115579078125) (28184483141727478161902403584) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge278).trans (N3.mul hInt283 hInt284 hInt285 hInt286)
  have hInt288 : (1640552837735011601 : Int) ≠ 0 := by decide +kernel
  have hInt289 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt290 : (56368966283454956323804807168 : Int) ≠ 0 := by decide +kernel
  have hInt291 : (-2046163174913400000 : Int) * (469286240811 : Int) * (56368966283454956323804807168 : Int) = (-15003691006890783538605740625 : Int) * 1640552837735011601 * 2199023255552 := by decide +kernel
  have hBridge292 : (q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 5 dflt).l.lo) = N3.frac (-15003691006890783538605740625) (56368966283454956323804807168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge276).trans (N3.mul hInt288 hInt289 hInt290 hInt291)
  have hInt293 : (328110567547002320200 : Int) ≠ 0 := by decide +kernel
  have hInt294 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt295 : (36076138421411172047235076587520 : Int) ≠ 0 := by decide +kernel
  have hInt296 : (82313400158682343371 : Int) * (244798051135 : Int) * (36076138421411172047235076587520 : Int) = (4030031988228167481351137255217 : Int) * 328110567547002320200 * 549755813888 := by decide +kernel
  have hBridge297 : (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 5 dflt).a.lo) = N3.frac (4030031988228167481351137255217) (36076138421411172047235076587520) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge280).trans (N3.mul hInt293 hInt294 hInt295 hInt296)
  have hInt298 : (328110567547002320200 : Int) ≠ 0 := by decide +kernel
  have hInt299 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt300 : (2818448314172747816190240358400 : Int) ≠ 0 := by decide +kernel
  have hInt301 : (82313400158682343371 : Int) * (3824969549 : Int) * (2818448314172747816190240358400 : Int) = (314846249081611731358037009679 : Int) * 328110567547002320200 * 8589934592 := by decide +kernel
  have hBridge302 : (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 5 dflt).a.hi) = N3.frac (314846249081611731358037009679) (2818448314172747816190240358400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge282).trans (N3.mul hInt298 hInt299 hInt300 hInt301)
  have hInt303 : (28184483141727478161902403584 : Int) ≠ 0 := by decide +kernel
  have hInt304 : (36076138421411172047235076587520 : Int) ≠ 0 := by decide +kernel
  have hInt305 : (36076138421411172047235076587520 : Int) ≠ 0 := by decide +kernel
  have hInt306 : ((-7501845503749119115579078125 : Int) * 36076138421411172047235076587520 + (4030031988228167481351137255217 : Int) * 28184483141727478161902403584) * (36076138421411172047235076587520 : Int) = (-5572330256570704986590082744783 : Int) * 28184483141727478161902403584 * 36076138421411172047235076587520 := by decide +kernel
  have hBridge307 : ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 5 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 5 dflt).a.lo)) = N3.frac (-5572330256570704986590082744783) (36076138421411172047235076587520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge287 hBridge297).trans (N3.add hInt303 hInt304 hInt305 hInt306)
  have hInt308 : (56368966283454956323804807168 : Int) ≠ 0 := by decide +kernel
  have hInt309 : (2818448314172747816190240358400 : Int) ≠ 0 := by decide +kernel
  have hInt310 : (2818448314172747816190240358400 : Int) ≠ 0 := by decide +kernel
  have hInt311 : ((-15003691006890783538605740625 : Int) * 2818448314172747816190240358400 + (314846249081611731358037009679 : Int) * 56368966283454956323804807168) * (2818448314172747816190240358400 : Int) = (-435338301262927445572250021571 : Int) * 56368966283454956323804807168 * 2818448314172747816190240358400 := by decide +kernel
  have hBridge312 : ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 5 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 5 dflt).a.hi)) = N3.frac (-435338301262927445572250021571) (2818448314172747816190240358400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge292 hBridge302).trans (N3.add hInt308 hInt309 hInt310 hInt311)
  have hBridge313 : q11EdgeS005G003082P06.g.lo = N3.frac (3708643451) (68719476736) := by simp only [q11EdgeS005G003082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge314 : q11EdgeS005G003082P06.g.hi = N3.frac (29669147661) (549755813888) := by simp only [q11EdgeS005G003082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge315 : q11EdgeS005G003082P06.l.lo = N3.frac (190718875435) (1099511627776) := by simp only [q11EdgeS005G003082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge316 : q11EdgeS005G003082P06.l.hi = N3.frac (95359437843) (549755813888) := by simp only [q11EdgeS005G003082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge317 : q11EdgeS005G003082P06.a.lo = N3.frac (96288670739) (274877906944) := by simp only [q11EdgeS005G003082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge318 : q11EdgeS005G003082P06.a.hi = N3.frac (192577341479) (549755813888) := by simp only [q11EdgeS005G003082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge319 : (q11EdgeS005G003082PE.getD 6 dflt).g.lo = q11EdgeS005G003082P06.g.lo := by rfl
  have hBridge320 : (q11EdgeS005G003082PE.getD 6 dflt).g.lo = N3.frac (3708643451) (68719476736) := hBridge319.trans hBridge313
  have hBridge321 : (q11EdgeS005G003082PE.getD 6 dflt).g.hi = q11EdgeS005G003082P06.g.hi := by rfl
  have hBridge322 : (q11EdgeS005G003082PE.getD 6 dflt).g.hi = N3.frac (29669147661) (549755813888) := hBridge321.trans hBridge314
  have hBridge323 : (q11EdgeS005G003082PE.getD 6 dflt).l.lo = q11EdgeS005G003082P06.l.lo := by rfl
  have hBridge324 : (q11EdgeS005G003082PE.getD 6 dflt).l.lo = N3.frac (190718875435) (1099511627776) := hBridge323.trans hBridge315
  have hBridge325 : (q11EdgeS005G003082PE.getD 6 dflt).l.hi = q11EdgeS005G003082P06.l.hi := by rfl
  have hBridge326 : (q11EdgeS005G003082PE.getD 6 dflt).l.hi = N3.frac (95359437843) (549755813888) := hBridge325.trans hBridge316
  have hBridge327 : (q11EdgeS005G003082PE.getD 6 dflt).a.lo = q11EdgeS005G003082P06.a.lo := by rfl
  have hBridge328 : (q11EdgeS005G003082PE.getD 6 dflt).a.lo = N3.frac (96288670739) (274877906944) := hBridge327.trans hBridge317
  have hBridge329 : (q11EdgeS005G003082PE.getD 6 dflt).a.hi = q11EdgeS005G003082P06.a.hi := by rfl
  have hBridge330 : (q11EdgeS005G003082PE.getD 6 dflt).a.hi = N3.frac (192577341479) (549755813888) := hBridge329.trans hBridge318
  have hInt331 : (1640552837735011601 : Int) ≠ 0 := by decide +kernel
  have hInt332 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt333 : (14092241570863739080951201792 : Int) ≠ 0 := by decide +kernel
  have hInt334 : (-2046163174913400000 : Int) * (95359437843 : Int) * (14092241570863739080951201792 : Int) = (-3048765157731092253246815625 : Int) * 1640552837735011601 * 549755813888 := by decide +kernel
  have hBridge335 : (q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 6 dflt).l.hi) = N3.frac (-3048765157731092253246815625) (14092241570863739080951201792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge326).trans (N3.mul hInt331 hInt332 hInt333 hInt334)
  have hInt336 : (1640552837735011601 : Int) ≠ 0 := by decide +kernel
  have hInt337 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt338 : (28184483141727478161902403584 : Int) ≠ 0 := by decide +kernel
  have hInt339 : (-2046163174913400000 : Int) * (190718875435 : Int) * (28184483141727478161902403584 : Int) = (-6097530307437388304880140625 : Int) * 1640552837735011601 * 1099511627776 := by decide +kernel
  have hBridge340 : (q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 6 dflt).l.lo) = N3.frac (-6097530307437388304880140625) (28184483141727478161902403584) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge324).trans (N3.mul hInt336 hInt337 hInt338 hInt339)
  have hInt341 : (328110567547002320200 : Int) ≠ 0 := by decide +kernel
  have hInt342 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt343 : (90190346053527930118087691468800 : Int) ≠ 0 := by decide +kernel
  have hInt344 : (82313400158682343371 : Int) * (96288670739 : Int) * (90190346053527930118087691468800 : Int) = (7925847885286914512943158321169 : Int) * 328110567547002320200 * 274877906944 := by decide +kernel
  have hBridge345 : (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 6 dflt).a.lo) = N3.frac (7925847885286914512943158321169) (90190346053527930118087691468800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge328).trans (N3.mul hInt341 hInt342 hInt343 hInt344)
  have hInt346 : (328110567547002320200 : Int) ≠ 0 := by decide +kernel
  have hInt347 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt348 : (180380692107055860236175382937600 : Int) ≠ 0 := by decide +kernel
  have hInt349 : (82313400158682343371 : Int) * (192577341479 : Int) * (180380692107055860236175382937600 : Int) = (15851695770656142426044998985709 : Int) * 328110567547002320200 * 549755813888 := by decide +kernel
  have hBridge350 : (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 6 dflt).a.hi) = N3.frac (15851695770656142426044998985709) (180380692107055860236175382937600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge330).trans (N3.mul hInt346 hInt347 hInt348 hInt349)
  have hInt351 : (14092241570863739080951201792 : Int) ≠ 0 := by decide +kernel
  have hInt352 : (90190346053527930118087691468800 : Int) ≠ 0 := by decide +kernel
  have hInt353 : (90190346053527930118087691468800 : Int) ≠ 0 := by decide +kernel
  have hInt354 : ((-3048765157731092253246815625 : Int) * 90190346053527930118087691468800 + (7925847885286914512943158321169 : Int) * 14092241570863739080951201792) * (90190346053527930118087691468800 : Int) = (-11586249124192075907836461678831 : Int) * 14092241570863739080951201792 * 90190346053527930118087691468800 := by decide +kernel
  have hBridge355 : ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 6 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 6 dflt).a.lo)) = N3.frac (-11586249124192075907836461678831) (90190346053527930118087691468800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge335 hBridge345).trans (N3.add hInt351 hInt352 hInt353 hInt354)
  have hInt356 : (28184483141727478161902403584 : Int) ≠ 0 := by decide +kernel
  have hInt357 : (180380692107055860236175382937600 : Int) ≠ 0 := by decide +kernel
  have hInt358 : (180380692107055860236175382937600 : Int) ≠ 0 := by decide +kernel
  have hInt359 : ((-6097530307437388304880140625 : Int) * 180380692107055860236175382937600 + (15851695770656142426044998985709 : Int) * 28184483141727478161902403584) * (180380692107055860236175382937600 : Int) = (-23172498196943142725187901014291 : Int) * 28184483141727478161902403584 * 180380692107055860236175382937600 := by decide +kernel
  have hBridge360 : ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 6 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 6 dflt).a.hi)) = N3.frac (-23172498196943142725187901014291) (180380692107055860236175382937600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge340 hBridge350).trans (N3.add hInt356 hInt357 hInt358 hInt359)
  have hBridge361 : q11EdgeS005G003082P07.g.lo = N3.frac (37772113789) (1099511627776) := by simp only [q11EdgeS005G003082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge362 : q11EdgeS005G003082P07.g.hi = N3.frac (18886056899) (549755813888) := by simp only [q11EdgeS005G003082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge363 : q11EdgeS005G003082P07.l.lo = N3.frac (312133112223) (2199023255552) := by simp only [q11EdgeS005G003082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge364 : q11EdgeS005G003082P07.l.hi = N3.frac (39016639033) (274877906944) := by simp only [q11EdgeS005G003082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge365 : q11EdgeS005G003082P07.a.lo = N3.frac (272950158441) (1099511627776) := by simp only [q11EdgeS005G003082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge366 : q11EdgeS005G003082P07.a.hi = N3.frac (272950158443) (1099511627776) := by simp only [q11EdgeS005G003082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge367 : (q11EdgeS005G003082PE.getD 7 dflt).g.lo = q11EdgeS005G003082P07.g.lo := by rfl
  have hBridge368 : (q11EdgeS005G003082PE.getD 7 dflt).g.lo = N3.frac (37772113789) (1099511627776) := hBridge367.trans hBridge361
  have hBridge369 : (q11EdgeS005G003082PE.getD 7 dflt).g.hi = q11EdgeS005G003082P07.g.hi := by rfl
  have hBridge370 : (q11EdgeS005G003082PE.getD 7 dflt).g.hi = N3.frac (18886056899) (549755813888) := hBridge369.trans hBridge362
  have hBridge371 : (q11EdgeS005G003082PE.getD 7 dflt).l.lo = q11EdgeS005G003082P07.l.lo := by rfl
  have hBridge372 : (q11EdgeS005G003082PE.getD 7 dflt).l.lo = N3.frac (312133112223) (2199023255552) := hBridge371.trans hBridge363
  have hBridge373 : (q11EdgeS005G003082PE.getD 7 dflt).l.hi = q11EdgeS005G003082P07.l.hi := by rfl
  have hBridge374 : (q11EdgeS005G003082PE.getD 7 dflt).l.hi = N3.frac (39016639033) (274877906944) := hBridge373.trans hBridge364
  have hBridge375 : (q11EdgeS005G003082PE.getD 7 dflt).a.lo = q11EdgeS005G003082P07.a.lo := by rfl
  have hBridge376 : (q11EdgeS005G003082PE.getD 7 dflt).a.lo = N3.frac (272950158441) (1099511627776) := hBridge375.trans hBridge365
  have hBridge377 : (q11EdgeS005G003082PE.getD 7 dflt).a.hi = q11EdgeS005G003082P07.a.hi := by rfl
  have hBridge378 : (q11EdgeS005G003082PE.getD 7 dflt).a.hi = N3.frac (272950158443) (1099511627776) := hBridge377.trans hBridge366
  have hInt379 : (1640552837735011601 : Int) ≠ 0 := by decide +kernel
  have hInt380 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt381 : (7046120785431869540475600896 : Int) ≠ 0 := by decide +kernel
  have hInt382 : (-2046163174913400000 : Int) * (39016639033 : Int) * (7046120785431869540475600896 : Int) = (-1247412656222083888042846875 : Int) * 1640552837735011601 * 274877906944 := by decide +kernel
  have hBridge383 : (q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 7 dflt).l.hi) = N3.frac (-1247412656222083888042846875) (7046120785431869540475600896) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge374).trans (N3.mul hInt379 hInt380 hInt381 hInt382)
  have hInt384 : (1640552837735011601 : Int) ≠ 0 := by decide +kernel
  have hInt385 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt386 : (56368966283454956323804807168 : Int) ≠ 0 := by decide +kernel
  have hInt387 : (-2046163174913400000 : Int) * (312133112223 : Int) * (56368966283454956323804807168 : Int) = (-9979301248465847820413878125 : Int) * 1640552837735011601 * 2199023255552 := by decide +kernel
  have hBridge388 : (q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 7 dflt).l.lo) = N3.frac (-9979301248465847820413878125) (56368966283454956323804807168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge372).trans (N3.mul hInt384 hInt385 hInt386 hInt387)
  have hInt389 : (328110567547002320200 : Int) ≠ 0 := by decide +kernel
  have hInt390 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt391 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt392 : (82313400158682343371 : Int) * (272950158441 : Int) * (360761384214111720472350765875200 : Int) = (22467455615129780164903616044611 : Int) * 328110567547002320200 * 1099511627776 := by decide +kernel
  have hBridge393 : (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 7 dflt).a.lo) = N3.frac (22467455615129780164903616044611) (360761384214111720472350765875200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge376).trans (N3.mul hInt389 hInt390 hInt391 hInt392)
  have hInt394 : (328110567547002320200 : Int) ≠ 0 := by decide +kernel
  have hInt395 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt396 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt397 : (82313400158682343371 : Int) * (272950158443 : Int) * (360761384214111720472350765875200 : Int) = (22467455615294406965220980731353 : Int) * 328110567547002320200 * 1099511627776 := by decide +kernel
  have hBridge398 : (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 7 dflt).a.hi) = N3.frac (22467455615294406965220980731353) (360761384214111720472350765875200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge378).trans (N3.mul hInt394 hInt395 hInt396 hInt397)
  have hInt399 : (7046120785431869540475600896 : Int) ≠ 0 := by decide +kernel
  have hInt400 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt401 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt402 : ((-1247412656222083888042846875 : Int) * 360761384214111720472350765875200 + (22467455615129780164903616044611 : Int) * 7046120785431869540475600896) * (360761384214111720472350765875200 : Int) = (-41400072383440914902890143955389 : Int) * 7046120785431869540475600896 * 360761384214111720472350765875200 := by decide +kernel
  have hBridge403 : ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 7 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 7 dflt).a.lo)) = N3.frac (-41400072383440914902890143955389) (360761384214111720472350765875200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge383 hBridge393).trans (N3.add hInt399 hInt400 hInt401 hInt402)
  have hInt404 : (56368966283454956323804807168 : Int) ≠ 0 := by decide +kernel
  have hInt405 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt406 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt407 : ((-9979301248465847820413878125 : Int) * 360761384214111720472350765875200 + (22467455615294406965220980731353 : Int) * 56368966283454956323804807168) * (360761384214111720472350765875200 : Int) = (-41400072374887019085427839268647 : Int) * 56368966283454956323804807168 * 360761384214111720472350765875200 := by decide +kernel
  have hBridge408 : ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 7 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 7 dflt).a.hi)) = N3.frac (-41400072374887019085427839268647) (360761384214111720472350765875200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge388 hBridge398).trans (N3.add hInt404 hInt405 hInt406 hInt407)
  have hBridge409 : q11EdgeS005G003082P08.g.lo = N3.frac (2481106167) (137438953472) := by simp only [q11EdgeS005G003082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge410 : q11EdgeS005G003082P08.g.hi = N3.frac (4962212335) (274877906944) := by simp only [q11EdgeS005G003082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge411 : q11EdgeS005G003082P08.l.lo = N3.frac (265490022195) (2199023255552) := by simp only [q11EdgeS005G003082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge412 : q11EdgeS005G003082P08.l.hi = N3.frac (132745011101) (1099511627776) := by simp only [q11EdgeS005G003082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge413 : q11EdgeS005G003082P08.a.lo = N3.frac (154647745913) (1099511627776) := by simp only [q11EdgeS005G003082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge414 : q11EdgeS005G003082P08.a.hi = N3.frac (154647745915) (1099511627776) := by simp only [q11EdgeS005G003082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge415 : (q11EdgeS005G003082PE.getD 8 dflt).g.lo = q11EdgeS005G003082P08.g.lo := by rfl
  have hBridge416 : (q11EdgeS005G003082PE.getD 8 dflt).g.lo = N3.frac (2481106167) (137438953472) := hBridge415.trans hBridge409
  have hBridge417 : (q11EdgeS005G003082PE.getD 8 dflt).g.hi = q11EdgeS005G003082P08.g.hi := by rfl
  have hBridge418 : (q11EdgeS005G003082PE.getD 8 dflt).g.hi = N3.frac (4962212335) (274877906944) := hBridge417.trans hBridge410
  have hBridge419 : (q11EdgeS005G003082PE.getD 8 dflt).l.lo = q11EdgeS005G003082P08.l.lo := by rfl
  have hBridge420 : (q11EdgeS005G003082PE.getD 8 dflt).l.lo = N3.frac (265490022195) (2199023255552) := hBridge419.trans hBridge411
  have hBridge421 : (q11EdgeS005G003082PE.getD 8 dflt).l.hi = q11EdgeS005G003082P08.l.hi := by rfl
  have hBridge422 : (q11EdgeS005G003082PE.getD 8 dflt).l.hi = N3.frac (132745011101) (1099511627776) := hBridge421.trans hBridge412
  have hBridge423 : (q11EdgeS005G003082PE.getD 8 dflt).a.lo = q11EdgeS005G003082P08.a.lo := by rfl
  have hBridge424 : (q11EdgeS005G003082PE.getD 8 dflt).a.lo = N3.frac (154647745913) (1099511627776) := hBridge423.trans hBridge413
  have hBridge425 : (q11EdgeS005G003082PE.getD 8 dflt).a.hi = q11EdgeS005G003082P08.a.hi := by rfl
  have hBridge426 : (q11EdgeS005G003082PE.getD 8 dflt).a.hi = N3.frac (154647745915) (1099511627776) := hBridge425.trans hBridge414
  have hInt427 : (1640552837735011601 : Int) ≠ 0 := by decide +kernel
  have hInt428 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt429 : (28184483141727478161902403584 : Int) ≠ 0 := by decide +kernel
  have hInt430 : (-2046163174913400000 : Int) * (132745011101 : Int) * (28184483141727478161902403584 : Int) = (-4244030521380260745525834375 : Int) * 1640552837735011601 * 1099511627776 := by decide +kernel
  have hBridge431 : (q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 8 dflt).l.hi) = N3.frac (-4244030521380260745525834375) (28184483141727478161902403584) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge422).trans (N3.mul hInt427 hInt428 hInt429 hInt430)
  have hInt432 : (1640552837735011601 : Int) ≠ 0 := by decide +kernel
  have hInt433 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt434 : (56368966283454956323804807168 : Int) ≠ 0 := by decide +kernel
  have hInt435 : (-2046163174913400000 : Int) * (265490022195 : Int) * (56368966283454956323804807168 : Int) = (-8488061042536722393795515625 : Int) * 1640552837735011601 * 2199023255552 := by decide +kernel
  have hBridge436 : (q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 8 dflt).l.lo) = N3.frac (-8488061042536722393795515625) (56368966283454956323804807168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge420).trans (N3.mul hInt432 hInt433 hInt434 hInt435)
  have hInt437 : (328110567547002320200 : Int) ≠ 0 := by decide +kernel
  have hInt438 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt439 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt440 : (82313400158682343371 : Int) * (154647745913 : Int) * (360761384214111720472350765875200 : Int) = (12729581792975000918517827892723 : Int) * 328110567547002320200 * 1099511627776 := by decide +kernel
  have hBridge441 : (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 8 dflt).a.lo) = N3.frac (12729581792975000918517827892723) (360761384214111720472350765875200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge424).trans (N3.mul hInt437 hInt438 hInt439 hInt440)
  have hInt442 : (328110567547002320200 : Int) ≠ 0 := by decide +kernel
  have hInt443 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt444 : (72152276842822344094470153175040 : Int) ≠ 0 := by decide +kernel
  have hInt445 : (82313400158682343371 : Int) * (154647745915 : Int) * (72152276842822344094470153175040 : Int) = (2545916358627925543767038515893 : Int) * 328110567547002320200 * 1099511627776 := by decide +kernel
  have hBridge446 : (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 8 dflt).a.hi) = N3.frac (2545916358627925543767038515893) (72152276842822344094470153175040) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge426).trans (N3.mul hInt442 hInt443 hInt444 hInt445)
  have hInt447 : (28184483141727478161902403584 : Int) ≠ 0 := by decide +kernel
  have hInt448 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt449 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt450 : ((-4244030521380260745525834375 : Int) * 360761384214111720472350765875200 + (12729581792975000918517827892723 : Int) * 28184483141727478161902403584) * (360761384214111720472350765875200 : Int) = (-41594008880692336624212852107277 : Int) * 28184483141727478161902403584 * 360761384214111720472350765875200 := by decide +kernel
  have hBridge451 : ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 8 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 8 dflt).a.lo)) = N3.frac (-41594008880692336624212852107277) (360761384214111720472350765875200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge431 hBridge441).trans (N3.add hInt447 hInt448 hInt449 hInt450)
  have hInt452 : (56368966283454956323804807168 : Int) ≠ 0 := by decide +kernel
  have hInt453 : (72152276842822344094470153175040 : Int) ≠ 0 := by decide +kernel
  have hInt454 : (72152276842822344094470153175040 : Int) ≠ 0 := by decide +kernel
  have hInt455 : ((-8488061042536722393795515625 : Int) * 72152276842822344094470153175040 + (2545916358627925543767038515893 : Int) * 56368966283454956323804807168) * (72152276842822344094470153175040 : Int) = (-8318801775819079120291221484107 : Int) * 56368966283454956323804807168 * 72152276842822344094470153175040 := by decide +kernel
  have hBridge456 : ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 8 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 8 dflt).a.hi)) = N3.frac (-8318801775819079120291221484107) (72152276842822344094470153175040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge436 hBridge446).trans (N3.add hInt452 hInt453 hInt454 hInt455)
  have hBridge457 : q11EdgeS005G003082F00.g.lo = N3.frac (422829639311) (549755813888) := by simp only [q11EdgeS005G003082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge458 : q11EdgeS005G003082F00.g.hi = N3.frac (211414819657) (274877906944) := by simp only [q11EdgeS005G003082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge459 : q11EdgeS005G003082F00.l.lo = N3.frac (218120368831) (274877906944) := by simp only [q11EdgeS005G003082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge460 : q11EdgeS005G003082F00.l.hi = N3.frac (1744962950651) (2199023255552) := by simp only [q11EdgeS005G003082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge461 : q11EdgeS005G003082F00.a.lo = N3.frac (1144734272941) (1099511627776) := by simp only [q11EdgeS005G003082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge462 : q11EdgeS005G003082F00.a.hi = N3.frac (1144734272943) (1099511627776) := by simp only [q11EdgeS005G003082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge463 : (q11EdgeS005G003082FE.getD 0 dflt).g.lo = q11EdgeS005G003082F00.g.lo := by rfl
  have hBridge464 : (q11EdgeS005G003082FE.getD 0 dflt).g.lo = N3.frac (422829639311) (549755813888) := hBridge463.trans hBridge457
  have hBridge465 : (q11EdgeS005G003082FE.getD 0 dflt).g.hi = q11EdgeS005G003082F00.g.hi := by rfl
  have hBridge466 : (q11EdgeS005G003082FE.getD 0 dflt).g.hi = N3.frac (211414819657) (274877906944) := hBridge465.trans hBridge458
  have hBridge467 : (q11EdgeS005G003082FE.getD 0 dflt).l.lo = q11EdgeS005G003082F00.l.lo := by rfl
  have hBridge468 : (q11EdgeS005G003082FE.getD 0 dflt).l.lo = N3.frac (218120368831) (274877906944) := hBridge467.trans hBridge459
  have hBridge469 : (q11EdgeS005G003082FE.getD 0 dflt).l.hi = q11EdgeS005G003082F00.l.hi := by rfl
  have hBridge470 : (q11EdgeS005G003082FE.getD 0 dflt).l.hi = N3.frac (1744962950651) (2199023255552) := hBridge469.trans hBridge460
  have hBridge471 : (q11EdgeS005G003082FE.getD 0 dflt).a.lo = q11EdgeS005G003082F00.a.lo := by rfl
  have hBridge472 : (q11EdgeS005G003082FE.getD 0 dflt).a.lo = N3.frac (1144734272941) (1099511627776) := hBridge471.trans hBridge461
  have hBridge473 : (q11EdgeS005G003082FE.getD 0 dflt).a.hi = q11EdgeS005G003082F00.a.hi := by rfl
  have hBridge474 : (q11EdgeS005G003082FE.getD 0 dflt).a.hi = N3.frac (1144734272943) (1099511627776) := hBridge473.trans hBridge462
  have hInt475 : (1640552837735011601 : Int) ≠ 0 := by decide +kernel
  have hInt476 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt477 : (56368966283454956323804807168 : Int) ≠ 0 := by decide +kernel
  have hInt478 : (-2046163174913400000 : Int) * (1744962950651 : Int) * (56368966283454956323804807168 : Int) = (-55788733300161010709353490625 : Int) * 1640552837735011601 * 2199023255552 := by decide +kernel
  have hBridge479 : (q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 0 dflt).l.hi) = N3.frac (-55788733300161010709353490625) (56368966283454956323804807168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge470).trans (N3.mul hInt475 hInt476 hInt477 hInt478)
  have hInt480 : (1640552837735011601 : Int) ≠ 0 := by decide +kernel
  have hInt481 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt482 : (7046120785431869540475600896 : Int) ≠ 0 := by decide +kernel
  have hInt483 : (-2046163174913400000 : Int) * (218120368831 : Int) * (7046120785431869540475600896 : Int) = (-6973591662508137101316178125 : Int) * 1640552837735011601 * 274877906944 := by decide +kernel
  have hBridge484 : (q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 0 dflt).l.lo) = N3.frac (-6973591662508137101316178125) (7046120785431869540475600896) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge468).trans (N3.mul hInt480 hInt481 hInt482 hInt483)
  have hInt485 : (328110567547002320200 : Int) ≠ 0 := by decide +kernel
  have hInt486 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt487 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt488 : (82313400158682343371 : Int) * (1144734272941 : Int) * (360761384214111720472350765875200 : Int) = (94226970283950826367375796024111 : Int) * 328110567547002320200 * 1099511627776 := by decide +kernel
  have hBridge489 : (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 0 dflt).a.lo) = N3.frac (94226970283950826367375796024111) (360761384214111720472350765875200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge472).trans (N3.mul hInt485 hInt486 hInt487 hInt488)
  have hInt490 : (328110567547002320200 : Int) ≠ 0 := by decide +kernel
  have hInt491 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt492 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt493 : (82313400158682343371 : Int) * (1144734272943 : Int) * (360761384214111720472350765875200 : Int) = (94226970284115453167693160710853 : Int) * 328110567547002320200 * 1099511627776 := by decide +kernel
  have hBridge494 : (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 0 dflt).a.hi) = N3.frac (94226970284115453167693160710853) (360761384214111720472350765875200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge474).trans (N3.mul hInt490 hInt491 hInt492 hInt493)
  have hInt495 : (56368966283454956323804807168 : Int) ≠ 0 := by decide +kernel
  have hInt496 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt497 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt498 : ((-55788733300161010709353490625 : Int) * 360761384214111720472350765875200 + (94226970283950826367375796024111 : Int) * 56368966283454956323804807168) * (360761384214111720472350765875200 : Int) = (-262820922837079642172486543975889 : Int) * 56368966283454956323804807168 * 360761384214111720472350765875200 := by decide +kernel
  have hBridge499 : ((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 0 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 0 dflt).a.lo)) = N3.frac (-262820922837079642172486543975889) (360761384214111720472350765875200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge479 hBridge489).trans (N3.add hInt495 hInt496 hInt497 hInt498)
  have hInt500 : (7046120785431869540475600896 : Int) ≠ 0 := by decide +kernel
  have hInt501 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt502 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt503 : ((-6973591662508137101316178125 : Int) * 360761384214111720472350765875200 + (94226970284115453167693160710853 : Int) * 7046120785431869540475600896) * (360761384214111720472350765875200 : Int) = (-262820922836301166419695159289147 : Int) * 7046120785431869540475600896 * 360761384214111720472350765875200 := by decide +kernel
  have hBridge504 : ((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 0 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 0 dflt).a.hi)) = N3.frac (-262820922836301166419695159289147) (360761384214111720472350765875200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge484 hBridge494).trans (N3.add hInt500 hInt501 hInt502 hInt503)
  have hBridge505 : q11EdgeS005G003082F01.g.lo = N3.frac (1914959581479) (1099511627776) := by simp only [q11EdgeS005G003082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge506 : q11EdgeS005G003082F01.g.hi = N3.frac (1914959581485) (1099511627776) := by simp only [q11EdgeS005G003082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge507 : q11EdgeS005G003082F01.l.lo = N3.frac (78089421323) (68719476736) := by simp only [q11EdgeS005G003082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge508 : q11EdgeS005G003082F01.l.hi = N3.frac (1249430741169) (1099511627776) := by simp only [q11EdgeS005G003082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge509 : q11EdgeS005G003082F01.a.lo = N3.frac (661920931091) (549755813888) := by simp only [q11EdgeS005G003082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge510 : q11EdgeS005G003082F01.a.hi = N3.frac (165480232773) (137438953472) := by simp only [q11EdgeS005G003082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge511 : (q11EdgeS005G003082FE.getD 1 dflt).g.lo = q11EdgeS005G003082F01.g.lo := by rfl
  have hBridge512 : (q11EdgeS005G003082FE.getD 1 dflt).g.lo = N3.frac (1914959581479) (1099511627776) := hBridge511.trans hBridge505
  have hBridge513 : (q11EdgeS005G003082FE.getD 1 dflt).g.hi = q11EdgeS005G003082F01.g.hi := by rfl
  have hBridge514 : (q11EdgeS005G003082FE.getD 1 dflt).g.hi = N3.frac (1914959581485) (1099511627776) := hBridge513.trans hBridge506
  have hBridge515 : (q11EdgeS005G003082FE.getD 1 dflt).l.lo = q11EdgeS005G003082F01.l.lo := by rfl
  have hBridge516 : (q11EdgeS005G003082FE.getD 1 dflt).l.lo = N3.frac (78089421323) (68719476736) := hBridge515.trans hBridge507
  have hBridge517 : (q11EdgeS005G003082FE.getD 1 dflt).l.hi = q11EdgeS005G003082F01.l.hi := by rfl
  have hBridge518 : (q11EdgeS005G003082FE.getD 1 dflt).l.hi = N3.frac (1249430741169) (1099511627776) := hBridge517.trans hBridge508
  have hBridge519 : (q11EdgeS005G003082FE.getD 1 dflt).a.lo = q11EdgeS005G003082F01.a.lo := by rfl
  have hBridge520 : (q11EdgeS005G003082FE.getD 1 dflt).a.lo = N3.frac (661920931091) (549755813888) := hBridge519.trans hBridge509
  have hBridge521 : (q11EdgeS005G003082FE.getD 1 dflt).a.hi = q11EdgeS005G003082F01.a.hi := by rfl
  have hBridge522 : (q11EdgeS005G003082FE.getD 1 dflt).a.hi = N3.frac (165480232773) (137438953472) := hBridge521.trans hBridge510
  have hInt523 : (1640552837735011601 : Int) ≠ 0 := by decide +kernel
  have hInt524 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt525 : (28184483141727478161902403584 : Int) ≠ 0 := by decide +kernel
  have hInt526 : (-2046163174913400000 : Int) * (1249430741169 : Int) * (28184483141727478161902403584 : Int) = (-39945924565386930459215071875 : Int) * 1640552837735011601 * 1099511627776 := by decide +kernel
  have hBridge527 : (q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 1 dflt).l.hi) = N3.frac (-39945924565386930459215071875) (28184483141727478161902403584) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge518).trans (N3.mul hInt523 hInt524 hInt525 hInt526)
  have hInt528 : (1640552837735011601 : Int) ≠ 0 := by decide +kernel
  have hInt529 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt530 : (1761530196357967385118900224 : Int) ≠ 0 := by decide +kernel
  have hInt531 : (-2046163174913400000 : Int) * (78089421323 : Int) * (1761530196357967385118900224 : Int) = (-2496620285334684947475440625 : Int) * 1640552837735011601 * 68719476736 := by decide +kernel
  have hBridge532 : (q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 1 dflt).l.lo) = N3.frac (-2496620285334684947475440625) (1761530196357967385118900224) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge516).trans (N3.mul hInt528 hInt529 hInt530 hInt531)
  have hInt533 : (328110567547002320200 : Int) ≠ 0 := by decide +kernel
  have hInt534 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt535 : (180380692107055860236175382937600 : Int) ≠ 0 := by decide +kernel
  have hInt536 : (82313400158682343371 : Int) * (661920931091 : Int) * (180380692107055860236175382937600 : Int) = (54484962474301083871834091647761 : Int) * 328110567547002320200 * 549755813888 := by decide +kernel
  have hBridge537 : (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 1 dflt).a.lo) = N3.frac (54484962474301083871834091647761) (180380692107055860236175382937600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge520).trans (N3.mul hInt533 hInt534 hInt535 hInt536)
  have hInt538 : (328110567547002320200 : Int) ≠ 0 := by decide +kernel
  have hInt539 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt540 : (45095173026763965059043845734400 : Int) ≠ 0 := by decide +kernel
  have hInt541 : (82313400158682343371 : Int) * (165480232773 : Int) * (45095173026763965059043845734400 : Int) = (13621240618595849317998193497783 : Int) * 328110567547002320200 * 137438953472 := by decide +kernel
  have hBridge542 : (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 1 dflt).a.hi) = N3.frac (13621240618595849317998193497783) (45095173026763965059043845734400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge522).trans (N3.mul hInt538 hInt539 hInt540 hInt541)
  have hInt543 : (28184483141727478161902403584 : Int) ≠ 0 := by decide +kernel
  have hInt544 : (180380692107055860236175382937600 : Int) ≠ 0 := by decide +kernel
  have hInt545 : (180380692107055860236175382937600 : Int) ≠ 0 := by decide +kernel
  have hInt546 : ((-39945924565386930459215071875 : Int) * 180380692107055860236175382937600 + (54484962474301083871834091647761 : Int) * 28184483141727478161902403584) * (180380692107055860236175382937600 : Int) = (-201168954744175271067142368352239 : Int) * 28184483141727478161902403584 * 180380692107055860236175382937600 := by decide +kernel
  have hBridge547 : ((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 1 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 1 dflt).a.lo)) = N3.frac (-201168954744175271067142368352239) (180380692107055860236175382937600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge527 hBridge537).trans (N3.add hInt543 hInt544 hInt545 hInt546)
  have hInt548 : (1761530196357967385118900224 : Int) ≠ 0 := by decide +kernel
  have hInt549 : (45095173026763965059043845734400 : Int) ≠ 0 := by decide +kernel
  have hInt550 : (45095173026763965059043845734400 : Int) ≠ 0 := by decide +kernel
  have hInt551 : ((-2496620285334684947475440625 : Int) * 45095173026763965059043845734400 + (13621240618595849317998193497783 : Int) * 1761530196357967385118900224) * (45095173026763965059043845734400 : Int) = (-50292238685972085337373086502217 : Int) * 1761530196357967385118900224 * 45095173026763965059043845734400 := by decide +kernel
  have hBridge552 : ((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 1 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 1 dflt).a.hi)) = N3.frac (-50292238685972085337373086502217) (45095173026763965059043845734400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge532 hBridge542).trans (N3.add hInt548 hInt549 hInt550 hInt551)
  have hBridge553 : q11EdgeS005G003082F02.g.lo = N3.frac (3316387094803) (1099511627776) := by simp only [q11EdgeS005G003082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge554 : q11EdgeS005G003082F02.g.hi = N3.frac (1658193547405) (549755813888) := by simp only [q11EdgeS005G003082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge555 : q11EdgeS005G003082F02.l.lo = N3.frac (3083788192215) (2199023255552) := by simp only [q11EdgeS005G003082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge556 : q11EdgeS005G003082F02.l.hi = N3.frac (3083788192217) (2199023255552) := by simp only [q11EdgeS005G003082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge557 : q11EdgeS005G003082F02.a.lo = N3.frac (1420970267589) (1099511627776) := by simp only [q11EdgeS005G003082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge558 : q11EdgeS005G003082F02.a.hi = N3.frac (1420970267591) (1099511627776) := by simp only [q11EdgeS005G003082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge559 : (q11EdgeS005G003082FE.getD 2 dflt).g.lo = q11EdgeS005G003082F02.g.lo := by rfl
  have hBridge560 : (q11EdgeS005G003082FE.getD 2 dflt).g.lo = N3.frac (3316387094803) (1099511627776) := hBridge559.trans hBridge553
  have hBridge561 : (q11EdgeS005G003082FE.getD 2 dflt).g.hi = q11EdgeS005G003082F02.g.hi := by rfl
  have hBridge562 : (q11EdgeS005G003082FE.getD 2 dflt).g.hi = N3.frac (1658193547405) (549755813888) := hBridge561.trans hBridge554
  have hBridge563 : (q11EdgeS005G003082FE.getD 2 dflt).l.lo = q11EdgeS005G003082F02.l.lo := by rfl
  have hBridge564 : (q11EdgeS005G003082FE.getD 2 dflt).l.lo = N3.frac (3083788192215) (2199023255552) := hBridge563.trans hBridge555
  have hBridge565 : (q11EdgeS005G003082FE.getD 2 dflt).l.hi = q11EdgeS005G003082F02.l.hi := by rfl
  have hBridge566 : (q11EdgeS005G003082FE.getD 2 dflt).l.hi = N3.frac (3083788192217) (2199023255552) := hBridge565.trans hBridge556
  have hBridge567 : (q11EdgeS005G003082FE.getD 2 dflt).a.lo = q11EdgeS005G003082F02.a.lo := by rfl
  have hBridge568 : (q11EdgeS005G003082FE.getD 2 dflt).a.lo = N3.frac (1420970267589) (1099511627776) := hBridge567.trans hBridge557
  have hBridge569 : (q11EdgeS005G003082FE.getD 2 dflt).a.hi = q11EdgeS005G003082F02.a.hi := by rfl
  have hBridge570 : (q11EdgeS005G003082FE.getD 2 dflt).a.hi = N3.frac (1420970267591) (1099511627776) := hBridge569.trans hBridge558
  have hInt571 : (1640552837735011601 : Int) ≠ 0 := by decide +kernel
  have hInt572 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt573 : (56368966283454956323804807168 : Int) ≠ 0 := by decide +kernel
  have hInt574 : (-2046163174913400000 : Int) * (3083788192217 : Int) * (56368966283454956323804807168 : Int) = (-98592716221049858617640746875 : Int) * 1640552837735011601 * 2199023255552 := by decide +kernel
  have hBridge575 : (q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 2 dflt).l.hi) = N3.frac (-98592716221049858617640746875) (56368966283454956323804807168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge566).trans (N3.mul hInt571 hInt572 hInt573 hInt574)
  have hInt576 : (1640552837735011601 : Int) ≠ 0 := by decide +kernel
  have hInt577 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt578 : (56368966283454956323804807168 : Int) ≠ 0 := by decide +kernel
  have hInt579 : (-2046163174913400000 : Int) * (3083788192215 : Int) * (56368966283454956323804807168 : Int) = (-98592716220985916018424703125 : Int) * 1640552837735011601 * 2199023255552 := by decide +kernel
  have hBridge580 : (q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 2 dflt).l.lo) = N3.frac (-98592716220985916018424703125) (56368966283454956323804807168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge564).trans (N3.mul hInt576 hInt577 hInt578 hInt579)
  have hInt581 : (328110567547002320200 : Int) ≠ 0 := by decide +kernel
  have hInt582 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt583 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt584 : (82313400158682343371 : Int) * (1420970267589 : Int) * (360761384214111720472350765875200 : Int) = (116964894249643284521539450302519 : Int) * 328110567547002320200 * 1099511627776 := by decide +kernel
  have hBridge585 : (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 2 dflt).a.lo) = N3.frac (116964894249643284521539450302519) (360761384214111720472350765875200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge568).trans (N3.mul hInt581 hInt582 hInt583 hInt584)
  have hInt586 : (328110567547002320200 : Int) ≠ 0 := by decide +kernel
  have hInt587 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt588 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt589 : (82313400158682343371 : Int) * (1420970267591 : Int) * (360761384214111720472350765875200 : Int) = (116964894249807911321856814989261 : Int) * 328110567547002320200 * 1099511627776 := by decide +kernel
  have hBridge590 : (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 2 dflt).a.hi) = N3.frac (116964894249807911321856814989261) (360761384214111720472350765875200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge570).trans (N3.mul hInt586 hInt587 hInt588 hInt589)
  have hInt591 : (56368966283454956323804807168 : Int) ≠ 0 := by decide +kernel
  have hInt592 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt593 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt594 : ((-98592716221049858617640746875 : Int) * 360761384214111720472350765875200 + (116964894249643284521539450302519 : Int) * 56368966283454956323804807168) * (360761384214111720472350765875200 : Int) = (-514028489565075810631361329697481 : Int) * 56368966283454956323804807168 * 360761384214111720472350765875200 := by decide +kernel
  have hBridge595 : ((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 2 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 2 dflt).a.lo)) = N3.frac (-514028489565075810631361329697481) (360761384214111720472350765875200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge575 hBridge585).trans (N3.add hInt591 hInt592 hInt593 hInt594)
  have hInt596 : (56368966283454956323804807168 : Int) ≠ 0 := by decide +kernel
  have hInt597 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt598 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt599 : ((-98592716220985916018424703125 : Int) * 360761384214111720472350765875200 + (116964894249807911321856814989261 : Int) * 56368966283454956323804807168) * (360761384214111720472350765875200 : Int) = (-514028489564501951196061285010739 : Int) * 56368966283454956323804807168 * 360761384214111720472350765875200 := by decide +kernel
  have hBridge600 : ((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 2 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 2 dflt).a.hi)) = N3.frac (-514028489564501951196061285010739) (360761384214111720472350765875200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge580 hBridge590).trans (N3.add hInt596 hInt597 hInt598 hInt599)
  have hBridge601 : q11EdgeS005G003082F03.g.lo = N3.frac (4979740018539) (1099511627776) := by simp only [q11EdgeS005G003082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge602 : q11EdgeS005G003082F03.g.hi = N3.frac (4979740018557) (1099511627776) := by simp only [q11EdgeS005G003082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge603 : q11EdgeS005G003082F03.l.lo = N3.frac (1776984922881) (1099511627776) := by simp only [q11EdgeS005G003082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge604 : q11EdgeS005G003082F03.l.hi = N3.frac (444246230721) (274877906944) := by simp only [q11EdgeS005G003082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge605 : q11EdgeS005G003082F03.a.lo = N3.frac (1481034986779) (1099511627776) := by simp only [q11EdgeS005G003082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge606 : q11EdgeS005G003082F03.a.hi = N3.frac (1481034986781) (1099511627776) := by simp only [q11EdgeS005G003082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge607 : (q11EdgeS005G003082FE.getD 3 dflt).g.lo = q11EdgeS005G003082F03.g.lo := by rfl
  have hBridge608 : (q11EdgeS005G003082FE.getD 3 dflt).g.lo = N3.frac (4979740018539) (1099511627776) := hBridge607.trans hBridge601
  have hBridge609 : (q11EdgeS005G003082FE.getD 3 dflt).g.hi = q11EdgeS005G003082F03.g.hi := by rfl
  have hBridge610 : (q11EdgeS005G003082FE.getD 3 dflt).g.hi = N3.frac (4979740018557) (1099511627776) := hBridge609.trans hBridge602
  have hBridge611 : (q11EdgeS005G003082FE.getD 3 dflt).l.lo = q11EdgeS005G003082F03.l.lo := by rfl
  have hBridge612 : (q11EdgeS005G003082FE.getD 3 dflt).l.lo = N3.frac (1776984922881) (1099511627776) := hBridge611.trans hBridge603
  have hBridge613 : (q11EdgeS005G003082FE.getD 3 dflt).l.hi = q11EdgeS005G003082F03.l.hi := by rfl
  have hBridge614 : (q11EdgeS005G003082FE.getD 3 dflt).l.hi = N3.frac (444246230721) (274877906944) := hBridge613.trans hBridge604
  have hBridge615 : (q11EdgeS005G003082FE.getD 3 dflt).a.lo = q11EdgeS005G003082F03.a.lo := by rfl
  have hBridge616 : (q11EdgeS005G003082FE.getD 3 dflt).a.lo = N3.frac (1481034986779) (1099511627776) := hBridge615.trans hBridge605
  have hBridge617 : (q11EdgeS005G003082FE.getD 3 dflt).a.hi = q11EdgeS005G003082F03.a.hi := by rfl
  have hBridge618 : (q11EdgeS005G003082FE.getD 3 dflt).a.hi = N3.frac (1481034986781) (1099511627776) := hBridge617.trans hBridge606
  have hInt619 : (1640552837735011601 : Int) ≠ 0 := by decide +kernel
  have hInt620 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt621 : (7046120785431869540475600896 : Int) ≠ 0 := by decide +kernel
  have hInt622 : (-2046163174913400000 : Int) * (444246230721 : Int) * (7046120785431869540475600896 : Int) = (-14203129342115502743665021875 : Int) * 1640552837735011601 * 274877906944 := by decide +kernel
  have hBridge623 : (q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 3 dflt).l.hi) = N3.frac (-14203129342115502743665021875) (7046120785431869540475600896) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge614).trans (N3.mul hInt619 hInt620 hInt621 hInt622)
  have hInt624 : (1640552837735011601 : Int) ≠ 0 := by decide +kernel
  have hInt625 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt626 : (28184483141727478161902403584 : Int) ≠ 0 := by decide +kernel
  have hInt627 : (-2046163174913400000 : Int) * (1776984922881 : Int) * (28184483141727478161902403584 : Int) = (-56812517368366097075836021875 : Int) * 1640552837735011601 * 1099511627776 := by decide +kernel
  have hBridge628 : (q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 3 dflt).l.lo) = N3.frac (-56812517368366097075836021875) (28184483141727478161902403584) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge612).trans (N3.mul hInt624 hInt625 hInt626 hInt627)
  have hInt629 : (328110567547002320200 : Int) ≠ 0 := by decide +kernel
  have hInt630 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt631 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt632 : (82313400158682343371 : Int) * (1481034986779 : Int) * (360761384214111720472350765875200 : Int) = (121909025515748640916529723292009 : Int) * 328110567547002320200 * 1099511627776 := by decide +kernel
  have hBridge633 : (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 3 dflt).a.lo) = N3.frac (121909025515748640916529723292009) (360761384214111720472350765875200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge616).trans (N3.mul hInt629 hInt630 hInt631 hInt632)
  have hInt634 : (328110567547002320200 : Int) ≠ 0 := by decide +kernel
  have hInt635 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt636 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt637 : (82313400158682343371 : Int) * (1481034986781 : Int) * (360761384214111720472350765875200 : Int) = (121909025515913267716847087978751 : Int) * 328110567547002320200 * 1099511627776 := by decide +kernel
  have hBridge638 : (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 3 dflt).a.hi) = N3.frac (121909025515913267716847087978751) (360761384214111720472350765875200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge618).trans (N3.mul hInt634 hInt635 hInt636 hInt637)
  have hInt639 : (7046120785431869540475600896 : Int) ≠ 0 := by decide +kernel
  have hInt640 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt641 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt642 : ((-14203129342115502743665021875 : Int) * 360761384214111720472350765875200 + (121909025515748640916529723292009 : Int) * 7046120785431869540475600896) * (360761384214111720472350765875200 : Int) = (-605291196800565099559119396707991 : Int) * 7046120785431869540475600896 * 360761384214111720472350765875200 := by decide +kernel
  have hBridge643 : ((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 3 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 3 dflt).a.lo)) = N3.frac (-605291196800565099559119396707991) (360761384214111720472350765875200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge623 hBridge633).trans (N3.add hInt639 hInt640 hInt641 hInt642)
  have hInt644 : (28184483141727478161902403584 : Int) ≠ 0 := by decide +kernel
  have hInt645 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt646 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt647 : ((-56812517368366097075836021875 : Int) * 360761384214111720472350765875200 + (121909025515913267716847087978751 : Int) * 28184483141727478161902403584) * (360761384214111720472350765875200 : Int) = (-605291196799172774853853992021249 : Int) * 28184483141727478161902403584 * 360761384214111720472350765875200 := by decide +kernel
  have hBridge648 : ((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 3 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 3 dflt).a.hi)) = N3.frac (-605291196799172774853853992021249) (360761384214111720472350765875200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge628 hBridge638).trans (N3.add hInt644 hInt645 hInt646 hInt647)
  have hBridge649 : q11EdgeS005G003082F04.g.lo = N3.frac (6857209656945) (1099511627776) := by simp only [q11EdgeS005G003082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge650 : q11EdgeS005G003082F04.g.hi = N3.frac (3428604828477) (549755813888) := by simp only [q11EdgeS005G003082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge651 : q11EdgeS005G003082F04.l.lo = N3.frac (3944833810225) (2199023255552) := by simp only [q11EdgeS005G003082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge652 : q11EdgeS005G003082F04.l.hi = N3.frac (3944833810227) (2199023255552) := by simp only [q11EdgeS005G003082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge653 : q11EdgeS005G003082F04.a.lo = N3.frac (1521627927233) (1099511627776) := by simp only [q11EdgeS005G003082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge654 : q11EdgeS005G003082F04.a.hi = N3.frac (1521627927235) (1099511627776) := by simp only [q11EdgeS005G003082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge655 : (q11EdgeS005G003082FE.getD 4 dflt).g.lo = q11EdgeS005G003082F04.g.lo := by rfl
  have hBridge656 : (q11EdgeS005G003082FE.getD 4 dflt).g.lo = N3.frac (6857209656945) (1099511627776) := hBridge655.trans hBridge649
  have hBridge657 : (q11EdgeS005G003082FE.getD 4 dflt).g.hi = q11EdgeS005G003082F04.g.hi := by rfl
  have hBridge658 : (q11EdgeS005G003082FE.getD 4 dflt).g.hi = N3.frac (3428604828477) (549755813888) := hBridge657.trans hBridge650
  have hBridge659 : (q11EdgeS005G003082FE.getD 4 dflt).l.lo = q11EdgeS005G003082F04.l.lo := by rfl
  have hBridge660 : (q11EdgeS005G003082FE.getD 4 dflt).l.lo = N3.frac (3944833810225) (2199023255552) := hBridge659.trans hBridge651
  have hBridge661 : (q11EdgeS005G003082FE.getD 4 dflt).l.hi = q11EdgeS005G003082F04.l.hi := by rfl
  have hBridge662 : (q11EdgeS005G003082FE.getD 4 dflt).l.hi = N3.frac (3944833810227) (2199023255552) := hBridge661.trans hBridge652
  have hBridge663 : (q11EdgeS005G003082FE.getD 4 dflt).a.lo = q11EdgeS005G003082F04.a.lo := by rfl
  have hBridge664 : (q11EdgeS005G003082FE.getD 4 dflt).a.lo = N3.frac (1521627927233) (1099511627776) := hBridge663.trans hBridge653
  have hBridge665 : (q11EdgeS005G003082FE.getD 4 dflt).a.hi = q11EdgeS005G003082F04.a.hi := by rfl
  have hBridge666 : (q11EdgeS005G003082FE.getD 4 dflt).a.hi = N3.frac (1521627927235) (1099511627776) := hBridge665.trans hBridge654
  have hInt667 : (1640552837735011601 : Int) ≠ 0 := by decide +kernel
  have hInt668 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt669 : (56368966283454956323804807168 : Int) ≠ 0 := by decide +kernel
  have hInt670 : (-2046163174913400000 : Int) * (3944833810227 : Int) * (56368966283454956323804807168 : Int) = (-126121463650621924730614715625 : Int) * 1640552837735011601 * 2199023255552 := by decide +kernel
  have hBridge671 : (q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 4 dflt).l.hi) = N3.frac (-126121463650621924730614715625) (56368966283454956323804807168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge662).trans (N3.mul hInt667 hInt668 hInt669 hInt670)
  have hInt672 : (1640552837735011601 : Int) ≠ 0 := by decide +kernel
  have hInt673 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt674 : (56368966283454956323804807168 : Int) ≠ 0 := by decide +kernel
  have hInt675 : (-2046163174913400000 : Int) * (3944833810225 : Int) * (56368966283454956323804807168 : Int) = (-126121463650557982131398671875 : Int) * 1640552837735011601 * 2199023255552 := by decide +kernel
  have hBridge676 : (q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 4 dflt).l.lo) = N3.frac (-126121463650557982131398671875) (56368966283454956323804807168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge660).trans (N3.mul hInt672 hInt673 hInt674 hInt675)
  have hInt677 : (328110567547002320200 : Int) ≠ 0 := by decide +kernel
  have hInt678 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt679 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt680 : (82313400158682343371 : Int) * (1521627927233 : Int) * (360761384214111720472350765875200 : Int) = (125250368466956307432089907922443 : Int) * 328110567547002320200 * 1099511627776 := by decide +kernel
  have hBridge681 : (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 4 dflt).a.lo) = N3.frac (125250368466956307432089907922443) (360761384214111720472350765875200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge664).trans (N3.mul hInt677 hInt678 hInt679 hInt680)
  have hInt682 : (328110567547002320200 : Int) ≠ 0 := by decide +kernel
  have hInt683 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt684 : (72152276842822344094470153175040 : Int) ≠ 0 := by decide +kernel
  have hInt685 : (82313400158682343371 : Int) * (1521627927235 : Int) * (72152276842822344094470153175040 : Int) = (25050073693424186846481454521837 : Int) * 328110567547002320200 * 1099511627776 := by decide +kernel
  have hBridge686 : (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 4 dflt).a.hi) = N3.frac (25050073693424186846481454521837) (72152276842822344094470153175040) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge666).trans (N3.mul hInt682 hInt683 hInt684 hInt685)
  have hInt687 : (56368966283454956323804807168 : Int) ≠ 0 := by decide +kernel
  have hInt688 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt689 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt690 : ((-126121463650621924730614715625 : Int) * 360761384214111720472350765875200 + (125250368466956307432089907922443 : Int) * 56368966283454956323804807168) * (360761384214111720472350765875200 : Int) = (-681926998897024010843844272077557 : Int) * 56368966283454956323804807168 * 360761384214111720472350765875200 := by decide +kernel
  have hBridge691 : ((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 4 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 4 dflt).a.lo)) = N3.frac (-681926998897024010843844272077557) (360761384214111720472350765875200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge671 hBridge681).trans (N3.add hInt687 hInt688 hInt689 hInt690)
  have hInt692 : (56368966283454956323804807168 : Int) ≠ 0 := by decide +kernel
  have hInt693 : (72152276842822344094470153175040 : Int) ≠ 0 := by decide +kernel
  have hInt694 : (72152276842822344094470153175040 : Int) ≠ 0 := by decide +kernel
  have hInt695 : ((-126121463650557982131398671875 : Int) * 72152276842822344094470153175040 + (25050073693424186846481454521837 : Int) * 56368966283454956323804807168) * (72152276842822344094470153175040 : Int) = (-136385399779290030281708845478163 : Int) * 56368966283454956323804807168 * 72152276842822344094470153175040 := by decide +kernel
  have hBridge696 : ((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 4 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 4 dflt).a.hi)) = N3.frac (-136385399779290030281708845478163) (72152276842822344094470153175040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge676 hBridge686).trans (N3.add hInt692 hInt693 hInt694 hInt695)
  have hBridge697 : q11EdgeS005G003082E0.g.lo = N3.frac (465292963231) (1099511627776) := by simp only [q11EdgeS005G003082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge698 : q11EdgeS005G003082E0.g.hi = N3.frac (465292963237) (1099511627776) := by simp only [q11EdgeS005G003082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge699 : q11EdgeS005G003082E0.l.lo = N3.frac (161189455783) (274877906944) := by simp only [q11EdgeS005G003082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge700 : q11EdgeS005G003082E0.l.hi = N3.frac (1289515646267) (2199023255552) := by simp only [q11EdgeS005G003082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge701 : q11EdgeS005G003082E0.a.lo = N3.frac (494847703455) (549755813888) := by simp only [q11EdgeS005G003082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge702 : q11EdgeS005G003082E0.a.hi = N3.frac (15463990733) (17179869184) := by simp only [q11EdgeS005G003082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt703 : (1640552837735011601 : Int) ≠ 0 := by decide +kernel
  have hInt704 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt705 : (56368966283454956323804807168 : Int) ≠ 0 := by decide +kernel
  have hInt706 : (-2046163174913400000 : Int) * (1289515646267 : Int) * (56368966283454956323804807168 : Int) = (-41227491076034211918098090625 : Int) * 1640552837735011601 * 2199023255552 := by decide +kernel
  have hBridge707 : (q11EdgeS005G003082Xp * q11EdgeS005G003082E0.l.hi) = N3.frac (-41227491076034211918098090625) (56368966283454956323804807168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge700).trans (N3.mul hInt703 hInt704 hInt705 hInt706)
  have hInt708 : (1640552837735011601 : Int) ≠ 0 := by decide +kernel
  have hInt709 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt710 : (7046120785431869540475600896 : Int) ≠ 0 := by decide +kernel
  have hInt711 : (-2046163174913400000 : Int) * (161189455783 : Int) * (7046120785431869540475600896 : Int) = (-5153436384492287252409253125 : Int) * 1640552837735011601 * 274877906944 := by decide +kernel
  have hBridge712 : (q11EdgeS005G003082Xp * q11EdgeS005G003082E0.l.lo) = N3.frac (-5153436384492287252409253125) (7046120785431869540475600896) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge699).trans (N3.mul hInt708 hInt709 hInt710 hInt711)
  have hInt713 : (328110567547002320200 : Int) ≠ 0 := by decide +kernel
  have hInt714 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt715 : (36076138421411172047235076587520 : Int) ≠ 0 := by decide +kernel
  have hInt716 : (82313400158682343371 : Int) * (494847703455 : Int) * (36076138421411172047235076587520 : Int) = (8146519406419278039199418609361 : Int) * 328110567547002320200 * 549755813888 := by decide +kernel
  have hBridge717 : (q11EdgeS005G003082Yp * q11EdgeS005G003082E0.a.lo) = N3.frac (8146519406419278039199418609361) (36076138421411172047235076587520) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge701).trans (N3.mul hInt713 hInt714 hInt715 hInt716)
  have hInt718 : (328110567547002320200 : Int) ≠ 0 := by decide +kernel
  have hInt719 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt720 : (5636896628345495632380480716800 : Int) ≠ 0 := by decide +kernel
  have hInt721 : (82313400158682343371 : Int) * (15463990733 : Int) * (5636896628345495632380480716800 : Int) = (1272893657255584487379867980943 : Int) * 328110567547002320200 * 17179869184 := by decide +kernel
  have hBridge722 : (q11EdgeS005G003082Yp * q11EdgeS005G003082E0.a.hi) = N3.frac (1272893657255584487379867980943) (5636896628345495632380480716800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge702).trans (N3.mul hInt718 hInt719 hInt720 hInt721)
  have hInt723 : (56368966283454956323804807168 : Int) ≠ 0 := by decide +kernel
  have hInt724 : (36076138421411172047235076587520 : Int) ≠ 0 := by decide +kernel
  have hInt725 : (36076138421411172047235076587520 : Int) ≠ 0 := by decide +kernel
  have hInt726 : ((-41227491076034211918098090625 : Int) * 36076138421411172047235076587520 + (8146519406419278039199418609361 : Int) * 56368966283454956323804807168) * (36076138421411172047235076587520 : Int) = (-18239074882242617588383359390639 : Int) * 56368966283454956323804807168 * 36076138421411172047235076587520 := by decide +kernel
  have hBridge727 : ((q11EdgeS005G003082Xp * q11EdgeS005G003082E0.l.hi) + (q11EdgeS005G003082Yp * q11EdgeS005G003082E0.a.lo)) = N3.frac (-18239074882242617588383359390639) (36076138421411172047235076587520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge707 hBridge717).trans (N3.add hInt723 hInt724 hInt725 hInt726)
  have hInt728 : (7046120785431869540475600896 : Int) ≠ 0 := by decide +kernel
  have hInt729 : (5636896628345495632380480716800 : Int) ≠ 0 := by decide +kernel
  have hInt730 : (5636896628345495632380480716800 : Int) ≠ 0 := by decide +kernel
  have hInt731 : ((-5153436384492287252409253125 : Int) * 5636896628345495632380480716800 + (1272893657255584487379867980943 : Int) * 7046120785431869540475600896) * (5636896628345495632380480716800 : Int) = (-2849855450338245314547534519057 : Int) * 7046120785431869540475600896 * 5636896628345495632380480716800 := by decide +kernel
  have hBridge732 : ((q11EdgeS005G003082Xp * q11EdgeS005G003082E0.l.lo) + (q11EdgeS005G003082Yp * q11EdgeS005G003082E0.a.hi)) = N3.frac (-2849855450338245314547534519057) (5636896628345495632380480716800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge712 hBridge722).trans (N3.add hInt728 hInt729 hInt730 hInt731)
  have hBridge733 : q11EdgeS005G003082E2.g.lo = N3.frac (-50135845475) (549755813888) := by simp only [q11EdgeS005G003082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge734 : q11EdgeS005G003082E2.g.hi = N3.frac (-100271690945) (1099511627776) := by simp only [q11EdgeS005G003082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge735 : q11EdgeS005G003082E2.l.lo = N3.frac (515635257387) (2199023255552) := by simp only [q11EdgeS005G003082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge736 : q11EdgeS005G003082E2.l.hi = N3.frac (515635257391) (2199023255552) := by simp only [q11EdgeS005G003082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge737 : q11EdgeS005G003082E2.a.lo = N3.frac (-535639762025) (1099511627776) := by simp only [q11EdgeS005G003082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge738 : q11EdgeS005G003082E2.a.hi = N3.frac (-535639762023) (1099511627776) := by simp only [q11EdgeS005G003082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt739 : (1640552837735011601 : Int) ≠ 0 := by decide +kernel
  have hInt740 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt741 : (56368966283454956323804807168 : Int) ≠ 0 := by decide +kernel
  have hInt742 : (-2046163174913400000 : Int) * (515635257391 : Int) * (56368966283454956323804807168 : Int) = (-16485529302507136923983428125 : Int) * 1640552837735011601 * 2199023255552 := by decide +kernel
  have hBridge743 : (q11EdgeS005G003082Xp * q11EdgeS005G003082E2.l.hi) = N3.frac (-16485529302507136923983428125) (56368966283454956323804807168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge736).trans (N3.mul hInt739 hInt740 hInt741 hInt742)
  have hInt744 : (1640552837735011601 : Int) ≠ 0 := by decide +kernel
  have hInt745 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt746 : (56368966283454956323804807168 : Int) ≠ 0 := by decide +kernel
  have hInt747 : (-2046163174913400000 : Int) * (515635257387 : Int) * (56368966283454956323804807168 : Int) = (-16485529302379251725551340625 : Int) * 1640552837735011601 * 2199023255552 := by decide +kernel
  have hBridge748 : (q11EdgeS005G003082Xp * q11EdgeS005G003082E2.l.lo) = N3.frac (-16485529302379251725551340625) (56368966283454956323804807168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge735).trans (N3.mul hInt744 hInt745 hInt746 hInt747)
  have hInt749 : (328110567547002320200 : Int) ≠ 0 := by decide +kernel
  have hInt750 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt751 : (14430455368564468818894030635008 : Int) ≠ 0 := by decide +kernel
  have hInt752 : (82313400158682343371 : Int) * (-535639762025 : Int) * (14430455368564468818894030635008 : Int) = (-1763613202898608305632471051451 : Int) * 328110567547002320200 * 1099511627776 := by decide +kernel
  have hBridge753 : (q11EdgeS005G003082Yp * q11EdgeS005G003082E2.a.lo) = N3.frac (-1763613202898608305632471051451) (14430455368564468818894030635008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge737).trans (N3.mul hInt749 hInt750 hInt751 hInt752)
  have hInt754 : (328110567547002320200 : Int) ≠ 0 := by decide +kernel
  have hInt755 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt756 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt757 : (82313400158682343371 : Int) * (-535639762023 : Int) * (360761384214111720472350765875200 : Int) = (-44090330072300580840494411599533 : Int) * 328110567547002320200 * 1099511627776 := by decide +kernel
  have hBridge758 : (q11EdgeS005G003082Yp * q11EdgeS005G003082E2.a.hi) = N3.frac (-44090330072300580840494411599533) (360761384214111720472350765875200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge738).trans (N3.mul hInt754 hInt755 hInt756 hInt757)
  have hInt759 : (56368966283454956323804807168 : Int) ≠ 0 := by decide +kernel
  have hInt760 : (14430455368564468818894030635008 : Int) ≠ 0 := by decide +kernel
  have hInt761 : (14430455368564468818894030635008 : Int) ≠ 0 := by decide +kernel
  have hInt762 : ((-16485529302507136923983428125 : Int) * 14430455368564468818894030635008 + (-1763613202898608305632471051451 : Int) * 56368966283454956323804807168) * (14430455368564468818894030635008 : Int) = (-5983908704340435358172228651451 : Int) * 56368966283454956323804807168 * 14430455368564468818894030635008 := by decide +kernel
  have hBridge763 : ((q11EdgeS005G003082Xp * q11EdgeS005G003082E2.l.hi) + (q11EdgeS005G003082Yp * q11EdgeS005G003082E2.a.lo)) = N3.frac (-5983908704340435358172228651451) (14430455368564468818894030635008) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge743 hBridge753).trans (N3.add hInt759 hInt760 hInt761 hInt762)
  have hInt764 : (56368966283454956323804807168 : Int) ≠ 0 := by decide +kernel
  have hInt765 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt766 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt767 : ((-16485529302379251725551340625 : Int) * 360761384214111720472350765875200 + (-44090330072300580840494411599533 : Int) * 56368966283454956323804807168) * (360761384214111720472350765875200 : Int) = (-149597717607527791884022991599533 : Int) * 56368966283454956323804807168 * 360761384214111720472350765875200 := by decide +kernel
  have hBridge768 : ((q11EdgeS005G003082Xp * q11EdgeS005G003082E2.l.lo) + (q11EdgeS005G003082Yp * q11EdgeS005G003082E2.a.hi)) = N3.frac (-149597717607527791884022991599533) (360761384214111720472350765875200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge748 hBridge758).trans (N3.add hInt764 hInt765 hInt766 hInt767)
  have hBridge769 : (3000000000000 : Rat) = N3.frac (3000000000000) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3000000000000 : Int)
  have hBridge770 : (denominator : Rat) = (3000000000000 : Rat) := by simp only [denominator, Nat.cast_ofNat]
  have hBridge771 : (denominator : Rat) = N3.frac (3000000000000) (1) := hBridge770.trans hBridge769
  have hInt772 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt773 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt774 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt775 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt776 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge777 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge4).trans (N3.div hInt772 hInt775 hInt773 hInt774 hInt776)
  have hBridge778 : (28 : Rat) = N3.frac (28) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (28 : Int)
  have hBridge779 : ((pinnedMassUnits.getD 0 0 : Nat) : Rat) = (28 : Rat) := by rfl
  have hBridge780 : ((pinnedMassUnits.getD 0 0 : Nat) : Rat) = N3.frac (28) (1) := hBridge779.trans hBridge778
  have hInt781 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt782 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt783 : (750000000000 : Int) ≠ 0 := by decide +kernel
  have hInt784 : (3000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt785 : (28 : Int) * 1 * (750000000000 : Int) = (7 : Int) * 1 * (3000000000000 : Int) := by decide +kernel
  have hBridge786 : (((pinnedMassUnits.getD 0 0 : Nat) : Rat) / (denominator : Rat)) = N3.frac (7) (750000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge780 hBridge771).trans (N3.div hInt781 hInt784 hInt782 hInt783 hInt785)
  have hInt787 : (750000000000 : Int) ≠ 0 := by decide +kernel
  have hInt788 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt789 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt790 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt791 : (7 : Int) * 8 * (93750000000 : Int) = (7 : Int) * 750000000000 * (1 : Int) := by decide +kernel
  have hBridge792 : ((((pinnedMassUnits.getD 0 0 : Nat) : Rat) / (denominator : Rat)) / ((1 : Rat) / (8 : Rat))) = N3.frac (7) (93750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge786 hBridge777).trans (N3.div hInt787 hInt790 hInt788 hInt789 hInt791)
  have hBridge793 : (q11RhoPQ 0) = ((((pinnedMassUnits.getD 0 0 : Nat) : Rat) / (denominator : Rat)) / ((1 : Rat) / (8 : Rat))) := by rfl
  have hBridge794 : (q11RhoPQ 0) = N3.frac (7) (93750000000) := hBridge793.trans hBridge792
  have hInt795 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt796 : (180380692107055860236175382937600 : Int) ≠ 0 := by decide +kernel
  have hInt797 : (72152276842822344094470153175040 : Int) ≠ 0 := by decide +kernel
  have hInt798 : ((-141342788568533991137472358814553 : Int) * 180380692107055860236175382937600 - (-60676575492006475396633715337459 : Int) * 360761384214111720472350765875200) * (72152276842822344094470153175040 : Int) = (-3997927516904208068840985627927 : Int) * 360761384214111720472350765875200 * 180380692107055860236175382937600 := by decide +kernel
  have hBridge799 : (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 0 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 1 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 1 dflt).a.hi))) = N3.frac (-3997927516904208068840985627927) (72152276842822344094470153175040) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge67 hBridge120).trans (N3.sub hInt795 hInt796 hInt797 hInt798)
  have hInt800 : (9019034605352793011808769146880 : Int) ≠ 0 := by decide +kernel
  have hInt801 : (18038069210705586023617538293760 : Int) ≠ 0 := by decide +kernel
  have hInt802 : (18038069210705586023617538293760 : Int) ≠ 0 := by decide +kernel
  have hInt803 : ((-3533569714140675970240222294611 : Int) * 18038069210705586023617538293760 - (-6067657549229340511428373768083 : Int) * 9019034605352793011808769146880) * (18038069210705586023617538293760 : Int) = (-999481879052011429052070821139 : Int) * 9019034605352793011808769146880 * 18038069210705586023617538293760 := by decide +kernel
  have hBridge804 : (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 0 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 1 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 1 dflt).a.lo))) = N3.frac (-999481879052011429052070821139) (18038069210705586023617538293760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge72 hBridge115).trans (N3.sub hInt800 hInt801 hInt802 hInt803)
  have hInt805 : 0 < (1 : Int) := by decide +kernel
  have hInt806 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt807 : (0 : Int) * 93750000000 ≤ (7 : Int) * 1 := by decide +kernel
  have hBridge808 : (0 : Rat) ≤ (q11RhoPQ 0) := by simpa only [hBridge1, hBridge794] using N3.le hInt805 hInt806 hInt807
  have hInt809 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt810 : (72152276842822344094470153175040 : Int) ≠ 0 := by decide +kernel
  have hInt811 : (2254758651338198252952192286720000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt812 : (7 : Int) * (-3997927516904208068840985627927 : Int) * (2254758651338198252952192286720000000000000 : Int) = (-9328497539443152160628966465163 : Int) * 93750000000 * 72152276842822344094470153175040 := by decide +kernel
  have hBridge813 : ((q11RhoPQ 0) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 0 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 1 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 1 dflt).a.hi)))) = N3.frac (-9328497539443152160628966465163) (2254758651338198252952192286720000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge794 hBridge799).trans (N3.mul hInt809 hInt810 hInt811 hInt812)
  have hInt814 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt815 : (18038069210705586023617538293760 : Int) ≠ 0 := by decide +kernel
  have hInt816 : (563689662834549563238048071680000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt817 : (7 : Int) * (-999481879052011429052070821139 : Int) * (563689662834549563238048071680000000000000 : Int) = (-2332124384454693334454831915991 : Int) * 93750000000 * 18038069210705586023617538293760 := by decide +kernel
  have hBridge818 : ((q11RhoPQ 0) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 0 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 1 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 1 dflt).a.lo)))) = N3.frac (-2332124384454693334454831915991) (563689662834549563238048071680000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge794 hBridge804).trans (N3.mul hInt814 hInt815 hInt816 hInt817)
  have hInt819 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt820 : (2254758651338198252952192286720000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt821 : (2254758651338198252952192286720000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt822 : ((0 : Int) * 2254758651338198252952192286720000000000000 + (-9328497539443152160628966465163 : Int) * 1) * (2254758651338198252952192286720000000000000 : Int) = (-9328497539443152160628966465163 : Int) * 1 * 2254758651338198252952192286720000000000000 := by decide +kernel
  have hBridge823 : ((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 0 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 1 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 1 dflt).a.hi))))) = N3.frac (-9328497539443152160628966465163) (2254758651338198252952192286720000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge813).trans (N3.add hInt819 hInt820 hInt821 hInt822)
  have hInt824 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt825 : (563689662834549563238048071680000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt826 : (563689662834549563238048071680000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt827 : ((0 : Int) * 563689662834549563238048071680000000000000 + (-2332124384454693334454831915991 : Int) * 1) * (563689662834549563238048071680000000000000 : Int) = (-2332124384454693334454831915991 : Int) * 1 * 563689662834549563238048071680000000000000 := by decide +kernel
  have hBridge828 : ((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 0 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 1 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 1 dflt).a.lo))))) = N3.frac (-2332124384454693334454831915991) (563689662834549563238048071680000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge818).trans (N3.add hInt824 hInt825 hInt826 hInt827)
  have hBridge829 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge830 : ((pinnedMassUnits.getD 1 0 : Nat) : Rat) = (0 : Rat) := by rfl
  have hBridge831 : ((pinnedMassUnits.getD 1 0 : Nat) : Rat) = N3.frac (0) (1) := hBridge830.trans hBridge829
  have hInt832 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt833 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt834 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt835 : (3000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt836 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (3000000000000 : Int) := by decide +kernel
  have hBridge837 : (((pinnedMassUnits.getD 1 0 : Nat) : Rat) / (denominator : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge831 hBridge771).trans (N3.div hInt832 hInt835 hInt833 hInt834 hInt836)
  have hInt838 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt839 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt840 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt841 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt842 : (0 : Int) * 8 * (1 : Int) = (0 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge843 : ((((pinnedMassUnits.getD 1 0 : Nat) : Rat) / (denominator : Rat)) / ((1 : Rat) / (8 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge837 hBridge777).trans (N3.div hInt838 hInt841 hInt839 hInt840 hInt842)
  have hBridge844 : (q11RhoPQ 1) = ((((pinnedMassUnits.getD 1 0 : Nat) : Rat) / (denominator : Rat)) / ((1 : Rat) / (8 : Rat))) := by rfl
  have hBridge845 : (q11RhoPQ 1) = N3.frac (0) (1) := hBridge844.trans hBridge843
  have hInt846 : (18038069210705586023617538293760 : Int) ≠ 0 := by decide +kernel
  have hInt847 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt848 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt849 : ((-6067657549229340511428373768083 : Int) * 360761384214111720472350765875200 - (-102219000047624880687315125074821 : Int) * 18038069210705586023617538293760) * (360761384214111720472350765875200 : Int) = (-19134150936961929541252350286839 : Int) * 18038069210705586023617538293760 * 360761384214111720472350765875200 := by decide +kernel
  have hBridge850 : (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 1 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 2 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 2 dflt).a.hi))) = N3.frac (-19134150936961929541252350286839) (360761384214111720472350765875200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge115 hBridge168).trans (N3.sub hInt846 hInt847 hInt848 hInt849)
  have hInt851 : (180380692107055860236175382937600 : Int) ≠ 0 := by decide +kernel
  have hInt852 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt853 : (72152276842822344094470153175040 : Int) ≠ 0 := by decide +kernel
  have hInt854 : ((-60676575492006475396633715337459 : Int) * 360761384214111720472350765875200 - (-102219000048198740122615169761563 : Int) * 180380692107055860236175382937600) * (72152276842822344094470153175040 : Int) = (-3826830187162842134130452182671 : Int) * 180380692107055860236175382937600 * 360761384214111720472350765875200 := by decide +kernel
  have hBridge855 : (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 1 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 2 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 2 dflt).a.lo))) = N3.frac (-3826830187162842134130452182671) (72152276842822344094470153175040) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge120 hBridge163).trans (N3.sub hInt851 hInt852 hInt853 hInt854)
  have hInt856 : 0 < (1 : Int) := by decide +kernel
  have hInt857 : 0 < (1 : Int) := by decide +kernel
  have hInt858 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge859 : (0 : Rat) ≤ (q11RhoPQ 1) := by simpa only [hBridge1, hBridge845] using N3.le hInt856 hInt857 hInt858
  have hInt860 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt861 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt862 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt863 : (0 : Int) * (-19134150936961929541252350286839 : Int) * (1 : Int) = (0 : Int) * 1 * 360761384214111720472350765875200 := by decide +kernel
  have hBridge864 : ((q11RhoPQ 1) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 1 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 2 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 2 dflt).a.hi)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge845 hBridge850).trans (N3.mul hInt860 hInt861 hInt862 hInt863)
  have hInt865 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt866 : (72152276842822344094470153175040 : Int) ≠ 0 := by decide +kernel
  have hInt867 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt868 : (0 : Int) * (-3826830187162842134130452182671 : Int) * (1 : Int) = (0 : Int) * 1 * 72152276842822344094470153175040 := by decide +kernel
  have hBridge869 : ((q11RhoPQ 1) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 1 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 2 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 2 dflt).a.lo)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge845 hBridge855).trans (N3.mul hInt865 hInt866 hInt867 hInt868)
  have hInt870 : (2254758651338198252952192286720000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt871 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt872 : (2254758651338198252952192286720000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt873 : ((-9328497539443152160628966465163 : Int) * 1 + (0 : Int) * 2254758651338198252952192286720000000000000) * (2254758651338198252952192286720000000000000 : Int) = (-9328497539443152160628966465163 : Int) * 2254758651338198252952192286720000000000000 * 1 := by decide +kernel
  have hBridge874 : (((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 0 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 1 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 1 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 2 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 2 dflt).a.hi))))) = N3.frac (-9328497539443152160628966465163) (2254758651338198252952192286720000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge823 hBridge864).trans (N3.add hInt870 hInt871 hInt872 hInt873)
  have hInt875 : (563689662834549563238048071680000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt876 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt877 : (563689662834549563238048071680000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt878 : ((-2332124384454693334454831915991 : Int) * 1 + (0 : Int) * 563689662834549563238048071680000000000000) * (563689662834549563238048071680000000000000 : Int) = (-2332124384454693334454831915991 : Int) * 563689662834549563238048071680000000000000 * 1 := by decide +kernel
  have hBridge879 : (((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 0 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 1 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 1 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 2 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 2 dflt).a.lo))))) = N3.frac (-2332124384454693334454831915991) (563689662834549563238048071680000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge828 hBridge869).trans (N3.add hInt875 hInt876 hInt877 hInt878)
  have hBridge880 : (107702656325 : Rat) = N3.frac (107702656325) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (107702656325 : Int)
  have hBridge881 : ((pinnedMassUnits.getD 2 0 : Nat) : Rat) = (107702656325 : Rat) := by rfl
  have hBridge882 : ((pinnedMassUnits.getD 2 0 : Nat) : Rat) = N3.frac (107702656325) (1) := hBridge881.trans hBridge880
  have hInt883 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt884 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt885 : (120000000000 : Int) ≠ 0 := by decide +kernel
  have hInt886 : (3000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt887 : (107702656325 : Int) * 1 * (120000000000 : Int) = (4308106253 : Int) * 1 * (3000000000000 : Int) := by decide +kernel
  have hBridge888 : (((pinnedMassUnits.getD 2 0 : Nat) : Rat) / (denominator : Rat)) = N3.frac (4308106253) (120000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge882 hBridge771).trans (N3.div hInt883 hInt886 hInt884 hInt885 hInt887)
  have hInt889 : (120000000000 : Int) ≠ 0 := by decide +kernel
  have hInt890 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt891 : (15000000000 : Int) ≠ 0 := by decide +kernel
  have hInt892 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt893 : (4308106253 : Int) * 8 * (15000000000 : Int) = (4308106253 : Int) * 120000000000 * (1 : Int) := by decide +kernel
  have hBridge894 : ((((pinnedMassUnits.getD 2 0 : Nat) : Rat) / (denominator : Rat)) / ((1 : Rat) / (8 : Rat))) = N3.frac (4308106253) (15000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge888 hBridge777).trans (N3.div hInt889 hInt892 hInt890 hInt891 hInt893)
  have hBridge895 : (q11RhoPQ 2) = ((((pinnedMassUnits.getD 2 0 : Nat) : Rat) / (denominator : Rat)) / ((1 : Rat) / (8 : Rat))) := by rfl
  have hBridge896 : (q11RhoPQ 2) = N3.frac (4308106253) (15000000000) := hBridge895.trans hBridge894
  have hInt897 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt898 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt899 : (18038069210705586023617538293760 : Int) ≠ 0 := by decide +kernel
  have hInt900 : ((-102219000048198740122615169761563 : Int) * 360761384214111720472350765875200 - (-84455943668853032398865850444303 : Int) * 360761384214111720472350765875200) * (18038069210705586023617538293760 : Int) = (-888152818967285386187465965863 : Int) * 360761384214111720472350765875200 * 360761384214111720472350765875200 := by decide +kernel
  have hBridge901 : (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 2 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 3 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 3 dflt).a.hi))) = N3.frac (-888152818967285386187465965863) (18038069210705586023617538293760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge163 hBridge216).trans (N3.sub hInt897 hInt898 hInt899 hInt900)
  have hInt902 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt903 : (72152276842822344094470153175040 : Int) ≠ 0 := by decide +kernel
  have hInt904 : (11273793256690991264760961433600 : Int) ≠ 0 := by decide +kernel
  have hInt905 : ((-102219000047624880687315125074821 : Int) * 72152276842822344094470153175040 - (-16891188733885378366833179026209 : Int) * 360761384214111720472350765875200) * (11273793256690991264760961433600 : Int) = (-555095511818687151660913435743 : Int) * 360761384214111720472350765875200 * 72152276842822344094470153175040 := by decide +kernel
  have hBridge906 : (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 2 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 3 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 3 dflt).a.lo))) = N3.frac (-555095511818687151660913435743) (11273793256690991264760961433600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge168 hBridge211).trans (N3.sub hInt902 hInt903 hInt904 hInt905)
  have hInt907 : 0 < (1 : Int) := by decide +kernel
  have hInt908 : 0 < (15000000000 : Int) := by decide +kernel
  have hInt909 : (0 : Int) * 15000000000 ≤ (4308106253 : Int) * 1 := by decide +kernel
  have hBridge910 : (0 : Rat) ≤ (q11RhoPQ 2) := by simpa only [hBridge1, hBridge896] using N3.le hInt907 hInt908 hInt909
  have hInt911 : (15000000000 : Int) ≠ 0 := by decide +kernel
  have hInt912 : (18038069210705586023617538293760 : Int) ≠ 0 := by decide +kernel
  have hInt913 : (90190346053527930118087691468800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt914 : (4308106253 : Int) * (-888152818967285386187465965863 : Int) * (90190346053527930118087691468800000000000 : Int) = (-1275418904337513058223247319253024947113 : Int) * 15000000000 * 18038069210705586023617538293760 := by decide +kernel
  have hBridge915 : ((q11RhoPQ 2) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 2 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 3 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 3 dflt).a.hi)))) = N3.frac (-1275418904337513058223247319253024947113) (90190346053527930118087691468800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge896 hBridge901).trans (N3.mul hInt911 hInt912 hInt913 hInt914)
  have hInt916 : (15000000000 : Int) ≠ 0 := by decide +kernel
  have hInt917 : (11273793256690991264760961433600 : Int) ≠ 0 := by decide +kernel
  have hInt918 : (56368966283454956323804807168000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt919 : (4308106253 : Int) * (-555095511818687151660913435743 : Int) * (56368966283454956323804807168000000000000 : Int) = (-797136815159440506773713502738710666993 : Int) * 15000000000 * 11273793256690991264760961433600 := by decide +kernel
  have hBridge920 : ((q11RhoPQ 2) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 2 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 3 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 3 dflt).a.lo)))) = N3.frac (-797136815159440506773713502738710666993) (56368966283454956323804807168000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge896 hBridge906).trans (N3.mul hInt916 hInt917 hInt918 hInt919)
  have hInt921 : (2254758651338198252952192286720000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt922 : (90190346053527930118087691468800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt923 : (563689662834549563238048071680000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt924 : ((-9328497539443152160628966465163 : Int) * 90190346053527930118087691468800000000000 + (-1275418904337513058223247319253024947113 : Int) * 2254758651338198252952192286720000000000000) * (563689662834549563238048071680000000000000 : Int) = (-7971368154441580998756083785488647535747 : Int) * 2254758651338198252952192286720000000000000 * 90190346053527930118087691468800000000000 := by decide +kernel
  have hBridge925 : ((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 0 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 1 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 1 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 2 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 2 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 3 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 3 dflt).a.hi))))) = N3.frac (-7971368154441580998756083785488647535747) (563689662834549563238048071680000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge874 hBridge915).trans (N3.add hInt921 hInt922 hInt923 hInt924)
  have hInt926 : (563689662834549563238048071680000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt927 : (56368966283454956323804807168000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt928 : (563689662834549563238048071680000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt929 : ((-2332124384454693334454831915991 : Int) * 56368966283454956323804807168000000000000 + (-797136815159440506773713502738710666993 : Int) * 563689662834549563238048071680000000000000) * (563689662834549563238048071680000000000000 : Int) = (-7971368153926529452191828361841938585921 : Int) * 563689662834549563238048071680000000000000 * 56368966283454956323804807168000000000000 := by decide +kernel
  have hBridge930 : ((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 0 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 1 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 1 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 2 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 2 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 3 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 3 dflt).a.lo))))) = N3.frac (-7971368153926529452191828361841938585921) (563689662834549563238048071680000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge879 hBridge920).trans (N3.add hInt926 hInt927 hInt928 hInt929)
  have hBridge931 : (206939134529 : Rat) = N3.frac (206939134529) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (206939134529 : Int)
  have hBridge932 : ((pinnedMassUnits.getD 3 0 : Nat) : Rat) = (206939134529 : Rat) := by rfl
  have hBridge933 : ((pinnedMassUnits.getD 3 0 : Nat) : Rat) = N3.frac (206939134529) (1) := hBridge932.trans hBridge931
  have hInt934 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt935 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt936 : (3000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt937 : (3000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt938 : (206939134529 : Int) * 1 * (3000000000000 : Int) = (206939134529 : Int) * 1 * (3000000000000 : Int) := by decide +kernel
  have hBridge939 : (((pinnedMassUnits.getD 3 0 : Nat) : Rat) / (denominator : Rat)) = N3.frac (206939134529) (3000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge933 hBridge771).trans (N3.div hInt934 hInt937 hInt935 hInt936 hInt938)
  have hInt940 : (3000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt941 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt942 : (375000000000 : Int) ≠ 0 := by decide +kernel
  have hInt943 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt944 : (206939134529 : Int) * 8 * (375000000000 : Int) = (206939134529 : Int) * 3000000000000 * (1 : Int) := by decide +kernel
  have hBridge945 : ((((pinnedMassUnits.getD 3 0 : Nat) : Rat) / (denominator : Rat)) / ((1 : Rat) / (8 : Rat))) = N3.frac (206939134529) (375000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge939 hBridge777).trans (N3.div hInt940 hInt943 hInt941 hInt942 hInt944)
  have hBridge946 : (q11RhoPQ 3) = ((((pinnedMassUnits.getD 3 0 : Nat) : Rat) / (denominator : Rat)) / ((1 : Rat) / (8 : Rat))) := by rfl
  have hBridge947 : (q11RhoPQ 3) = N3.frac (206939134529) (375000000000) := hBridge946.trans hBridge945
  have hInt948 : (72152276842822344094470153175040 : Int) ≠ 0 := by decide +kernel
  have hInt949 : (72152276842822344094470153175040 : Int) ≠ 0 := by decide +kernel
  have hInt950 : (9019034605352793011808769146880 : Int) ≠ 0 := by decide +kernel
  have hInt951 : ((-16891188733885378366833179026209 : Int) * 72152276842822344094470153175040 - (-13740989493692252299606733061897 : Int) * 72152276842822344094470153175040) * (9019034605352793011808769146880 : Int) = (-393774905024140758403305745539 : Int) * 72152276842822344094470153175040 * 72152276842822344094470153175040 := by decide +kernel
  have hBridge952 : (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 3 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 4 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 4 dflt).a.hi))) = N3.frac (-393774905024140758403305745539) (9019034605352793011808769146880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge211 hBridge264).trans (N3.sub hInt948 hInt949 hInt950 hInt951)
  have hInt953 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt954 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt955 : (90190346053527930118087691468800 : Int) ≠ 0 := by decide +kernel
  have hInt956 : ((-84455943668853032398865850444303 : Int) * 360761384214111720472350765875200 - (-68704947469035120933333709996227 : Int) * 360761384214111720472350765875200) * (90190346053527930118087691468800 : Int) = (-3937749049954477866383035112019 : Int) * 360761384214111720472350765875200 * 360761384214111720472350765875200 := by decide +kernel
  have hBridge957 : (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 3 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 4 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 4 dflt).a.lo))) = N3.frac (-3937749049954477866383035112019) (90190346053527930118087691468800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge216 hBridge259).trans (N3.sub hInt953 hInt954 hInt955 hInt956)
  have hInt958 : 0 < (1 : Int) := by decide +kernel
  have hInt959 : 0 < (375000000000 : Int) := by decide +kernel
  have hInt960 : (0 : Int) * 375000000000 ≤ (206939134529 : Int) * 1 := by decide +kernel
  have hBridge961 : (0 : Rat) ≤ (q11RhoPQ 3) := by simpa only [hBridge1, hBridge947] using N3.le hInt958 hInt959 hInt960
  have hInt962 : (375000000000 : Int) ≠ 0 := by decide +kernel
  have hInt963 : (9019034605352793011808769146880 : Int) ≠ 0 := by decide +kernel
  have hInt964 : (1127379325669099126476096143360000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt965 : (206939134529 : Int) * (-393774905024140758403305745539 : Int) * (1127379325669099126476096143360000000000000 : Int) = (-27162479348311620798617924971471254205377 : Int) * 375000000000 * 9019034605352793011808769146880 := by decide +kernel
  have hBridge966 : ((q11RhoPQ 3) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 3 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 4 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 4 dflt).a.hi)))) = N3.frac (-27162479348311620798617924971471254205377) (1127379325669099126476096143360000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge947 hBridge952).trans (N3.mul hInt962 hInt963 hInt964 hInt965)
  have hInt967 : (375000000000 : Int) ≠ 0 := by decide +kernel
  have hInt968 : (90190346053527930118087691468800 : Int) ≠ 0 := by decide +kernel
  have hInt969 : (11273793256690991264760961433600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt970 : (206939134529 : Int) * (-3937749049954477866383035112019 : Int) * (11273793256690991264760961433600000000000000 : Int) = (-271624793463323878839130596563143475268017 : Int) * 375000000000 * 90190346053527930118087691468800 := by decide +kernel
  have hBridge971 : ((q11RhoPQ 3) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 3 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 4 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 4 dflt).a.lo)))) = N3.frac (-271624793463323878839130596563143475268017) (11273793256690991264760961433600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge947 hBridge957).trans (N3.mul hInt967 hInt968 hInt969 hInt970)
  have hInt972 : (563689662834549563238048071680000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt973 : (1127379325669099126476096143360000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt974 : (1127379325669099126476096143360000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt975 : ((-7971368154441580998756083785488647535747 : Int) * 1127379325669099126476096143360000000000000 + (-27162479348311620798617924971471254205377 : Int) * 563689662834549563238048071680000000000000) * (1127379325669099126476096143360000000000000 : Int) = (-43105215657194782796130092542448549276871 : Int) * 563689662834549563238048071680000000000000 * 1127379325669099126476096143360000000000000 := by decide +kernel
  have hBridge976 : (((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 0 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 1 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 1 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 2 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 2 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 3 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 3 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 4 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 4 dflt).a.hi))))) = N3.frac (-43105215657194782796130092542448549276871) (1127379325669099126476096143360000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge925 hBridge966).trans (N3.add hInt972 hInt973 hInt974 hInt975)
  have hInt977 : (563689662834549563238048071680000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt978 : (11273793256690991264760961433600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt979 : (11273793256690991264760961433600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt980 : ((-7971368153926529452191828361841938585921 : Int) * 11273793256690991264760961433600000000000000 + (-271624793463323878839130596563143475268017 : Int) * 563689662834549563238048071680000000000000) * (11273793256690991264760961433600000000000000 : Int) = (-431052156541854467882967163799982246986437 : Int) * 563689662834549563238048071680000000000000 * 11273793256690991264760961433600000000000000 := by decide +kernel
  have hBridge981 : (((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 0 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 1 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 1 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 2 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 2 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 3 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 3 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 4 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 4 dflt).a.lo))))) = N3.frac (-431052156541854467882967163799982246986437) (11273793256690991264760961433600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge930 hBridge971).trans (N3.add hInt977 hInt978 hInt979 hInt980)
  have hBridge982 : (260854191850 : Rat) = N3.frac (260854191850) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (260854191850 : Int)
  have hBridge983 : ((pinnedMassUnits.getD 4 0 : Nat) : Rat) = (260854191850 : Rat) := by rfl
  have hBridge984 : ((pinnedMassUnits.getD 4 0 : Nat) : Rat) = N3.frac (260854191850) (1) := hBridge983.trans hBridge982
  have hInt985 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt986 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt987 : (60000000000 : Int) ≠ 0 := by decide +kernel
  have hInt988 : (3000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt989 : (260854191850 : Int) * 1 * (60000000000 : Int) = (5217083837 : Int) * 1 * (3000000000000 : Int) := by decide +kernel
  have hBridge990 : (((pinnedMassUnits.getD 4 0 : Nat) : Rat) / (denominator : Rat)) = N3.frac (5217083837) (60000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge984 hBridge771).trans (N3.div hInt985 hInt988 hInt986 hInt987 hInt989)
  have hInt991 : (60000000000 : Int) ≠ 0 := by decide +kernel
  have hInt992 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt993 : (7500000000 : Int) ≠ 0 := by decide +kernel
  have hInt994 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt995 : (5217083837 : Int) * 8 * (7500000000 : Int) = (5217083837 : Int) * 60000000000 * (1 : Int) := by decide +kernel
  have hBridge996 : ((((pinnedMassUnits.getD 4 0 : Nat) : Rat) / (denominator : Rat)) / ((1 : Rat) / (8 : Rat))) = N3.frac (5217083837) (7500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge990 hBridge777).trans (N3.div hInt991 hInt994 hInt992 hInt993 hInt995)
  have hBridge997 : (q11RhoPQ 4) = ((((pinnedMassUnits.getD 4 0 : Nat) : Rat) / (denominator : Rat)) / ((1 : Rat) / (8 : Rat))) := by rfl
  have hBridge998 : (q11RhoPQ 4) = N3.frac (5217083837) (7500000000) := hBridge997.trans hBridge996
  have hInt999 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt1000 : (2818448314172747816190240358400 : Int) ≠ 0 := by decide +kernel
  have hInt1001 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt1002 : ((-68704947469035120933333709996227 : Int) * 2818448314172747816190240358400 - (-435338301262927445572250021571 : Int) * 360761384214111720472350765875200) * (360761384214111720472350765875200 : Int) = (-12981644907380407900085707235139 : Int) * 360761384214111720472350765875200 * 2818448314172747816190240358400 := by decide +kernel
  have hBridge1003 : (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 4 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 5 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 5 dflt).a.hi))) = N3.frac (-12981644907380407900085707235139) (360761384214111720472350765875200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge259 hBridge312).trans (N3.sub hInt999 hInt1000 hInt1001 hInt1002)
  have hInt1004 : (72152276842822344094470153175040 : Int) ≠ 0 := by decide +kernel
  have hInt1005 : (36076138421411172047235076587520 : Int) ≠ 0 := by decide +kernel
  have hInt1006 : (72152276842822344094470153175040 : Int) ≠ 0 := by decide +kernel
  have hInt1007 : ((-13740989493692252299606733061897 : Int) * 36076138421411172047235076587520 - (-5572330256570704986590082744783 : Int) * 72152276842822344094470153175040) * (72152276842822344094470153175040 : Int) = (-2596328980550842326426567572331 : Int) * 72152276842822344094470153175040 * 36076138421411172047235076587520 := by decide +kernel
  have hBridge1008 : (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 4 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 5 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 5 dflt).a.lo))) = N3.frac (-2596328980550842326426567572331) (72152276842822344094470153175040) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge264 hBridge307).trans (N3.sub hInt1004 hInt1005 hInt1006 hInt1007)
  have hInt1009 : 0 < (1 : Int) := by decide +kernel
  have hInt1010 : 0 < (7500000000 : Int) := by decide +kernel
  have hInt1011 : (0 : Int) * 7500000000 ≤ (5217083837 : Int) * 1 := by decide +kernel
  have hBridge1012 : (0 : Rat) ≤ (q11RhoPQ 4) := by simpa only [hBridge1, hBridge998] using N3.le hInt1009 hInt1010 hInt1011
  have hInt1013 : (7500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1014 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt1015 : (901903460535279301180876914688000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1016 : (5217083837 : Int) * (-12981644907380407900085707235139 : Int) * (901903460535279301180876914688000000000000 : Int) = (-22575443274655896022001418043719211782781 : Int) * 7500000000 * 360761384214111720472350765875200 := by decide +kernel
  have hBridge1017 : ((q11RhoPQ 4) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 4 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 5 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 5 dflt).a.hi)))) = N3.frac (-22575443274655896022001418043719211782781) (901903460535279301180876914688000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge998 hBridge1003).trans (N3.mul hInt1013 hInt1014 hInt1015 hInt1016)
  have hInt1018 : (7500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1019 : (72152276842822344094470153175040 : Int) ≠ 0 := by decide +kernel
  have hInt1020 : (180380692107055860236175382937600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1021 : (5217083837 : Int) * (-2596328980550842326426567572331 : Int) * (180380692107055860236175382937600000000000 : Int) = (-4515088653322162285978507882998796171349 : Int) * 7500000000 * 72152276842822344094470153175040 := by decide +kernel
  have hBridge1022 : ((q11RhoPQ 4) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 4 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 5 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 5 dflt).a.lo)))) = N3.frac (-4515088653322162285978507882998796171349) (180380692107055860236175382937600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge998 hBridge1008).trans (N3.mul hInt1018 hInt1019 hInt1020 hInt1021)
  have hInt1023 : (1127379325669099126476096143360000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1024 : (901903460535279301180876914688000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1025 : (4509517302676396505904384573440000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1026 : ((-43105215657194782796130092542448549276871 : Int) * 901903460535279301180876914688000000000000 + (-22575443274655896022001418043719211782781 : Int) * 1127379325669099126476096143360000000000000) * (4509517302676396505904384573440000000000000 : Int) = (-285298079002058611294527460388390256021389 : Int) * 1127379325669099126476096143360000000000000 * 901903460535279301180876914688000000000000 := by decide +kernel
  have hBridge1027 : ((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 0 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 1 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 1 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 2 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 2 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 3 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 3 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 4 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 4 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 5 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 5 dflt).a.hi))))) = N3.frac (-285298079002058611294527460388390256021389) (4509517302676396505904384573440000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge976 hBridge1017).trans (N3.add hInt1023 hInt1024 hInt1025 hInt1026)
  have hInt1028 : (11273793256690991264760961433600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1029 : (180380692107055860236175382937600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1030 : (22547586513381982529521922867200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1031 : ((-431052156541854467882967163799982246986437 : Int) * 180380692107055860236175382937600000000000 + (-4515088653322162285978507882998796171349 : Int) * 11273793256690991264760961433600000000000000) * (22547586513381982529521922867200000000000000 : Int) = (-1426490394748979221513247812974814015391499 : Int) * 11273793256690991264760961433600000000000000 * 180380692107055860236175382937600000000000 := by decide +kernel
  have hBridge1032 : ((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 0 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 1 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 1 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 2 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 2 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 3 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 3 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 4 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 4 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 5 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 5 dflt).a.lo))))) = N3.frac (-1426490394748979221513247812974814015391499) (22547586513381982529521922867200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge981 hBridge1022).trans (N3.add hInt1028 hInt1029 hInt1030 hInt1031)
  have hBridge1033 : (321658806124 : Rat) = N3.frac (321658806124) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (321658806124 : Int)
  have hBridge1034 : ((pinnedMassUnits.getD 5 0 : Nat) : Rat) = (321658806124 : Rat) := by rfl
  have hBridge1035 : ((pinnedMassUnits.getD 5 0 : Nat) : Rat) = N3.frac (321658806124) (1) := hBridge1034.trans hBridge1033
  have hInt1036 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1037 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1038 : (750000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1039 : (3000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1040 : (321658806124 : Int) * 1 * (750000000000 : Int) = (80414701531 : Int) * 1 * (3000000000000 : Int) := by decide +kernel
  have hBridge1041 : (((pinnedMassUnits.getD 5 0 : Nat) : Rat) / (denominator : Rat)) = N3.frac (80414701531) (750000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1035 hBridge771).trans (N3.div hInt1036 hInt1039 hInt1037 hInt1038 hInt1040)
  have hInt1042 : (750000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1043 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt1044 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1045 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1046 : (80414701531 : Int) * 8 * (93750000000 : Int) = (80414701531 : Int) * 750000000000 * (1 : Int) := by decide +kernel
  have hBridge1047 : ((((pinnedMassUnits.getD 5 0 : Nat) : Rat) / (denominator : Rat)) / ((1 : Rat) / (8 : Rat))) = N3.frac (80414701531) (93750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1041 hBridge777).trans (N3.div hInt1042 hInt1045 hInt1043 hInt1044 hInt1046)
  have hBridge1048 : (q11RhoPQ 5) = ((((pinnedMassUnits.getD 5 0 : Nat) : Rat) / (denominator : Rat)) / ((1 : Rat) / (8 : Rat))) := by rfl
  have hBridge1049 : (q11RhoPQ 5) = N3.frac (80414701531) (93750000000) := hBridge1048.trans hBridge1047
  have hInt1050 : (36076138421411172047235076587520 : Int) ≠ 0 := by decide +kernel
  have hInt1051 : (180380692107055860236175382937600 : Int) ≠ 0 := by decide +kernel
  have hInt1052 : (22547586513381982529521922867200 : Int) ≠ 0 := by decide +kernel
  have hInt1053 : ((-5572330256570704986590082744783 : Int) * 180380692107055860236175382937600 - (-23172498196943142725187901014291 : Int) * 36076138421411172047235076587520) * (22547586513381982529521922867200 : Int) = (-586144135738797775970314088703 : Int) * 36076138421411172047235076587520 * 180380692107055860236175382937600 := by decide +kernel
  have hBridge1054 : (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 5 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 6 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 6 dflt).a.hi))) = N3.frac (-586144135738797775970314088703) (22547586513381982529521922867200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge307 hBridge360).trans (N3.sub hInt1050 hInt1051 hInt1052 hInt1053)
  have hInt1055 : (2818448314172747816190240358400 : Int) ≠ 0 := by decide +kernel
  have hInt1056 : (90190346053527930118087691468800 : Int) ≠ 0 := by decide +kernel
  have hInt1057 : (90190346053527930118087691468800 : Int) ≠ 0 := by decide +kernel
  have hInt1058 : ((-435338301262927445572250021571 : Int) * 90190346053527930118087691468800 - (-11586249124192075907836461678831 : Int) * 2818448314172747816190240358400) * (90190346053527930118087691468800 : Int) = (-2344576516221602350475539011441 : Int) * 2818448314172747816190240358400 * 90190346053527930118087691468800 := by decide +kernel
  have hBridge1059 : (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 5 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 6 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 6 dflt).a.lo))) = N3.frac (-2344576516221602350475539011441) (90190346053527930118087691468800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge312 hBridge355).trans (N3.sub hInt1055 hInt1056 hInt1057 hInt1058)
  have hInt1060 : 0 < (1 : Int) := by decide +kernel
  have hInt1061 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1062 : (0 : Int) * 93750000000 ≤ (80414701531 : Int) * 1 := by decide +kernel
  have hBridge1063 : (0 : Rat) ≤ (q11RhoPQ 5) := by simpa only [hBridge1, hBridge1049] using N3.le hInt1060 hInt1061 hInt1062
  have hInt1064 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1065 : (22547586513381982529521922867200 : Int) ≠ 0 := by decide +kernel
  have hInt1066 : (704612078543186954047560089600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1067 : (80414701531 : Int) * (-586144135738797775970314088703 : Int) * (704612078543186954047560089600000000000000 : Int) = (-15711535243193791110473137119792001301431 : Int) * 93750000000 * 22547586513381982529521922867200 := by decide +kernel
  have hBridge1068 : ((q11RhoPQ 5) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 5 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 6 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 6 dflt).a.hi)))) = N3.frac (-15711535243193791110473137119792001301431) (704612078543186954047560089600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1049 hBridge1054).trans (N3.mul hInt1064 hInt1065 hInt1066 hInt1067)
  have hInt1069 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1070 : (90190346053527930118087691468800 : Int) ≠ 0 := by decide +kernel
  have hInt1071 : (2818448314172747816190240358400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1072 : (80414701531 : Int) * (-2344576516221602350475539011441 : Int) * (2818448314172747816190240358400000000000000 : Int) = (-62846140256183977622686175173791603072057 : Int) * 93750000000 * 90190346053527930118087691468800 := by decide +kernel
  have hBridge1073 : ((q11RhoPQ 5) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 5 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 6 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 6 dflt).a.lo)))) = N3.frac (-62846140256183977622686175173791603072057) (2818448314172747816190240358400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1049 hBridge1059).trans (N3.mul hInt1069 hInt1070 hInt1071 hInt1072)
  have hInt1074 : (4509517302676396505904384573440000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1075 : (704612078543186954047560089600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1076 : (22547586513381982529521922867200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1077 : ((-285298079002058611294527460388390256021389 : Int) * 704612078543186954047560089600000000000000 + (-15711535243193791110473137119792001301431 : Int) * 4509517302676396505904384573440000000000000) * (22547586513381982529521922867200000000000000 : Int) = (-1929259522792494372007777689775295321752737 : Int) * 4509517302676396505904384573440000000000000 * 704612078543186954047560089600000000000000 := by decide +kernel
  have hBridge1078 : (((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 0 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 1 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 1 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 2 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 2 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 3 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 3 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 4 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 4 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 5 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 5 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 6 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 6 dflt).a.hi))))) = N3.frac (-1929259522792494372007777689775295321752737) (22547586513381982529521922867200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1027 hBridge1068).trans (N3.add hInt1074 hInt1075 hInt1076 hInt1077)
  have hInt1079 : (22547586513381982529521922867200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1080 : (2818448314172747816190240358400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1081 : (4509517302676396505904384573440000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1082 : ((-1426490394748979221513247812974814015391499 : Int) * 2818448314172747816190240358400000000000000 + (-62846140256183977622686175173791603072057 : Int) * 22547586513381982529521922867200000000000000) * (4509517302676396505904384573440000000000000 : Int) = (-385851903359690208498947442873029367993591 : Int) * 22547586513381982529521922867200000000000000 * 2818448314172747816190240358400000000000000 := by decide +kernel
  have hBridge1083 : (((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 0 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 1 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 1 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 2 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 2 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 3 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 3 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 4 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 4 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 5 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 5 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 6 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 6 dflt).a.lo))))) = N3.frac (-385851903359690208498947442873029367993591) (4509517302676396505904384573440000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1032 hBridge1073).trans (N3.add hInt1079 hInt1080 hInt1081 hInt1082)
  have hBridge1084 : (374999999996 : Rat) = N3.frac (374999999996) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (374999999996 : Int)
  have hBridge1085 : ((pinnedMassUnits.getD 6 0 : Nat) : Rat) = (374999999996 : Rat) := by rfl
  have hBridge1086 : ((pinnedMassUnits.getD 6 0 : Nat) : Rat) = N3.frac (374999999996) (1) := hBridge1085.trans hBridge1084
  have hInt1087 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1088 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1089 : (750000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1090 : (3000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1091 : (374999999996 : Int) * 1 * (750000000000 : Int) = (93749999999 : Int) * 1 * (3000000000000 : Int) := by decide +kernel
  have hBridge1092 : (((pinnedMassUnits.getD 6 0 : Nat) : Rat) / (denominator : Rat)) = N3.frac (93749999999) (750000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1086 hBridge771).trans (N3.div hInt1087 hInt1090 hInt1088 hInt1089 hInt1091)
  have hInt1093 : (750000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1094 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt1095 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1096 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1097 : (93749999999 : Int) * 8 * (93750000000 : Int) = (93749999999 : Int) * 750000000000 * (1 : Int) := by decide +kernel
  have hBridge1098 : ((((pinnedMassUnits.getD 6 0 : Nat) : Rat) / (denominator : Rat)) / ((1 : Rat) / (8 : Rat))) = N3.frac (93749999999) (93750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1092 hBridge777).trans (N3.div hInt1093 hInt1096 hInt1094 hInt1095 hInt1097)
  have hBridge1099 : (q11RhoPQ 6) = ((((pinnedMassUnits.getD 6 0 : Nat) : Rat) / (denominator : Rat)) / ((1 : Rat) / (8 : Rat))) := by rfl
  have hBridge1100 : (q11RhoPQ 6) = N3.frac (93749999999) (93750000000) := hBridge1099.trans hBridge1098
  have hInt1101 : (90190346053527930118087691468800 : Int) ≠ 0 := by decide +kernel
  have hInt1102 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt1103 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt1104 : ((-11586249124192075907836461678831 : Int) * 360761384214111720472350765875200 - (-41400072374887019085427839268647 : Int) * 90190346053527930118087691468800) * (360761384214111720472350765875200 : Int) = (-4944924121881284545918007446677 : Int) * 90190346053527930118087691468800 * 360761384214111720472350765875200 := by decide +kernel
  have hBridge1105 : (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 6 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 7 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 7 dflt).a.hi))) = N3.frac (-4944924121881284545918007446677) (360761384214111720472350765875200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge355 hBridge408).trans (N3.sub hInt1101 hInt1102 hInt1103 hInt1104)
  have hInt1106 : (180380692107055860236175382937600 : Int) ≠ 0 := by decide +kernel
  have hInt1107 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt1108 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt1109 : ((-23172498196943142725187901014291 : Int) * 360761384214111720472350765875200 - (-41400072383440914902890143955389 : Int) * 180380692107055860236175382937600) * (360761384214111720472350765875200 : Int) = (-4944924010445370547485658073193 : Int) * 180380692107055860236175382937600 * 360761384214111720472350765875200 := by decide +kernel
  have hBridge1110 : (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 6 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 7 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 7 dflt).a.lo))) = N3.frac (-4944924010445370547485658073193) (360761384214111720472350765875200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge360 hBridge403).trans (N3.sub hInt1106 hInt1107 hInt1108 hInt1109)
  have hInt1111 : 0 < (1 : Int) := by decide +kernel
  have hInt1112 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1113 : (0 : Int) * 93750000000 ≤ (93749999999 : Int) * 1 := by decide +kernel
  have hBridge1114 : (0 : Rat) ≤ (q11RhoPQ 6) := by simpa only [hBridge1, hBridge1100] using N3.le hInt1111 hInt1112 hInt1113
  have hInt1115 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1116 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt1117 : (11273793256690991264760961433600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1118 : (93749999999 : Int) * (-4944924121881284545918007446677 : Int) * (11273793256690991264760961433600000000000000 : Int) = (-154528878807141834019310637860016914184441 : Int) * 93750000000 * 360761384214111720472350765875200 := by decide +kernel
  have hBridge1119 : ((q11RhoPQ 6) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 6 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 7 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 7 dflt).a.hi)))) = N3.frac (-154528878807141834019310637860016914184441) (11273793256690991264760961433600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1100 hBridge1105).trans (N3.mul hInt1115 hInt1116 hInt1117 hInt1118)
  have hInt1120 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1121 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt1122 : (11273793256690991264760961433600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1123 : (93749999999 : Int) * (-4944924010445370547485658073193 : Int) * (11273793256690991264760961433600000000000000 : Int) = (-154528875324769521605445024604786030642269 : Int) * 93750000000 * 360761384214111720472350765875200 := by decide +kernel
  have hBridge1124 : ((q11RhoPQ 6) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 6 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 7 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 7 dflt).a.lo)))) = N3.frac (-154528875324769521605445024604786030642269) (11273793256690991264760961433600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1100 hBridge1110).trans (N3.mul hInt1120 hInt1121 hInt1122 hInt1123)
  have hInt1125 : (22547586513381982529521922867200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1126 : (11273793256690991264760961433600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1127 : (22547586513381982529521922867200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1128 : ((-1929259522792494372007777689775295321752737 : Int) * 11273793256690991264760961433600000000000000 + (-154528878807141834019310637860016914184441 : Int) * 22547586513381982529521922867200000000000000) * (22547586513381982529521922867200000000000000 : Int) = (-2238317280406778040046398965495329150121619 : Int) * 22547586513381982529521922867200000000000000 * 11273793256690991264760961433600000000000000 := by decide +kernel
  have hBridge1129 : ((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 0 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 1 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 1 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 2 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 2 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 3 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 3 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 4 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 4 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 5 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 5 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 6 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 6 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 7 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 7 dflt).a.hi))))) = N3.frac (-2238317280406778040046398965495329150121619) (22547586513381982529521922867200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1078 hBridge1119).trans (N3.add hInt1125 hInt1126 hInt1127 hInt1128)
  have hInt1130 : (4509517302676396505904384573440000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1131 : (11273793256690991264760961433600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1132 : (22547586513381982529521922867200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1133 : ((-385851903359690208498947442873029367993591 : Int) * 11273793256690991264760961433600000000000000 + (-154528875324769521605445024604786030642269 : Int) * 4509517302676396505904384573440000000000000) * (22547586513381982529521922867200000000000000 : Int) = (-2238317267447990085705627263574718901252493 : Int) * 4509517302676396505904384573440000000000000 * 11273793256690991264760961433600000000000000 := by decide +kernel
  have hBridge1134 : ((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 0 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 1 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 1 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 2 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 2 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 3 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 3 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 4 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 4 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 5 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 5 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 6 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 6 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 7 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 7 dflt).a.lo))))) = N3.frac (-2238317267447990085705627263574718901252493) (22547586513381982529521922867200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1083 hBridge1124).trans (N3.add hInt1130 hInt1131 hInt1132 hInt1133)
  have hBridge1135 : (374999999996 : Rat) = N3.frac (374999999996) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (374999999996 : Int)
  have hBridge1136 : ((pinnedMassUnits.getD 7 0 : Nat) : Rat) = (374999999996 : Rat) := by rfl
  have hBridge1137 : ((pinnedMassUnits.getD 7 0 : Nat) : Rat) = N3.frac (374999999996) (1) := hBridge1136.trans hBridge1135
  have hInt1138 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1139 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1140 : (750000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1141 : (3000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1142 : (374999999996 : Int) * 1 * (750000000000 : Int) = (93749999999 : Int) * 1 * (3000000000000 : Int) := by decide +kernel
  have hBridge1143 : (((pinnedMassUnits.getD 7 0 : Nat) : Rat) / (denominator : Rat)) = N3.frac (93749999999) (750000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1137 hBridge771).trans (N3.div hInt1138 hInt1141 hInt1139 hInt1140 hInt1142)
  have hInt1144 : (750000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1145 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt1146 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1147 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1148 : (93749999999 : Int) * 8 * (93750000000 : Int) = (93749999999 : Int) * 750000000000 * (1 : Int) := by decide +kernel
  have hBridge1149 : ((((pinnedMassUnits.getD 7 0 : Nat) : Rat) / (denominator : Rat)) / ((1 : Rat) / (8 : Rat))) = N3.frac (93749999999) (93750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1143 hBridge777).trans (N3.div hInt1144 hInt1147 hInt1145 hInt1146 hInt1148)
  have hBridge1150 : (q11RhoPQ 7) = ((((pinnedMassUnits.getD 7 0 : Nat) : Rat) / (denominator : Rat)) / ((1 : Rat) / (8 : Rat))) := by rfl
  have hBridge1151 : (q11RhoPQ 7) = N3.frac (93749999999) (93750000000) := hBridge1150.trans hBridge1149
  have hInt1152 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt1153 : (72152276842822344094470153175040 : Int) ≠ 0 := by decide +kernel
  have hInt1154 : (180380692107055860236175382937600 : Int) ≠ 0 := by decide +kernel
  have hInt1155 : ((-41400072383440914902890143955389 : Int) * 72152276842822344094470153175040 - (-8318801775819079120291221484107 : Int) * 360761384214111720472350765875200) * (180380692107055860236175382937600 : Int) = (96968247827240349282981732573 : Int) * 360761384214111720472350765875200 * 72152276842822344094470153175040 := by decide +kernel
  have hBridge1156 : (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 7 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 8 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 8 dflt).a.hi))) = N3.frac (96968247827240349282981732573) (180380692107055860236175382937600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge403 hBridge456).trans (N3.sub hInt1152 hInt1153 hInt1154 hInt1155)
  have hInt1157 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt1158 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt1159 : (36076138421411172047235076587520 : Int) ≠ 0 := by decide +kernel
  have hInt1160 : ((-41400072374887019085427839268647 : Int) * 360761384214111720472350765875200 - (-41594008880692336624212852107277 : Int) * 360761384214111720472350765875200) * (36076138421411172047235076587520 : Int) = (19393650580531753878501283863 : Int) * 360761384214111720472350765875200 * 360761384214111720472350765875200 := by decide +kernel
  have hBridge1161 : (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 7 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 8 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 8 dflt).a.lo))) = N3.frac (19393650580531753878501283863) (36076138421411172047235076587520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge408 hBridge451).trans (N3.sub hInt1157 hInt1158 hInt1159 hInt1160)
  have hInt1162 : 0 < (1 : Int) := by decide +kernel
  have hInt1163 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1164 : (0 : Int) * 93750000000 ≤ (93749999999 : Int) * 1 := by decide +kernel
  have hBridge1165 : (0 : Rat) ≤ (q11RhoPQ 7) := by simpa only [hBridge1, hBridge1151] using N3.le hInt1162 hInt1163 hInt1164
  have hInt1166 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1167 : (180380692107055860236175382937600 : Int) ≠ 0 := by decide +kernel
  have hInt1168 : (5636896628345495632380480716800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1169 : (93749999999 : Int) * (96968247827240349282981732573 : Int) * (5636896628345495632380480716800000000000000 : Int) = (3030257744568938165817432359811922755809 : Int) * 93750000000 * 180380692107055860236175382937600 := by decide +kernel
  have hBridge1170 : ((q11RhoPQ 7) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 7 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 8 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 8 dflt).a.hi)))) = N3.frac (3030257744568938165817432359811922755809) (5636896628345495632380480716800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1151 hBridge1156).trans (N3.mul hInt1166 hInt1167 hInt1168 hInt1169)
  have hInt1171 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1172 : (36076138421411172047235076587520 : Int) ≠ 0 := by decide +kernel
  have hInt1173 : (1127379325669099126476096143360000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1174 : (93749999999 : Int) * (19393650580531753878501283863 : Int) * (1127379325669099126476096143360000000000000 : Int) = (606051580635152758509654536092582905379 : Int) * 93750000000 * 36076138421411172047235076587520 := by decide +kernel
  have hBridge1175 : ((q11RhoPQ 7) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 7 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 8 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 8 dflt).a.lo)))) = N3.frac (606051580635152758509654536092582905379) (1127379325669099126476096143360000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1151 hBridge1161).trans (N3.mul hInt1171 hInt1172 hInt1173 hInt1174)
  have hInt1176 : (22547586513381982529521922867200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1177 : (5636896628345495632380480716800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1178 : (22547586513381982529521922867200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1179 : ((-2238317280406778040046398965495329150121619 : Int) * 5636896628345495632380480716800000000000000 + (3030257744568938165817432359811922755809 : Int) * 22547586513381982529521922867200000000000000) * (22547586513381982529521922867200000000000000 : Int) = (-2226196249428502287383129236056081459098383 : Int) * 22547586513381982529521922867200000000000000 * 5636896628345495632380480716800000000000000 := by decide +kernel
  have hBridge1180 : (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 0 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 1 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 1 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 2 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 2 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 3 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 3 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 4 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 4 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 5 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 5 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 6 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 6 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 7 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 7 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 8 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 8 dflt).a.hi))))) = N3.frac (-2226196249428502287383129236056081459098383) (22547586513381982529521922867200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1129 hBridge1170).trans (N3.add hInt1176 hInt1177 hInt1178 hInt1179)
  have hInt1181 : (22547586513381982529521922867200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1182 : (1127379325669099126476096143360000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1183 : (22547586513381982529521922867200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1184 : ((-2238317267447990085705627263574718901252493 : Int) * 1127379325669099126476096143360000000000000 + (606051580635152758509654536092582905379 : Int) * 22547586513381982529521922867200000000000000) * (22547586513381982529521922867200000000000000 : Int) = (-2226196235835287030535434172852867243144913 : Int) * 22547586513381982529521922867200000000000000 * 1127379325669099126476096143360000000000000 := by decide +kernel
  have hBridge1185 : (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 0 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 1 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 1 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 2 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 2 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 3 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 3 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 4 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 4 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 5 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 5 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 6 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 6 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 7 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 7 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 8 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 8 dflt).a.lo))))) = N3.frac (-2226196235835287030535434172852867243144913) (22547586513381982529521922867200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1134 hBridge1175).trans (N3.add hInt1181 hInt1182 hInt1183 hInt1184)
  have hBridge1186 : (2334546252656 : Rat) = N3.frac (2334546252656) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2334546252656 : Int)
  have hBridge1187 : ((frequencyMassUnits.getD 0 0 : Nat) : Rat) = (2334546252656 : Rat) := by rfl
  have hBridge1188 : ((frequencyMassUnits.getD 0 0 : Nat) : Rat) = N3.frac (2334546252656) (1) := hBridge1187.trans hBridge1186
  have hInt1189 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1190 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1191 : (187500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1192 : (3000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1193 : (2334546252656 : Int) * 1 * (187500000000 : Int) = (145909140791 : Int) * 1 * (3000000000000 : Int) := by decide +kernel
  have hBridge1194 : (((frequencyMassUnits.getD 0 0 : Nat) : Rat) / (denominator : Rat)) = N3.frac (145909140791) (187500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1188 hBridge771).trans (N3.div hInt1189 hInt1192 hInt1190 hInt1191 hInt1193)
  have hInt1195 : (187500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1196 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1197 : (187500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1198 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1199 : (145909140791 : Int) * 1 * (187500000000 : Int) = (145909140791 : Int) * 187500000000 * (1 : Int) := by decide +kernel
  have hBridge1200 : ((((frequencyMassUnits.getD 0 0 : Nat) : Rat) / (denominator : Rat)) / (1 : Rat)) = N3.frac (145909140791) (187500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1194 hBridge2).trans (N3.div hInt1195 hInt1198 hInt1196 hInt1197 hInt1199)
  have hBridge1201 : (q11RhoFQ 0) = ((((frequencyMassUnits.getD 0 0 : Nat) : Rat) / (denominator : Rat)) / (1 : Rat)) := by rfl
  have hBridge1202 : (q11RhoFQ 0) = N3.frac (145909140791) (187500000000) := hBridge1201.trans hBridge1200
  have hInt1203 : (180380692107055860236175382937600 : Int) ≠ 0 := by decide +kernel
  have hInt1204 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt1205 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt1206 : ((-201168954744175271067142368352239 : Int) * 360761384214111720472350765875200 - (-262820922836301166419695159289147 : Int) * 180380692107055860236175382937600) * (360761384214111720472350765875200 : Int) = (-139516986652049375714589577415331 : Int) * 180380692107055860236175382937600 * 360761384214111720472350765875200 := by decide +kernel
  have hBridge1207 : (((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 1 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 0 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 0 dflt).a.hi))) = N3.frac (-139516986652049375714589577415331) (360761384214111720472350765875200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge547 hBridge504).trans (N3.sub hInt1203 hInt1204 hInt1205 hInt1206)
  have hInt1208 : (45095173026763965059043845734400 : Int) ≠ 0 := by decide +kernel
  have hInt1209 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt1210 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt1211 : ((-50292238685972085337373086502217 : Int) * 360761384214111720472350765875200 - (-262820922837079642172486543975889 : Int) * 45095173026763965059043845734400) * (360761384214111720472350765875200 : Int) = (-139516986650697040526498148041847 : Int) * 45095173026763965059043845734400 * 360761384214111720472350765875200 := by decide +kernel
  have hBridge1212 : (((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 1 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 0 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 0 dflt).a.lo))) = N3.frac (-139516986650697040526498148041847) (360761384214111720472350765875200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge552 hBridge499).trans (N3.sub hInt1208 hInt1209 hInt1210 hInt1211)
  have hInt1213 : 0 < (1 : Int) := by decide +kernel
  have hInt1214 : 0 < (187500000000 : Int) := by decide +kernel
  have hInt1215 : (0 : Int) * 187500000000 ≤ (145909140791 : Int) * 1 := by decide +kernel
  have hBridge1216 : (0 : Rat) ≤ (q11RhoFQ 0) := by simpa only [hBridge1, hBridge1202] using N3.le hInt1213 hInt1214 hInt1215
  have hInt1217 : (187500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1218 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt1219 : (22547586513381982529521922867200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1220 : (145909140791 : Int) * (-139516986652049375714589577415331 : Int) * (22547586513381982529521922867200000000000000 : Int) = (-6785601216049980029941235627958241586955607 : Int) * 187500000000 * 360761384214111720472350765875200 := by decide +kernel
  have hBridge1221 : ((q11RhoFQ 0) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 1 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 0 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 0 dflt).a.hi)))) = N3.frac (-6785601216049980029941235627958241586955607) (22547586513381982529521922867200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1202 hBridge1207).trans (N3.mul hInt1217 hInt1218 hInt1219 hInt1220)
  have hInt1222 : (187500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1223 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt1224 : (22547586513381982529521922867200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1225 : (145909140791 : Int) * (-139516986650697040526498148041847 : Int) * (22547586513381982529521922867200000000000000 : Int) = (-6785601215984207341489283682946204960893659 : Int) * 187500000000 * 360761384214111720472350765875200 := by decide +kernel
  have hBridge1226 : ((q11RhoFQ 0) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 1 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 0 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 0 dflt).a.lo)))) = N3.frac (-6785601215984207341489283682946204960893659) (22547586513381982529521922867200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1202 hBridge1212).trans (N3.mul hInt1222 hInt1223 hInt1224 hInt1225)
  have hInt1227 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1228 : (22547586513381982529521922867200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1229 : (22547586513381982529521922867200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1230 : ((0 : Int) * 22547586513381982529521922867200000000000000 + (-6785601216049980029941235627958241586955607 : Int) * 1) * (22547586513381982529521922867200000000000000 : Int) = (-6785601216049980029941235627958241586955607 : Int) * 1 * 22547586513381982529521922867200000000000000 := by decide +kernel
  have hBridge1231 : ((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 1 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 0 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 0 dflt).a.hi))))) = N3.frac (-6785601216049980029941235627958241586955607) (22547586513381982529521922867200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge1221).trans (N3.add hInt1227 hInt1228 hInt1229 hInt1230)
  have hInt1232 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1233 : (22547586513381982529521922867200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1234 : (22547586513381982529521922867200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1235 : ((0 : Int) * 22547586513381982529521922867200000000000000 + (-6785601215984207341489283682946204960893659 : Int) * 1) * (22547586513381982529521922867200000000000000 : Int) = (-6785601215984207341489283682946204960893659 : Int) * 1 * 22547586513381982529521922867200000000000000 := by decide +kernel
  have hBridge1236 : ((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 1 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 0 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 0 dflt).a.lo))))) = N3.frac (-6785601215984207341489283682946204960893659) (22547586513381982529521922867200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge1226).trans (N3.add hInt1232 hInt1233 hInt1234 hInt1235)
  have hBridge1237 : (652078675810 : Rat) = N3.frac (652078675810) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (652078675810 : Int)
  have hBridge1238 : ((frequencyMassUnits.getD 1 0 : Nat) : Rat) = (652078675810 : Rat) := by rfl
  have hBridge1239 : ((frequencyMassUnits.getD 1 0 : Nat) : Rat) = N3.frac (652078675810) (1) := hBridge1238.trans hBridge1237
  have hInt1240 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1241 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1242 : (300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1243 : (3000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1244 : (652078675810 : Int) * 1 * (300000000000 : Int) = (65207867581 : Int) * 1 * (3000000000000 : Int) := by decide +kernel
  have hBridge1245 : (((frequencyMassUnits.getD 1 0 : Nat) : Rat) / (denominator : Rat)) = N3.frac (65207867581) (300000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1239 hBridge771).trans (N3.div hInt1240 hInt1243 hInt1241 hInt1242 hInt1244)
  have hInt1246 : (300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1247 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1248 : (300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1249 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1250 : (65207867581 : Int) * 1 * (300000000000 : Int) = (65207867581 : Int) * 300000000000 * (1 : Int) := by decide +kernel
  have hBridge1251 : ((((frequencyMassUnits.getD 1 0 : Nat) : Rat) / (denominator : Rat)) / (1 : Rat)) = N3.frac (65207867581) (300000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1245 hBridge2).trans (N3.div hInt1246 hInt1249 hInt1247 hInt1248 hInt1250)
  have hBridge1252 : (q11RhoFQ 1) = ((((frequencyMassUnits.getD 1 0 : Nat) : Rat) / (denominator : Rat)) / (1 : Rat)) := by rfl
  have hBridge1253 : (q11RhoFQ 1) = N3.frac (65207867581) (300000000000) := hBridge1252.trans hBridge1251
  have hInt1254 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt1255 : (45095173026763965059043845734400 : Int) ≠ 0 := by decide +kernel
  have hInt1256 : (72152276842822344094470153175040 : Int) ≠ 0 := by decide +kernel
  have hInt1257 : ((-514028489565075810631361329697481 : Int) * 45095173026763965059043845734400 - (-50292238685972085337373086502217 : Int) * 360761384214111720472350765875200) * (72152276842822344094470153175040 : Int) = (-22338116015459825586475327535949 : Int) * 360761384214111720472350765875200 * 45095173026763965059043845734400 := by decide +kernel
  have hBridge1258 : (((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 2 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 1 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 1 dflt).a.hi))) = N3.frac (-22338116015459825586475327535949) (72152276842822344094470153175040) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge595 hBridge552).trans (N3.sub hInt1254 hInt1255 hInt1256 hInt1257)
  have hInt1259 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt1260 : (180380692107055860236175382937600 : Int) ≠ 0 := by decide +kernel
  have hInt1261 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt1262 : ((-514028489564501951196061285010739 : Int) * 180380692107055860236175382937600 - (-201168954744175271067142368352239 : Int) * 360761384214111720472350765875200) * (360761384214111720472350765875200 : Int) = (-111690580076151409061776548306261 : Int) * 360761384214111720472350765875200 * 180380692107055860236175382937600 := by decide +kernel
  have hBridge1263 : (((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 2 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 1 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 1 dflt).a.lo))) = N3.frac (-111690580076151409061776548306261) (360761384214111720472350765875200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge600 hBridge547).trans (N3.sub hInt1259 hInt1260 hInt1261 hInt1262)
  have hInt1264 : 0 < (1 : Int) := by decide +kernel
  have hInt1265 : 0 < (300000000000 : Int) := by decide +kernel
  have hInt1266 : (0 : Int) * 300000000000 ≤ (65207867581 : Int) * 1 := by decide +kernel
  have hBridge1267 : (0 : Rat) ≤ (q11RhoFQ 1) := by simpa only [hBridge1, hBridge1253] using N3.le hInt1264 hInt1265 hInt1266
  have hInt1268 : (300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1269 : (72152276842822344094470153175040 : Int) ≠ 0 := by decide +kernel
  have hInt1270 : (7215227684282234409447015317504000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1271 : (65207867581 : Int) * (-22338116015459825586475327535949 : Int) * (7215227684282234409447015317504000000000000 : Int) = (-485540303715039885222746274162588469723123 : Int) * 300000000000 * 72152276842822344094470153175040 := by decide +kernel
  have hBridge1272 : ((q11RhoFQ 1) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 2 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 1 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 1 dflt).a.hi)))) = N3.frac (-485540303715039885222746274162588469723123) (7215227684282234409447015317504000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1253 hBridge1258).trans (N3.mul hInt1268 hInt1269 hInt1270 hInt1271)
  have hInt1273 : (300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1274 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt1275 : (36076138421411172047235076587520000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1276 : (65207867581 : Int) * (-111690580076151409061776548306261 : Int) * (36076138421411172047235076587520000000000000 : Int) = (-2427701518550252659402296203521972373741547 : Int) * 300000000000 * 360761384214111720472350765875200 := by decide +kernel
  have hBridge1277 : ((q11RhoFQ 1) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 2 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 1 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 1 dflt).a.lo)))) = N3.frac (-2427701518550252659402296203521972373741547) (36076138421411172047235076587520000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1253 hBridge1263).trans (N3.mul hInt1273 hInt1274 hInt1275 hInt1276)
  have hInt1278 : (22547586513381982529521922867200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1279 : (7215227684282234409447015317504000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1280 : (180380692107055860236175382937600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1281 : ((-6785601216049980029941235627958241586955607 : Int) * 7215227684282234409447015317504000000000000 + (-485540303715039885222746274162588469723123 : Int) * 22547586513381982529521922867200000000000000) * (180380692107055860236175382937600000000000000 : Int) = (-66423317321275837370098541877730644438722931 : Int) * 22547586513381982529521922867200000000000000 * 7215227684282234409447015317504000000000000 := by decide +kernel
  have hBridge1282 : (((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 1 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 0 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 2 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 1 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 1 dflt).a.hi))))) = N3.frac (-66423317321275837370098541877730644438722931) (180380692107055860236175382937600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1231 hBridge1272).trans (N3.add hInt1278 hInt1279 hInt1280 hInt1281)
  have hInt1283 : (22547586513381982529521922867200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1284 : (36076138421411172047235076587520000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1285 : (180380692107055860236175382937600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1286 : ((-6785601215984207341489283682946204960893659 : Int) * 36076138421411172047235076587520000000000000 + (-2427701518550252659402296203521972373741547 : Int) * 22547586513381982529521922867200000000000000) * (180380692107055860236175382937600000000000000 : Int) = (-66423317320624922028925750481179501555857007 : Int) * 22547586513381982529521922867200000000000000 * 36076138421411172047235076587520000000000000 := by decide +kernel
  have hBridge1287 : (((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 1 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 0 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 2 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 1 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 1 dflt).a.lo))))) = N3.frac (-66423317320624922028925750481179501555857007) (180380692107055860236175382937600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1236 hBridge1277).trans (N3.add hInt1283 hInt1284 hInt1285 hInt1286)
  have hBridge1288 : (13375071534 : Rat) = N3.frac (13375071534) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13375071534 : Int)
  have hBridge1289 : ((frequencyMassUnits.getD 2 0 : Nat) : Rat) = (13375071534 : Rat) := by rfl
  have hBridge1290 : ((frequencyMassUnits.getD 2 0 : Nat) : Rat) = N3.frac (13375071534) (1) := hBridge1289.trans hBridge1288
  have hInt1291 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1292 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1293 : (500000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1294 : (3000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1295 : (13375071534 : Int) * 1 * (500000000000 : Int) = (2229178589 : Int) * 1 * (3000000000000 : Int) := by decide +kernel
  have hBridge1296 : (((frequencyMassUnits.getD 2 0 : Nat) : Rat) / (denominator : Rat)) = N3.frac (2229178589) (500000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1290 hBridge771).trans (N3.div hInt1291 hInt1294 hInt1292 hInt1293 hInt1295)
  have hInt1297 : (500000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1298 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1299 : (500000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1300 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1301 : (2229178589 : Int) * 1 * (500000000000 : Int) = (2229178589 : Int) * 500000000000 * (1 : Int) := by decide +kernel
  have hBridge1302 : ((((frequencyMassUnits.getD 2 0 : Nat) : Rat) / (denominator : Rat)) / (1 : Rat)) = N3.frac (2229178589) (500000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1296 hBridge2).trans (N3.div hInt1297 hInt1300 hInt1298 hInt1299 hInt1301)
  have hBridge1303 : (q11RhoFQ 2) = ((((frequencyMassUnits.getD 2 0 : Nat) : Rat) / (denominator : Rat)) / (1 : Rat)) := by rfl
  have hBridge1304 : (q11RhoFQ 2) = N3.frac (2229178589) (500000000000) := hBridge1303.trans hBridge1302
  have hInt1305 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt1306 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt1307 : (90190346053527930118087691468800 : Int) ≠ 0 := by decide +kernel
  have hInt1308 : ((-605291196800565099559119396707991 : Int) * 360761384214111720472350765875200 - (-514028489564501951196061285010739 : Int) * 360761384214111720472350765875200) * (90190346053527930118087691468800 : Int) = (-22815676809015787090764527924313 : Int) * 360761384214111720472350765875200 * 360761384214111720472350765875200 := by decide +kernel
  have hBridge1309 : (((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 3 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 2 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 2 dflt).a.hi))) = N3.frac (-22815676809015787090764527924313) (90190346053527930118087691468800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge643 hBridge600).trans (N3.sub hInt1305 hInt1306 hInt1307 hInt1308)
  have hInt1310 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt1311 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt1312 : (45095173026763965059043845734400 : Int) ≠ 0 := by decide +kernel
  have hInt1313 : ((-605291196799172774853853992021249 : Int) * 360761384214111720472350765875200 - (-514028489565075810631361329697481 : Int) * 360761384214111720472350765875200) * (45095173026763965059043845734400 : Int) = (-11407838404262120527811582790471 : Int) * 360761384214111720472350765875200 * 360761384214111720472350765875200 := by decide +kernel
  have hBridge1314 : (((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 3 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 2 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 2 dflt).a.lo))) = N3.frac (-11407838404262120527811582790471) (45095173026763965059043845734400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge648 hBridge595).trans (N3.sub hInt1310 hInt1311 hInt1312 hInt1313)
  have hInt1315 : 0 < (1 : Int) := by decide +kernel
  have hInt1316 : 0 < (500000000000 : Int) := by decide +kernel
  have hInt1317 : (0 : Int) * 500000000000 ≤ (2229178589 : Int) * 1 := by decide +kernel
  have hBridge1318 : (0 : Rat) ≤ (q11RhoFQ 2) := by simpa only [hBridge1, hBridge1304] using N3.le hInt1315 hInt1316 hInt1317
  have hInt1319 : (500000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1320 : (90190346053527930118087691468800 : Int) ≠ 0 := by decide +kernel
  have hInt1321 : (45095173026763965059043845734400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1322 : (2229178589 : Int) * (-22815676809015787090764527924313 : Int) * (45095173026763965059043845734400000000000000 : Int) = (-50860218236201834745714885289571152134357 : Int) * 500000000000 * 90190346053527930118087691468800 := by decide +kernel
  have hBridge1323 : ((q11RhoFQ 2) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 3 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 2 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 2 dflt).a.hi)))) = N3.frac (-50860218236201834745714885289571152134357) (45095173026763965059043845734400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1304 hBridge1309).trans (N3.mul hInt1319 hInt1320 hInt1321 hInt1322)
  have hInt1324 : (500000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1325 : (45095173026763965059043845734400 : Int) ≠ 0 := by decide +kernel
  have hInt1326 : (22547586513381982529521922867200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1327 : (2229178589 : Int) * (-11407838404262120527811582790471 : Int) * (22547586513381982529521922867200000000000000 : Int) = (-25430109117553045424334959382718826425419 : Int) * 500000000000 * 45095173026763965059043845734400 := by decide +kernel
  have hBridge1328 : ((q11RhoFQ 2) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 3 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 2 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 2 dflt).a.lo)))) = N3.frac (-25430109117553045424334959382718826425419) (22547586513381982529521922867200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1304 hBridge1314).trans (N3.mul hInt1324 hInt1325 hInt1326 hInt1327)
  have hInt1329 : (180380692107055860236175382937600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1330 : (45095173026763965059043845734400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1331 : (180380692107055860236175382937600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1332 : ((-66423317321275837370098541877730644438722931 : Int) * 45095173026763965059043845734400000000000000 + (-50860218236201834745714885289571152134357 : Int) * 180380692107055860236175382937600000000000000) * (180380692107055860236175382937600000000000000 : Int) = (-66626758194220644709081401418888929047260359 : Int) * 180380692107055860236175382937600000000000000 * 45095173026763965059043845734400000000000000 := by decide +kernel
  have hBridge1333 : ((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 1 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 0 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 2 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 1 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 3 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 2 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 2 dflt).a.hi))))) = N3.frac (-66626758194220644709081401418888929047260359) (180380692107055860236175382937600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1282 hBridge1323).trans (N3.add hInt1329 hInt1330 hInt1331 hInt1332)
  have hInt1334 : (180380692107055860236175382937600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1335 : (22547586513381982529521922867200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1336 : (180380692107055860236175382937600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1337 : ((-66423317320624922028925750481179501555857007 : Int) * 22547586513381982529521922867200000000000000 + (-25430109117553045424334959382718826425419 : Int) * 180380692107055860236175382937600000000000000) * (180380692107055860236175382937600000000000000 : Int) = (-66626758193565346392320430156241252167260359 : Int) * 180380692107055860236175382937600000000000000 * 22547586513381982529521922867200000000000000 := by decide +kernel
  have hBridge1338 : ((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 1 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 0 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 2 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 1 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 3 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 2 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 2 dflt).a.lo))))) = N3.frac (-66626758193565346392320430156241252167260359) (180380692107055860236175382937600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1287 hBridge1328).trans (N3.add hInt1334 hInt1335 hInt1336 hInt1337)
  have hBridge1339 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge1340 : ((frequencyMassUnits.getD 3 0 : Nat) : Rat) = (0 : Rat) := by rfl
  have hBridge1341 : ((frequencyMassUnits.getD 3 0 : Nat) : Rat) = N3.frac (0) (1) := hBridge1340.trans hBridge1339
  have hInt1342 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1343 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1344 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1345 : (3000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1346 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (3000000000000 : Int) := by decide +kernel
  have hBridge1347 : (((frequencyMassUnits.getD 3 0 : Nat) : Rat) / (denominator : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1341 hBridge771).trans (N3.div hInt1342 hInt1345 hInt1343 hInt1344 hInt1346)
  have hInt1348 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1349 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1350 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1351 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1352 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge1353 : ((((frequencyMassUnits.getD 3 0 : Nat) : Rat) / (denominator : Rat)) / (1 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1347 hBridge2).trans (N3.div hInt1348 hInt1351 hInt1349 hInt1350 hInt1352)
  have hBridge1354 : (q11RhoFQ 3) = ((((frequencyMassUnits.getD 3 0 : Nat) : Rat) / (denominator : Rat)) / (1 : Rat)) := by rfl
  have hBridge1355 : (q11RhoFQ 3) = N3.frac (0) (1) := hBridge1354.trans hBridge1353
  have hInt1356 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt1357 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt1358 : (90190346053527930118087691468800 : Int) ≠ 0 := by decide +kernel
  have hInt1359 : ((-681926998897024010843844272077557 : Int) * 360761384214111720472350765875200 - (-605291196799172774853853992021249 : Int) * 360761384214111720472350765875200) * (90190346053527930118087691468800 : Int) = (-19158950524462808997497570014077 : Int) * 360761384214111720472350765875200 * 360761384214111720472350765875200 := by decide +kernel
  have hBridge1360 : (((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 4 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 3 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 3 dflt).a.hi))) = N3.frac (-19158950524462808997497570014077) (90190346053527930118087691468800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge691 hBridge648).trans (N3.sub hInt1356 hInt1357 hInt1358 hInt1359)
  have hInt1361 : (72152276842822344094470153175040 : Int) ≠ 0 := by decide +kernel
  have hInt1362 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt1363 : (45095173026763965059043845734400 : Int) ≠ 0 := by decide +kernel
  have hInt1364 : ((-136385399779290030281708845478163 : Int) * 360761384214111720472350765875200 - (-605291196800565099559119396707991 : Int) * 72152276842822344094470153175040) * (45095173026763965059043845734400 : Int) = (-9579475261985631481178103835353 : Int) * 72152276842822344094470153175040 * 360761384214111720472350765875200 := by decide +kernel
  have hBridge1365 : (((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 4 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 3 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 3 dflt).a.lo))) = N3.frac (-9579475261985631481178103835353) (45095173026763965059043845734400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge696 hBridge643).trans (N3.sub hInt1361 hInt1362 hInt1363 hInt1364)
  have hInt1366 : 0 < (1 : Int) := by decide +kernel
  have hInt1367 : 0 < (1 : Int) := by decide +kernel
  have hInt1368 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge1369 : (0 : Rat) ≤ (q11RhoFQ 3) := by simpa only [hBridge1, hBridge1355] using N3.le hInt1366 hInt1367 hInt1368
  have hInt1370 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1371 : (90190346053527930118087691468800 : Int) ≠ 0 := by decide +kernel
  have hInt1372 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1373 : (0 : Int) * (-19158950524462808997497570014077 : Int) * (1 : Int) = (0 : Int) * 1 * 90190346053527930118087691468800 := by decide +kernel
  have hBridge1374 : ((q11RhoFQ 3) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 4 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 3 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 3 dflt).a.hi)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1355 hBridge1360).trans (N3.mul hInt1370 hInt1371 hInt1372 hInt1373)
  have hInt1375 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1376 : (45095173026763965059043845734400 : Int) ≠ 0 := by decide +kernel
  have hInt1377 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1378 : (0 : Int) * (-9579475261985631481178103835353 : Int) * (1 : Int) = (0 : Int) * 1 * 45095173026763965059043845734400 := by decide +kernel
  have hBridge1379 : ((q11RhoFQ 3) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 4 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 3 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 3 dflt).a.lo)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1355 hBridge1365).trans (N3.mul hInt1375 hInt1376 hInt1377 hInt1378)
  have hInt1380 : (180380692107055860236175382937600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1381 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1382 : (180380692107055860236175382937600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1383 : ((-66626758194220644709081401418888929047260359 : Int) * 1 + (0 : Int) * 180380692107055860236175382937600000000000000) * (180380692107055860236175382937600000000000000 : Int) = (-66626758194220644709081401418888929047260359 : Int) * 180380692107055860236175382937600000000000000 * 1 := by decide +kernel
  have hBridge1384 : (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 1 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 0 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 2 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 1 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 3 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 2 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 4 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 3 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 3 dflt).a.hi))))) = N3.frac (-66626758194220644709081401418888929047260359) (180380692107055860236175382937600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1333 hBridge1374).trans (N3.add hInt1380 hInt1381 hInt1382 hInt1383)
  have hInt1385 : (180380692107055860236175382937600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1386 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1387 : (180380692107055860236175382937600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1388 : ((-66626758193565346392320430156241252167260359 : Int) * 1 + (0 : Int) * 180380692107055860236175382937600000000000000) * (180380692107055860236175382937600000000000000 : Int) = (-66626758193565346392320430156241252167260359 : Int) * 180380692107055860236175382937600000000000000 * 1 := by decide +kernel
  have hBridge1389 : (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 1 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 0 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 2 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 1 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 3 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 2 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 4 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 3 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 3 dflt).a.lo))))) = N3.frac (-66626758193565346392320430156241252167260359) (180380692107055860236175382937600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1338 hBridge1379).trans (N3.add hInt1385 hInt1386 hInt1387 hInt1388)
  have hInt1390 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt1391 : (72152276842822344094470153175040 : Int) ≠ 0 := by decide +kernel
  have hInt1392 : (180380692107055860236175382937600 : Int) ≠ 0 := by decide +kernel
  have hInt1393 : ((-141342788568533991137472358814553 : Int) * 72152276842822344094470153175040 - (-8318801775819079120291221484107 : Int) * 360761384214111720472350765875200) * (180380692107055860236175382937600 : Int) = (-49874389844719297768008125697009 : Int) * 360761384214111720472350765875200 * 72152276842822344094470153175040 := by decide +kernel
  have hBridge1394 : (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 0 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 8 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 8 dflt).a.hi))) = N3.frac (-49874389844719297768008125697009) (180380692107055860236175382937600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge67 hBridge456).trans (N3.sub hInt1390 hInt1391 hInt1392 hInt1393)
  have hInt1395 : (9019034605352793011808769146880 : Int) ≠ 0 := by decide +kernel
  have hInt1396 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt1397 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt1398 : ((-3533569714140675970240222294611 : Int) * 360761384214111720472350765875200 - (-41594008880692336624212852107277 : Int) * 9019034605352793011808769146880) * (360761384214111720472350765875200 : Int) = (-99748779684934702185396039677163 : Int) * 9019034605352793011808769146880 * 360761384214111720472350765875200 := by decide +kernel
  have hBridge1399 : (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 0 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 8 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 8 dflt).a.lo))) = N3.frac (-99748779684934702185396039677163) (360761384214111720472350765875200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge72 hBridge451).trans (N3.sub hInt1395 hInt1396 hInt1397 hInt1398)
  have hInt1400 : (36076138421411172047235076587520 : Int) ≠ 0 := by decide +kernel
  have hInt1401 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt1402 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt1403 : ((-18239074882242617588383359390639 : Int) * 360761384214111720472350765875200 - (-149597717607527791884022991599533 : Int) * 36076138421411172047235076587520) * (360761384214111720472350765875200 : Int) = (-32793031214898383999810602306857 : Int) * 36076138421411172047235076587520 * 360761384214111720472350765875200 := by decide +kernel
  have hBridge1404 : (((q11EdgeS005G003082Xp * q11EdgeS005G003082E0.l.hi) + (q11EdgeS005G003082Yp * q11EdgeS005G003082E0.a.lo)) - ((q11EdgeS005G003082Xp * q11EdgeS005G003082E2.l.lo) + (q11EdgeS005G003082Yp * q11EdgeS005G003082E2.a.hi))) = N3.frac (-32793031214898383999810602306857) (360761384214111720472350765875200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge727 hBridge768).trans (N3.sub hInt1400 hInt1401 hInt1402 hInt1403)
  have hInt1405 : (5636896628345495632380480716800 : Int) ≠ 0 := by decide +kernel
  have hInt1406 : (14430455368564468818894030635008 : Int) ≠ 0 := by decide +kernel
  have hInt1407 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt1408 : ((-2849855450338245314547534519057 : Int) * 14430455368564468818894030635008 - (-5983908704340435358172228651451 : Int) * 5636896628345495632380480716800) * (360761384214111720472350765875200 : Int) = (-32793031213136816176736492933373 : Int) * 5636896628345495632380480716800 * 14430455368564468818894030635008 := by decide +kernel
  have hBridge1409 : (((q11EdgeS005G003082Xp * q11EdgeS005G003082E0.l.lo) + (q11EdgeS005G003082Yp * q11EdgeS005G003082E0.a.hi)) - ((q11EdgeS005G003082Xp * q11EdgeS005G003082E2.l.hi) + (q11EdgeS005G003082Yp * q11EdgeS005G003082E2.a.lo))) = N3.frac (-32793031213136816176736492933373) (360761384214111720472350765875200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge732 hBridge763).trans (N3.sub hInt1405 hInt1406 hInt1407 hInt1408)
  have hInt1410 : (180380692107055860236175382937600 : Int) ≠ 0 := by decide +kernel
  have hInt1411 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt1412 : (14430455368564468818894030635008 : Int) ≠ 0 := by decide +kernel
  have hInt1413 : ((-49874389844719297768008125697009 : Int) * 360761384214111720472350765875200 + (-32793031214898383999810602306857 : Int) * 180380692107055860236175382937600) * (14430455368564468818894030635008 : Int) = (-5301672436173479181433074148035 : Int) * 180380692107055860236175382937600 * 360761384214111720472350765875200 := by decide +kernel
  have hBridge1414 : ((((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 0 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 8 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G003082Xp * q11EdgeS005G003082E0.l.hi) + (q11EdgeS005G003082Yp * q11EdgeS005G003082E0.a.lo)) - ((q11EdgeS005G003082Xp * q11EdgeS005G003082E2.l.lo) + (q11EdgeS005G003082Yp * q11EdgeS005G003082E2.a.hi)))) = N3.frac (-5301672436173479181433074148035) (14430455368564468818894030635008) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1394 hBridge1404).trans (N3.add hInt1410 hInt1411 hInt1412 hInt1413)
  have hInt1415 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt1416 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt1417 : (45095173026763965059043845734400 : Int) ≠ 0 := by decide +kernel
  have hInt1418 : ((-99748779684934702185396039677163 : Int) * 360761384214111720472350765875200 + (-32793031213136816176736492933373 : Int) * 360761384214111720472350765875200) * (45095173026763965059043845734400 : Int) = (-16567726362258939795266566576317 : Int) * 360761384214111720472350765875200 * 360761384214111720472350765875200 := by decide +kernel
  have hBridge1419 : ((((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 0 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 8 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G003082Xp * q11EdgeS005G003082E0.l.lo) + (q11EdgeS005G003082Yp * q11EdgeS005G003082E0.a.hi)) - ((q11EdgeS005G003082Xp * q11EdgeS005G003082E2.l.hi) + (q11EdgeS005G003082Yp * q11EdgeS005G003082E2.a.lo)))) = N3.frac (-16567726362258939795266566576317) (45095173026763965059043845734400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1399 hBridge1409).trans (N3.add hInt1415 hInt1416 hInt1417 hInt1418)
  have hInt1420 : (1640552837735011601 : Int) ≠ 0 := by decide +kernel
  have hInt1421 : (65536000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1422 : (537576353869008601415680000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1423 : (-2046163174913400000 : Int) * (157148464642155793327314923 : Int) * (537576353869008601415680000000000000000 : Int) = (-1607757006724798399406259126842075263341 : Int) * 1640552837735011601 * 65536000000000000000000000 := by decide +kernel
  have hBridge1424 : (q11EdgeS005G003082Xp * q11EdgeGlobals082L11.hi) = N3.frac (-1607757006724798399406259126842075263341) (537576353869008601415680000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge8).trans (N3.mul hInt1420 hInt1421 hInt1422 hInt1423)
  have hInt1425 : (1640552837735011601 : Int) ≠ 0 := by decide +kernel
  have hInt1426 : (524288000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1427 : (4300610830952068811325440000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1428 : (-2046163174913400000 : Int) * (1257187716482548928405104471 : Int) * (4300610830952068811325440000000000000000 : Int) = (-12862056047100298455954237566940866889057 : Int) * 1640552837735011601 * 524288000000000000000000000 := by decide +kernel
  have hBridge1429 : (q11EdgeS005G003082Xp * q11EdgeGlobals082L11.lo) = N3.frac (-12862056047100298455954237566940866889057) (4300610830952068811325440000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge7).trans (N3.mul hInt1425 hInt1426 hInt1427 hInt1428)
  have hInt1430 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt1431 : (5636896628345495632380480716800 : Int) ≠ 0 := by decide +kernel
  have hInt1432 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt1433 : ((-262820922837079642172486543975889 : Int) * 5636896628345495632380480716800 - (-2849855450338245314547534519057 : Int) * 360761384214111720472350765875200) * (360761384214111720472350765875200 : Int) = (-80430174015431942041444334756241 : Int) * 360761384214111720472350765875200 * 5636896628345495632380480716800 := by decide +kernel
  have hBridge1434 : (((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 0 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G003082Xp * q11EdgeS005G003082E0.l.lo) + (q11EdgeS005G003082Yp * q11EdgeS005G003082E0.a.hi))) = N3.frac (-80430174015431942041444334756241) (360761384214111720472350765875200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge499 hBridge732).trans (N3.sub hInt1430 hInt1431 hInt1432 hInt1433)
  have hInt1435 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt1436 : (36076138421411172047235076587520 : Int) ≠ 0 := by decide +kernel
  have hInt1437 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt1438 : ((-262820922836301166419695159289147 : Int) * 36076138421411172047235076587520 - (-18239074882242617588383359390639 : Int) * 360761384214111720472350765875200) * (360761384214111720472350765875200 : Int) = (-80430174013874990535861565382757 : Int) * 360761384214111720472350765875200 * 36076138421411172047235076587520 := by decide +kernel
  have hBridge1439 : (((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 0 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G003082Xp * q11EdgeS005G003082E0.l.hi) + (q11EdgeS005G003082Yp * q11EdgeS005G003082E0.a.lo))) = N3.frac (-80430174013874990535861565382757) (360761384214111720472350765875200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge504 hBridge727).trans (N3.sub hInt1435 hInt1436 hInt1437 hInt1438)
  have hInt1440 : (537576353869008601415680000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1441 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt1442 : (2201912745447459231398625280000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1443 : ((-1607757006724798399406259126842075263341 : Int) * 360761384214111720472350765875200 + (-80430174015431942041444334756241 : Int) * 537576353869008601415680000000000000000) * (2201912745447459231398625280000000000000000 : Int) = (-7076279523369432093342087278297587788410361 : Int) * 537576353869008601415680000000000000000 * 360761384214111720472350765875200 := by decide +kernel
  have hBridge1444 : ((q11EdgeS005G003082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 0 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G003082Xp * q11EdgeS005G003082E0.l.lo) + (q11EdgeS005G003082Yp * q11EdgeS005G003082E0.a.hi)))) = N3.frac (-7076279523369432093342087278297587788410361) (2201912745447459231398625280000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1424 hBridge1434).trans (N3.add hInt1440 hInt1441 hInt1442 hInt1443)
  have hInt1445 : (4300610830952068811325440000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1446 : (360761384214111720472350765875200 : Int) ≠ 0 := by decide +kernel
  have hInt1447 : (2201912745447459231398625280000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1448 : ((-12862056047100298455954237566940866889057 : Int) * 360761384214111720472350765875200 + (-80430174013874990535861565382757 : Int) * 4300610830952068811325440000000000000000) * (2201912745447459231398625280000000000000000 : Int) = (-7076279519930507780980927821424340302275309 : Int) * 4300610830952068811325440000000000000000 * 360761384214111720472350765875200 := by decide +kernel
  have hBridge1449 : ((q11EdgeS005G003082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 0 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G003082Xp * q11EdgeS005G003082E0.l.hi) + (q11EdgeS005G003082Yp * q11EdgeS005G003082E0.a.lo)))) = N3.frac (-7076279519930507780980927821424340302275309) (2201912745447459231398625280000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1429 hBridge1439).trans (N3.add hInt1445 hInt1446 hInt1447 hInt1448)
  have hInt1450 : (2201912745447459231398625280000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1451 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1452 : (2201912745447459231398625280000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1453 : ((-7076279523369432093342087278297587788410361 : Int) * 1 + (0 : Int) * 2201912745447459231398625280000000000000000) * (2201912745447459231398625280000000000000000 : Int) = (-7076279523369432093342087278297587788410361 : Int) * 2201912745447459231398625280000000000000000 * 1 := by decide +kernel
  have hBridge1454 : (((q11EdgeS005G003082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 0 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G003082Xp * q11EdgeS005G003082E0.l.lo) + (q11EdgeS005G003082Yp * q11EdgeS005G003082E0.a.hi)))) + (0 : Rat)) = N3.frac (-7076279523369432093342087278297587788410361) (2201912745447459231398625280000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1444 hBridge1).trans (N3.add hInt1450 hInt1451 hInt1452 hInt1453)
  have hInt1455 : (2201912745447459231398625280000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1456 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1457 : (2201912745447459231398625280000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1458 : ((-7076279519930507780980927821424340302275309 : Int) * 1 + (0 : Int) * 2201912745447459231398625280000000000000000) * (2201912745447459231398625280000000000000000 : Int) = (-7076279519930507780980927821424340302275309 : Int) * 2201912745447459231398625280000000000000000 * 1 := by decide +kernel
  have hBridge1459 : (((q11EdgeS005G003082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 0 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G003082Xp * q11EdgeS005G003082E0.l.hi) + (q11EdgeS005G003082Yp * q11EdgeS005G003082E0.a.lo)))) + (0 : Rat)) = N3.frac (-7076279519930507780980927821424340302275309) (2201912745447459231398625280000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1449 hBridge1).trans (N3.add hInt1455 hInt1456 hInt1457 hInt1458)
  have hInt1460 : (14430455368564468818894030635008 : Int) ≠ 0 := by decide +kernel
  have hInt1461 : (2201912745447459231398625280000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1462 : (1100956372723729615699312640000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1463 : ((-5301672436173479181433074148035 : Int) * 2201912745447459231398625280000000000000000 - (-7076279519930507780980927821424340302275309 : Int) * 14430455368564468818894030635008) * (1100956372723729615699312640000000000000000 : Int) = (3133654253055045823059351686283230331801717 : Int) * 14430455368564468818894030635008 * 2201912745447459231398625280000000000000000 := by decide +kernel
  have hBridge1464 : (((((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 0 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 8 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G003082Xp * q11EdgeS005G003082E0.l.hi) + (q11EdgeS005G003082Yp * q11EdgeS005G003082E0.a.lo)) - ((q11EdgeS005G003082Xp * q11EdgeS005G003082E2.l.lo) + (q11EdgeS005G003082Yp * q11EdgeS005G003082E2.a.hi)))) - (((q11EdgeS005G003082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 0 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G003082Xp * q11EdgeS005G003082E0.l.hi) + (q11EdgeS005G003082Yp * q11EdgeS005G003082E0.a.lo)))) + (0 : Rat))) = N3.frac (3133654253055045823059351686283230331801717) (1100956372723729615699312640000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1414 hBridge1459).trans (N3.sub hInt1460 hInt1461 hInt1462 hInt1463)
  have hInt1465 : (45095173026763965059043845734400 : Int) ≠ 0 := by decide +kernel
  have hInt1466 : (2201912745447459231398625280000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1467 : (2201912745447459231398625280000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1468 : ((-16567726362258939795266566576317 : Int) * 2201912745447459231398625280000000000000000 - (-7076279523369432093342087278297587788410361 : Int) * 45095173026763965059043845734400) * (2201912745447459231398625280000000000000000 : Int) = (6267308509587257298651336957188359272785361 : Int) * 45095173026763965059043845734400 * 2201912745447459231398625280000000000000000 := by decide +kernel
  have hBridge1469 : (((((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 0 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 8 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G003082Xp * q11EdgeS005G003082E0.l.lo) + (q11EdgeS005G003082Yp * q11EdgeS005G003082E0.a.hi)) - ((q11EdgeS005G003082Xp * q11EdgeS005G003082E2.l.hi) + (q11EdgeS005G003082Yp * q11EdgeS005G003082E2.a.lo)))) - (((q11EdgeS005G003082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 0 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G003082Xp * q11EdgeS005G003082E0.l.lo) + (q11EdgeS005G003082Yp * q11EdgeS005G003082E0.a.hi)))) + (0 : Rat))) = N3.frac (6267308509587257298651336957188359272785361) (2201912745447459231398625280000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1419 hBridge1454).trans (N3.sub hInt1465 hInt1466 hInt1467 hInt1468)
  have hInt1470 : 0 < (1 : Int) := by decide +kernel
  have hInt1471 : 0 < (1 : Int) := by decide +kernel
  have hInt1472 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge1473 : (0 : Rat) ≤ (2 : Rat) := by simpa only [hBridge1, hBridge3] using N3.le hInt1470 hInt1471 hInt1472
  have hInt1474 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1475 : (22547586513381982529521922867200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1476 : (11273793256690991264760961433600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1477 : (2 : Int) * (-2226196249428502287383129236056081459098383 : Int) * (11273793256690991264760961433600000000000000 : Int) = (-2226196249428502287383129236056081459098383 : Int) * 1 * 22547586513381982529521922867200000000000000 := by decide +kernel
  have hBridge1478 : ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 0 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 1 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 1 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 2 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 2 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 3 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 3 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 4 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 4 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 5 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 5 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 6 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 6 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 7 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 7 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 8 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 8 dflt).a.hi)))))) = N3.frac (-2226196249428502287383129236056081459098383) (11273793256690991264760961433600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1180).trans (N3.mul hInt1474 hInt1475 hInt1476 hInt1477)
  have hInt1479 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1480 : (22547586513381982529521922867200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1481 : (11273793256690991264760961433600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1482 : (2 : Int) * (-2226196235835287030535434172852867243144913 : Int) * (11273793256690991264760961433600000000000000 : Int) = (-2226196235835287030535434172852867243144913 : Int) * 1 * 22547586513381982529521922867200000000000000 := by decide +kernel
  have hBridge1483 : ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 0 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 1 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 1 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 2 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 2 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 3 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 3 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 4 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 4 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 5 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 5 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 6 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 6 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 7 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 7 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 8 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 8 dflt).a.lo)))))) = N3.frac (-2226196235835287030535434172852867243144913) (11273793256690991264760961433600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1185).trans (N3.mul hInt1479 hInt1480 hInt1481 hInt1482)
  have hInt1484 : (1100956372723729615699312640000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1485 : (11273793256690991264760961433600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1486 : (281844831417274781619024035840000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1487 : ((3133654253055045823059351686283230331801717 : Int) * 11273793256690991264760961433600000000000000 - (-2226196235835287030535434172852867243144913 : Int) * 1100956372723729615699312640000000000000000) * (281844831417274781619024035840000000000000000 : Int) = (857870394677973906466579886009828646019862377 : Int) * 1100956372723729615699312640000000000000000 * 11273793256690991264760961433600000000000000 := by decide +kernel
  have hBridge1488 : ((((((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 0 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 8 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G003082Xp * q11EdgeS005G003082E0.l.hi) + (q11EdgeS005G003082Yp * q11EdgeS005G003082E0.a.lo)) - ((q11EdgeS005G003082Xp * q11EdgeS005G003082E2.l.lo) + (q11EdgeS005G003082Yp * q11EdgeS005G003082E2.a.hi)))) - (((q11EdgeS005G003082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 0 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G003082Xp * q11EdgeS005G003082E0.l.hi) + (q11EdgeS005G003082Yp * q11EdgeS005G003082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 0 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 1 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 1 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 2 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 2 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 3 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 3 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 4 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 4 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 5 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 5 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 6 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 6 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 7 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 7 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 8 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 8 dflt).a.lo))))))) = N3.frac (857870394677973906466579886009828646019862377) (281844831417274781619024035840000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1464 hBridge1483).trans (N3.sub hInt1484 hInt1485 hInt1486 hInt1487)
  have hInt1489 : (2201912745447459231398625280000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1490 : (11273793256690991264760961433600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1491 : (281844831417274781619024035840000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1492 : ((6267308509587257298651336957188359272785361 : Int) * 11273793256690991264760961433600000000000000 - (-2226196249428502287383129236056081459098383 : Int) * 2201912745447459231398625280000000000000000) * (281844831417274781619024035840000000000000000 : Int) = (857870395462881491411949361421512023393985783 : Int) * 2201912745447459231398625280000000000000000 * 11273793256690991264760961433600000000000000 := by decide +kernel
  have hBridge1493 : ((((((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 0 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 8 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G003082Xp * q11EdgeS005G003082E0.l.lo) + (q11EdgeS005G003082Yp * q11EdgeS005G003082E0.a.hi)) - ((q11EdgeS005G003082Xp * q11EdgeS005G003082E2.l.hi) + (q11EdgeS005G003082Yp * q11EdgeS005G003082E2.a.lo)))) - (((q11EdgeS005G003082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 0 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G003082Xp * q11EdgeS005G003082E0.l.lo) + (q11EdgeS005G003082Yp * q11EdgeS005G003082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 0 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 1 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 1 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 2 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 2 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 3 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 3 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 4 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 4 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 5 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 5 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 6 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 6 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 7 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 7 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 8 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 8 dflt).a.hi))))))) = N3.frac (857870395462881491411949361421512023393985783) (281844831417274781619024035840000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1469 hBridge1478).trans (N3.sub hInt1489 hInt1490 hInt1491 hInt1492)
  have hInt1494 : (281844831417274781619024035840000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1495 : (180380692107055860236175382937600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1496 : (4509517302676396505904384573440000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1497 : ((857870394677973906466579886009828646019862377 : Int) * 180380692107055860236175382937600000000000000 - (-66626758193565346392320430156241252167260359 : Int) * 281844831417274781619024035840000000000000000) * (4509517302676396505904384573440000000000000000 : Int) = (15391595269686716163273288930063289640499307007 : Int) * 281844831417274781619024035840000000000000000 * 180380692107055860236175382937600000000000000 := by decide +kernel
  have hBridge1498 : (((((((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 0 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 8 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G003082Xp * q11EdgeS005G003082E0.l.hi) + (q11EdgeS005G003082Yp * q11EdgeS005G003082E0.a.lo)) - ((q11EdgeS005G003082Xp * q11EdgeS005G003082E2.l.lo) + (q11EdgeS005G003082Yp * q11EdgeS005G003082E2.a.hi)))) - (((q11EdgeS005G003082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 0 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G003082Xp * q11EdgeS005G003082E0.l.hi) + (q11EdgeS005G003082Yp * q11EdgeS005G003082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 0 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 1 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 1 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 2 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 2 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 3 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 3 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 4 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 4 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 5 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 5 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 6 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 6 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 7 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 7 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 8 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 1 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 0 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 2 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 1 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 3 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 2 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 4 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 3 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 3 dflt).a.lo)))))) = N3.frac (15391595269686716163273288930063289640499307007) (4509517302676396505904384573440000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1488 hBridge1389).trans (N3.sub hInt1494 hInt1495 hInt1496 hInt1497)
  have hInt1499 : (281844831417274781619024035840000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1500 : (180380692107055860236175382937600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1501 : (4509517302676396505904384573440000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1502 : ((857870395462881491411949361421512023393985783 : Int) * 180380692107055860236175382937600000000000000 - (-66626758194220644709081401418888929047260359 : Int) * 281844831417274781619024035840000000000000000) * (4509517302676396505904384573440000000000000000 : Int) = (15391595282261619980318224818216415600485281503 : Int) * 281844831417274781619024035840000000000000000 * 180380692107055860236175382937600000000000000 := by decide +kernel
  have hBridge1503 : (((((((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 0 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 8 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G003082Xp * q11EdgeS005G003082E0.l.lo) + (q11EdgeS005G003082Yp * q11EdgeS005G003082E0.a.hi)) - ((q11EdgeS005G003082Xp * q11EdgeS005G003082E2.l.hi) + (q11EdgeS005G003082Yp * q11EdgeS005G003082E2.a.lo)))) - (((q11EdgeS005G003082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 0 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G003082Xp * q11EdgeS005G003082E0.l.lo) + (q11EdgeS005G003082Yp * q11EdgeS005G003082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 0 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 1 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 1 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 2 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 2 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 3 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 3 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 4 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 4 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 5 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 5 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 6 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 6 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 7 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 7 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 8 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 1 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 0 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 2 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 1 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 3 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 2 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 4 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 3 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 3 dflt).a.hi)))))) = N3.frac (15391595282261619980318224818216415600485281503) (4509517302676396505904384573440000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1493 hBridge1384).trans (N3.sub hInt1499 hInt1500 hInt1501 hInt1502)
  have hInt1504 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1505 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt1506 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt1507 : (2 : Int) * (93994356425 : Int) * (137438953472 : Int) = (93994356425 : Int) * 1 * 274877906944 := by decide +kernel
  have hBridge1508 : ((2 : Rat) * q11LiteralS005G003082FS48.d.lo) = N3.frac (93994356425) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge15).trans (N3.mul hInt1504 hInt1505 hInt1506 hInt1507)
  have hInt1509 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1510 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt1511 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt1512 : (2 : Int) * (375977426591 : Int) * (549755813888 : Int) = (375977426591 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge1513 : ((2 : Rat) * q11LiteralS005G003082FS48.d.hi) = N3.frac (375977426591) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge16).trans (N3.mul hInt1509 hInt1510 hInt1511 hInt1512)
  have hInt1514 : (4509517302676396505904384573440000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1515 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt1516 : (4509517302676396505904384573440000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1517 : ((15391595269686716163273288930063289640499307007 : Int) * 549755813888 - (375977426591 : Int) * 4509517302676396505904384573440000000000000000) * (4509517302676396505904384573440000000000000000 : Int) = (12307541099095855868645734519108289640499307007 : Int) * 4509517302676396505904384573440000000000000000 * 549755813888 := by decide +kernel
  have hBridge1518 : ((((((((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 0 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 8 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G003082Xp * q11EdgeS005G003082E0.l.hi) + (q11EdgeS005G003082Yp * q11EdgeS005G003082E0.a.lo)) - ((q11EdgeS005G003082Xp * q11EdgeS005G003082E2.l.lo) + (q11EdgeS005G003082Yp * q11EdgeS005G003082E2.a.hi)))) - (((q11EdgeS005G003082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 0 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G003082Xp * q11EdgeS005G003082E0.l.hi) + (q11EdgeS005G003082Yp * q11EdgeS005G003082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 0 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 1 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 1 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 2 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 2 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 3 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 3 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 4 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 4 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 5 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 5 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 6 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 6 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 7 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 7 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 8 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 1 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 0 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 2 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 1 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 3 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 2 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 4 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 3 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 3 dflt).a.lo)))))) - ((2 : Rat) * q11LiteralS005G003082FS48.d.hi)) = N3.frac (12307541099095855868645734519108289640499307007) (4509517302676396505904384573440000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1498 hBridge1513).trans (N3.sub hInt1514 hInt1515 hInt1516 hInt1517)
  have hInt1519 : (4509517302676396505904384573440000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1520 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt1521 : (4509517302676396505904384573440000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1522 : ((15391595282261619980318224818216415600485281503 : Int) * 137438953472 - (93994356425 : Int) * 4509517302676396505904384573440000000000000000) * (4509517302676396505904384573440000000000000000 : Int) = (12307541118979422577800147089716415600485281503 : Int) * 4509517302676396505904384573440000000000000000 * 137438953472 := by decide +kernel
  have hBridge1523 : ((((((((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 0 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 8 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G003082Xp * q11EdgeS005G003082E0.l.lo) + (q11EdgeS005G003082Yp * q11EdgeS005G003082E0.a.hi)) - ((q11EdgeS005G003082Xp * q11EdgeS005G003082E2.l.hi) + (q11EdgeS005G003082Yp * q11EdgeS005G003082E2.a.lo)))) - (((q11EdgeS005G003082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 0 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G003082Xp * q11EdgeS005G003082E0.l.lo) + (q11EdgeS005G003082Yp * q11EdgeS005G003082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 0 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 1 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 1 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 2 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 2 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 3 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 3 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 4 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 4 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 5 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 5 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 6 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 6 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 7 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 7 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 8 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 1 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 0 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 2 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 1 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 3 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 2 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 4 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 3 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 3 dflt).a.hi)))))) - ((2 : Rat) * q11LiteralS005G003082FS48.d.lo)) = N3.frac (12307541118979422577800147089716415600485281503) (4509517302676396505904384573440000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1503 hBridge1508).trans (N3.sub hInt1519 hInt1520 hInt1521 hInt1522)
  have hBridge1524 : q11EdgeS005G003082D.lo = N3.frac (12307541099095855868645734519108289640499307007) (4509517302676396505904384573440000000000000000) := by simp only [q11EdgeS005G003082D, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge1525 : q11EdgeS005G003082D.hi = N3.frac (12307541118979422577800147089716415600485281503) (4509517302676396505904384573440000000000000000) := by simp only [q11EdgeS005G003082D, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt1526 : (4509517302676396505904384573440000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1527 : (4509517302676396505904384573440000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1528 : (12307541099095855868645734519108289640499307007 : Int) * 4509517302676396505904384573440000000000000000 = (12307541099095855868645734519108289640499307007 : Int) * 4509517302676396505904384573440000000000000000 := by decide +kernel
  have hBridge1529 : ((((((((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 0 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 8 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G003082Xp * q11EdgeS005G003082E0.l.hi) + (q11EdgeS005G003082Yp * q11EdgeS005G003082E0.a.lo)) - ((q11EdgeS005G003082Xp * q11EdgeS005G003082E2.l.lo) + (q11EdgeS005G003082Yp * q11EdgeS005G003082E2.a.hi)))) - (((q11EdgeS005G003082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 0 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G003082Xp * q11EdgeS005G003082E0.l.hi) + (q11EdgeS005G003082Yp * q11EdgeS005G003082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 0 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 1 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 1 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 2 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 2 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 3 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 3 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 4 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 4 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 5 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 5 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 6 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 6 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 7 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 7 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 8 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 1 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 0 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 2 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 1 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 3 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 2 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 4 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 3 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 3 dflt).a.lo)))))) - ((2 : Rat) * q11LiteralS005G003082FS48.d.hi)) = q11EdgeS005G003082D.lo := by simpa only [hBridge1518, hBridge1524] using N3.eq hInt1526 hInt1527 hInt1528
  have hInt1530 : (4509517302676396505904384573440000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1531 : (4509517302676396505904384573440000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1532 : (12307541118979422577800147089716415600485281503 : Int) * 4509517302676396505904384573440000000000000000 = (12307541118979422577800147089716415600485281503 : Int) * 4509517302676396505904384573440000000000000000 := by decide +kernel
  have hBridge1533 : ((((((((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 0 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 8 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G003082Xp * q11EdgeS005G003082E0.l.lo) + (q11EdgeS005G003082Yp * q11EdgeS005G003082E0.a.hi)) - ((q11EdgeS005G003082Xp * q11EdgeS005G003082E2.l.hi) + (q11EdgeS005G003082Yp * q11EdgeS005G003082E2.a.lo)))) - (((q11EdgeS005G003082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 0 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G003082Xp * q11EdgeS005G003082E0.l.lo) + (q11EdgeS005G003082Yp * q11EdgeS005G003082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 0 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 1 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 1 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 2 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 2 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 3 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 3 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 4 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 4 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 5 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 5 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 6 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 6 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 7 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 7 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082PE.getD 8 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 1 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 0 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 2 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 1 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 3 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 2 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 4 dflt).l.hi) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G003082Xp * (q11EdgeS005G003082FE.getD 3 dflt).l.lo) + (q11EdgeS005G003082Yp * (q11EdgeS005G003082FE.getD 3 dflt).a.hi)))))) - ((2 : Rat) * q11LiteralS005G003082FS48.d.lo)) = q11EdgeS005G003082D.hi := by simpa only [hBridge1523, hBridge1525] using N3.eq hInt1530 hInt1531 hInt1532
  simp only [q11QIFields082, q11DICoreLiteral082, q11SegCombI, sumIdx, add, sub, smul, pt, if_neg (not_le_of_gt hBridge38), if_pos hBridge52, if_pos hBridge808, if_pos hBridge859, if_pos hBridge910, if_pos hBridge961, if_pos hBridge1012, if_pos hBridge1063, if_pos hBridge1114, if_pos hBridge1165, if_pos hBridge1216, if_pos hBridge1267, if_pos hBridge1318, if_pos hBridge1369, if_pos hBridge1473]
  exact ⟨hBridge1529, hBridge1533⟩
theorem q11EdgeS005G003082W_exact : q11WIFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G003082C q11LiteralS005G003082S = q11EdgeS005G003082W := by
  exact q11WIFromReceipts082_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G003082C q11LiteralS005G003082S q11EdgeS005G003082X q11EdgeS005G003082Y q11EdgeS005G003082PE q11EdgeS005G003082FE q11EdgeS005G003082E0 q11EdgeS005G003082E2 q11LiteralS005G003082FS48 q11EdgeS005G003082W
    q11EdgeS005G003082X_exact q11EdgeS005G003082Y_exact q11EdgeS005G003082PE_exact q11EdgeS005G003082FE_exact q11EdgeS005G003082E0_exact q11EdgeS005G003082E2_exact q11LiteralS005G003082FS48_exact q11EdgeS005G003082WCore_exact
theorem q11EdgeS005G003082WDI_exact : q11WDIFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G003082C q11LiteralS005G003082S = (q11EdgeS005G003082W, q11EdgeS005G003082D) := by
  exact q11WDIFromReceipts082_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G003082C q11LiteralS005G003082S q11EdgeS005G003082X q11EdgeS005G003082Y q11EdgeS005G003082Xp q11EdgeS005G003082Yp q11EdgeS005G003082PE q11EdgeS005G003082FE q11EdgeS005G003082E0 q11EdgeS005G003082E2 q11LiteralS005G003082FS48 q11EdgeS005G003082W q11EdgeS005G003082D
    q11EdgeS005G003082X_exact q11EdgeS005G003082Y_exact q11EdgeS005G003082Xp_exact q11EdgeS005G003082Yp_exact q11EdgeS005G003082PE_exact q11EdgeS005G003082FE_exact q11EdgeS005G003082E0_exact q11EdgeS005G003082E2_exact q11LiteralS005G003082FS48_exact q11EdgeS005G003082WCore_exact q11EdgeS005G003082DCore_exact
def q11EdgeS005G003082TAtanMagnitude : Rat := ((800345449 : Rat) / 1000000000)
def q11EdgeS005G003082TAtanReduced : Rat := ((800345449 : Rat) / 1000000000)
def q11EdgeS005G003082TAtanRatio : Rat := ((201381796 : Rat) / 6401036347)
def q11EdgeS005G003082TAtanDown : Rat := ((17295763867 : Rat) / 549755813888)
def q11EdgeS005G003082TAtanUp : Rat := ((34591527735 : Rat) / 1099511627776)
def q11EdgeS005G003082TAtanIndex : Nat := 3
theorem q11EdgeS005G003082TAtanMagnitude_exact : q11AtanMagnitude082 q11LiteralS005G003082T = q11EdgeS005G003082TAtanMagnitude := by
  have hBridge1 : q11LiteralS005G003082T = N3.frac (800345449) (1000000000) := by simp only [q11LiteralS005G003082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 1000000000 ≤ (800345449 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11LiteralS005G003082T := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G003082TAtanMagnitude = N3.frac (800345449) (1000000000) := by simp only [q11EdgeS005G003082TAtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (800345449 : Int) * 1000000000 = (800345449 : Int) * 1000000000 := by decide +kernel
  have hBridge11 : q11LiteralS005G003082T = q11EdgeS005G003082TAtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]
  exact hBridge11
theorem q11EdgeS005G003082TAtanReduced_exact : q11AtanPArg082 q11EdgeS005G003082TAtanMagnitude = q11EdgeS005G003082TAtanReduced := by
  have hBridge1 : q11EdgeS005G003082TAtanMagnitude = N3.frac (800345449) (1000000000) := by simp only [q11EdgeS005G003082TAtanMagnitude, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11EdgeS005G003082TAtanReduced = N3.frac (800345449) (1000000000) := by simp only [q11EdgeS005G003082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt4 : 0 < (1000000000 : Int) := by decide +kernel
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : (800345449 : Int) * 1 ≤ (1 : Int) * 1000000000 := by decide +kernel
  have hBridge7 : q11EdgeS005G003082TAtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge3] using N3.le hInt4 hInt5 hInt6
  have hBridge8 : (q11AtanPArg082 q11EdgeS005G003082TAtanMagnitude) = q11EdgeS005G003082TAtanMagnitude := by rw [q11AtanPArg082, if_neg (not_lt_of_ge hBridge7)]
  have hBridge9 : (q11AtanPArg082 q11EdgeS005G003082TAtanMagnitude) = N3.frac (800345449) (1000000000) := hBridge8.trans hBridge1
  have hInt10 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (800345449 : Int) * 1000000000 = (800345449 : Int) * 1000000000 := by decide +kernel
  have hBridge13 : (q11AtanPArg082 q11EdgeS005G003082TAtanMagnitude) = q11EdgeS005G003082TAtanReduced := by simpa only [hBridge9, hBridge2] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS005G003082TAtanIndex_exact : atIdx q11EdgeS005G003082TAtanReduced = q11EdgeS005G003082TAtanIndex := by
  have hBridge1 : q11EdgeS005G003082TAtanReduced = N3.frac (800345449) (1000000000) := by simp only [q11EdgeS005G003082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hBridge10 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge17 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge19 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge25 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge18 hBridge19).trans (N3.div hInt20 hInt23 hInt21 hInt22 hInt24)
  have hInt26 : 0 < (8 : Int) := by decide +kernel
  have hInt27 : 0 < (1000000000 : Int) := by decide +kernel
  have hInt28 : (1 : Int) * 1000000000 ≤ (800345449 : Int) * 8 := by decide +kernel
  have hBridge29 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G003082TAtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt26 hInt27 hInt28
  have hInt30 : 0 < (8 : Int) := by decide +kernel
  have hInt31 : 0 < (1000000000 : Int) := by decide +kernel
  have hInt32 : (3 : Int) * 1000000000 ≤ (800345449 : Int) * 8 := by decide +kernel
  have hBridge33 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G003082TAtanReduced := by simpa only [hBridge17, hBridge1] using N3.le hInt30 hInt31 hInt32
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (1000000000 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 1000000000 ≤ (800345449 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G003082TAtanReduced := by simpa only [hBridge25, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge29), if_neg (not_lt_of_ge hBridge33), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G003082TAtanIndex]
theorem q11EdgeS005G003082TAtanRatio_exact : (q11EdgeS005G003082TAtanReduced - (q11EdgeS005G003082TAtanIndex : Rat) / 4) / (1 + q11EdgeS005G003082TAtanReduced * ((q11EdgeS005G003082TAtanIndex : Rat) / 4)) = q11EdgeS005G003082TAtanRatio := by
  have hBridge1 : q11EdgeS005G003082TAtanReduced = N3.frac (800345449) (1000000000) := by simp only [q11EdgeS005G003082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11EdgeS005G003082TAtanRatio = N3.frac (201381796) (6401036347) := by simp only [q11EdgeS005G003082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge4 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge5 : (q11EdgeS005G003082TAtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G003082TAtanIndex, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat]
  have hBridge6 : (q11EdgeS005G003082TAtanIndex : Rat) = N3.frac (3) (1) := hBridge5.trans hBridge4
  have hBridge7 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge13 : ((q11EdgeS005G003082TAtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge6 hBridge7).trans (N3.div hInt8 hInt11 hInt9 hInt10 hInt12)
  have hInt14 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInt17 : ((800345449 : Int) * 4 - (3 : Int) * 1000000000) * (1000000000 : Int) = (50345449 : Int) * 1000000000 * 4 := by decide +kernel
  have hBridge18 : (q11EdgeS005G003082TAtanReduced - ((q11EdgeS005G003082TAtanIndex : Rat) / (4 : Rat))) = N3.frac (50345449) (1000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge13).trans (N3.sub hInt14 hInt15 hInt16 hInt17)
  have hInt19 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4000000000 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (800345449 : Int) * (3 : Int) * (4000000000 : Int) = (2401036347 : Int) * 1000000000 * 4 := by decide +kernel
  have hBridge23 : (q11EdgeS005G003082TAtanReduced * ((q11EdgeS005G003082TAtanIndex : Rat) / (4 : Rat))) = N3.frac (2401036347) (4000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge13).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (4000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4000000000 + (2401036347 : Int) * 1) * (4000000000 : Int) = (6401036347 : Int) * 1 * 4000000000 := by decide +kernel
  have hBridge28 : ((1 : Rat) + (q11EdgeS005G003082TAtanReduced * ((q11EdgeS005G003082TAtanIndex : Rat) / (4 : Rat)))) = N3.frac (6401036347) (4000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge3 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (6401036347 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (6401036347 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (50345449 : Int) * 4000000000 * (6401036347 : Int) = (201381796 : Int) * 1000000000 * (6401036347 : Int) := by decide +kernel
  have hBridge34 : ((q11EdgeS005G003082TAtanReduced - ((q11EdgeS005G003082TAtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G003082TAtanReduced * ((q11EdgeS005G003082TAtanIndex : Rat) / (4 : Rat))))) = N3.frac (201381796) (6401036347) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge18 hBridge28).trans (N3.div hInt29 hInt32 hInt30 hInt31 hInt33)
  have hInt35 : (6401036347 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (6401036347 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (201381796 : Int) * 6401036347 = (201381796 : Int) * 6401036347 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G003082TAtanReduced - ((q11EdgeS005G003082TAtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G003082TAtanReduced * ((q11EdgeS005G003082TAtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G003082TAtanRatio := by simpa only [hBridge34, hBridge2] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G003082TAtanDown_exact : rdn q11EdgeS005G003082TAtanRatio = q11EdgeS005G003082TAtanDown := by
  have hBridge1 : q11EdgeS005G003082TAtanRatio = N3.frac (201381796) (6401036347) := by simp only [q11EdgeS005G003082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt2 : 0 < (6401036347 : Nat) := by decide +kernel
  have hInt3 : (34591527734 : Int) * 6401036347 ≤ (201381796 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (201381796 : Int) * 1099511627776 < ((34591527734 : Int)+1) * 6401036347 := by decide +kernel
  have hBridge5 : ⌊q11EdgeS005G003082TAtanRatio * (1099511627776 : Rat)⌋ = (34591527734 : Int) := N3.floor_mul (34591527734 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : (rdn q11EdgeS005G003082TAtanRatio) = N3.frac (34591527734) 1099511627776 := by rw [root129_rdn_floor, hBridge5]; rfl
  have hBridge7 : q11EdgeS005G003082TAtanDown = N3.frac (17295763867) (549755813888) := by simp only [q11EdgeS005G003082TAtanDown, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (34591527734 : Int) * 549755813888 = (17295763867 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : (rdn q11EdgeS005G003082TAtanRatio) = q11EdgeS005G003082TAtanDown := by simpa only [hBridge6, hBridge7] using N3.eq hInt8 hInt9 hInt10
  exact hBridge11
theorem q11EdgeS005G003082TAtanUp_exact : rup q11EdgeS005G003082TAtanRatio = q11EdgeS005G003082TAtanUp := by
  have hBridge1 : q11EdgeS005G003082TAtanRatio = N3.frac (201381796) (6401036347) := by simp only [q11EdgeS005G003082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : (-q11EdgeS005G003082TAtanRatio) = N3.frac (-201381796) (6401036347) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (201381796) (6401036347))
  have hInt3 : 0 < (6401036347 : Nat) := by decide +kernel
  have hInt4 : (-34591527735 : Int) * 6401036347 ≤ (-201381796 : Int) * 1099511627776 := by decide +kernel
  have hInt5 : (-201381796 : Int) * 1099511627776 < ((-34591527735 : Int)+1) * 6401036347 := by decide +kernel
  have hBridge6 : ⌊(-q11EdgeS005G003082TAtanRatio) * (1099511627776 : Rat)⌋ = (-34591527735 : Int) := N3.floor_mul (-34591527735 : Int) hInt3 hBridge2 hInt4 hInt5
  have hBridge7 : (rup q11EdgeS005G003082TAtanRatio) = N3.frac (34591527735) 1099511627776 := by rw [rup, root129_rdn_floor, hBridge6]; simp only [N3.frac, neg_div, neg_neg, Int.cast_neg, Int.cast_ofNat, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G003082TAtanUp = N3.frac (34591527735) (1099511627776) := by simp only [q11EdgeS005G003082TAtanUp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (34591527735 : Int) * 1099511627776 = (34591527735 : Int) * 1099511627776 := by decide +kernel
  have hBridge12 : (rup q11EdgeS005G003082TAtanRatio) = q11EdgeS005G003082TAtanUp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
def q11EdgeS005G003082TAtanH0 : Rat := ((8734907767675203623300289976825097225487831823211369744261176052460892839107267317786924730784570311153386201053125127517 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS005G003082TAtanH1 : Rat := ((9631253697761414728472249521856214072478942725927634541142787573184223242148083242026157286279387 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS005G003082TAtanH2 : Rat := ((19118125444591819373791757231957202354557204176035872580144483216616725037 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS005G003082TAtanH3 : Rat := ((9036085405576915657500741316049329428280940146255 : Rat) / (693 * 2 ^ 156))
def q11EdgeS005G003082TAtanH4 : Rat := ((3321853712910543025298783 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G003082TAtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G003082TAtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G003082TAtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G003082TAtanP1 : Rat := ((299143447743022793689 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G003082TAtanP2 : Rat := ((89486802327582608959477483907406258228721 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G003082TAtanP3 : Rat := ((26769390575771418685126915705950738402485252128273422157341769 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G003082TAtanP4 : Rat := ((8007887790815844240510740944458438239278240977942806599604644251134297524349295841 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G003082TAtanP5 : Rat := ((2395507162883909746201503110758703927897170961936846997480905706192716635734213843566034224639768747449 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G003082TAtanP6 : Rat := ((716600271798199646783625786743157275530555367981067798396001988088872603957069847507043187805285924137194291083468272049361 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G003082TAtanH6_exact : hsum (-q11EdgeS005G003082TAtanDown ^ 2) 6 0 = q11EdgeS005G003082TAtanH6 := by
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : q11EdgeS005G003082TAtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G003082TAtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) = q11EdgeS005G003082TAtanH6 := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact (q11HornerZero082_exact (-q11EdgeS005G003082TAtanDown ^ 2) 6).trans hBridge6
theorem q11EdgeS005G003082TAtanH5_exact : hsum (-q11EdgeS005G003082TAtanDown ^ 2) 5 1 = q11EdgeS005G003082TAtanH5 := by
  have hBridge1 : q11EdgeS005G003082TAtanDown = N3.frac (17295763867) (549755813888) := by simp only [q11EdgeS005G003082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17295763867 : Int) * (17295763867 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (299143447743022793689 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G003082TAtanDown * q11EdgeS005G003082TAtanDown) = N3.frac (299143447743022793689) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082TAtanDown ^ 2) = (q11EdgeS005G003082TAtanDown * q11EdgeS005G003082TAtanDown) := pow_two q11EdgeS005G003082TAtanDown
  have hBridge8 : (q11EdgeS005G003082TAtanDown ^ 2) = N3.frac (299143447743022793689) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082TAtanDown ^ 2)) = N3.frac (-299143447743022793689) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (299143447743022793689) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082TAtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G003082TAtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (-299143447743022793689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge15 : ((-(q11EdgeS005G003082TAtanDown ^ 2)) * q11EdgeS005G003082TAtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (11 : Rat)) = N3.frac (1) (11) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge21 : ((1 / (11 : Rat)) + ((-(q11EdgeS005G003082TAtanDown ^ 2)) * q11EdgeS005G003082TAtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G003082TAtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G003082TAtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge26 : ((1 / (11 : Rat)) + ((-(q11EdgeS005G003082TAtanDown ^ 2)) * q11EdgeS005G003082TAtanH6)) = q11EdgeS005G003082TAtanH5 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (5 : Nat) + 1 = 11 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G003082TAtanDown ^ 2) 5 0 q11EdgeS005G003082TAtanH6 q11EdgeS005G003082TAtanH5
    q11EdgeS005G003082TAtanH6_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_8f0bc10ed6ca4f5a : q11EdgeS005G003082TAtanH4 = N3.frac (3321853712910543025298783) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G003082TAtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082TAtanH4_exact : hsum (-q11EdgeS005G003082TAtanDown ^ 2) 4 2 = q11EdgeS005G003082TAtanH4 := by
  have hBridge1 : q11EdgeS005G003082TAtanDown = N3.frac (17295763867) (549755813888) := by simp only [q11EdgeS005G003082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17295763867 : Int) * (17295763867 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (299143447743022793689 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G003082TAtanDown * q11EdgeS005G003082TAtanDown) = N3.frac (299143447743022793689) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082TAtanDown ^ 2) = (q11EdgeS005G003082TAtanDown * q11EdgeS005G003082TAtanDown) := pow_two q11EdgeS005G003082TAtanDown
  have hBridge8 : (q11EdgeS005G003082TAtanDown ^ 2) = N3.frac (299143447743022793689) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082TAtanDown ^ 2)) = N3.frac (-299143447743022793689) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (299143447743022793689) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082TAtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G003082TAtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt14 : (-299143447743022793689 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-299143447743022793689 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge15 : ((-(q11EdgeS005G003082TAtanDown ^ 2)) * q11EdgeS005G003082TAtanH5) = N3.frac (-299143447743022793689) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (9 : Rat)) = N3.frac (1) (9) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt19 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt20 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-299143447743022793689 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3321853712910543025298783 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (9 : Rat)) + ((-(q11EdgeS005G003082TAtanDown ^ 2)) * q11EdgeS005G003082TAtanH5)) = N3.frac (3321853712910543025298783) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G003082TAtanH4 = N3.frac (3321853712910543025298783) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_8f0bc10ed6ca4f5a
  have hInt23 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt24 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt25 : (3321853712910543025298783 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3321853712910543025298783 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (9 : Rat)) + ((-(q11EdgeS005G003082TAtanDown ^ 2)) * q11EdgeS005G003082TAtanH5)) = q11EdgeS005G003082TAtanH4 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (4 : Nat) + 1 = 9 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G003082TAtanDown ^ 2) 4 1 q11EdgeS005G003082TAtanH5 q11EdgeS005G003082TAtanH4
    q11EdgeS005G003082TAtanH5_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_4c99321a0bfad60a : q11EdgeS005G003082TAtanH3 = N3.frac (9036085405576915657500741316049329428280940146255) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G003082TAtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082TAtanH3_exact : hsum (-q11EdgeS005G003082TAtanDown ^ 2) 3 3 = q11EdgeS005G003082TAtanH3 := by
  have hBridge1 : q11EdgeS005G003082TAtanDown = N3.frac (17295763867) (549755813888) := by simp only [q11EdgeS005G003082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17295763867 : Int) * (17295763867 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (299143447743022793689 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G003082TAtanDown * q11EdgeS005G003082TAtanDown) = N3.frac (299143447743022793689) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082TAtanDown ^ 2) = (q11EdgeS005G003082TAtanDown * q11EdgeS005G003082TAtanDown) := pow_two q11EdgeS005G003082TAtanDown
  have hBridge8 : (q11EdgeS005G003082TAtanDown ^ 2) = N3.frac (299143447743022793689) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082TAtanDown ^ 2)) = N3.frac (-299143447743022793689) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (299143447743022793689) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082TAtanH4 = N3.frac (3321853712910543025298783) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_8f0bc10ed6ca4f5a
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt13 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt14 : (-299143447743022793689 : Int) * (3321853712910543025298783 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-993710772578021269222655197524536548591780487 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G003082TAtanDown ^ 2)) * q11EdgeS005G003082TAtanH4) = N3.frac (-993710772578021269222655197524536548591780487) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (7 : Rat)) = N3.frac (1) (7) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt19 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt20 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-993710772578021269222655197524536548591780487 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9036085405576915657500741316049329428280940146255 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (7 : Rat)) + ((-(q11EdgeS005G003082TAtanDown ^ 2)) * q11EdgeS005G003082TAtanH4)) = N3.frac (9036085405576915657500741316049329428280940146255) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G003082TAtanH3 = N3.frac (9036085405576915657500741316049329428280940146255) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_4c99321a0bfad60a
  have hInt23 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt24 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt25 : (9036085405576915657500741316049329428280940146255 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9036085405576915657500741316049329428280940146255 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (7 : Rat)) + ((-(q11EdgeS005G003082TAtanDown ^ 2)) * q11EdgeS005G003082TAtanH4)) = q11EdgeS005G003082TAtanH3 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (3 : Nat) + 1 = 7 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G003082TAtanDown ^ 2) 3 2 q11EdgeS005G003082TAtanH4 q11EdgeS005G003082TAtanH3
    q11EdgeS005G003082TAtanH4_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_194c4fb8234c94db : q11EdgeS005G003082TAtanH2 = N3.frac (19118125444591819373791757231957202354557204176035872580144483216616725037) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G003082TAtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082TAtanH2_exact : hsum (-q11EdgeS005G003082TAtanDown ^ 2) 2 4 = q11EdgeS005G003082TAtanH2 := by
  have hBridge1 : q11EdgeS005G003082TAtanDown = N3.frac (17295763867) (549755813888) := by simp only [q11EdgeS005G003082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17295763867 : Int) * (17295763867 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (299143447743022793689 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G003082TAtanDown * q11EdgeS005G003082TAtanDown) = N3.frac (299143447743022793689) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082TAtanDown ^ 2) = (q11EdgeS005G003082TAtanDown * q11EdgeS005G003082TAtanDown) := pow_two q11EdgeS005G003082TAtanDown
  have hBridge8 : (q11EdgeS005G003082TAtanDown ^ 2) = N3.frac (299143447743022793689) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082TAtanDown ^ 2)) = N3.frac (-299143447743022793689) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (299143447743022793689) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082TAtanH3 = N3.frac (9036085405576915657500741316049329428280940146255) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_4c99321a0bfad60a
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt13 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (-299143447743022793689 : Int) * (9036085405576915657500741316049329428280940146255 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-2703085742324688995477203654942439927453978964087790153206786350984695 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G003082TAtanDown ^ 2)) * q11EdgeS005G003082TAtanH3) = N3.frac (-2703085742324688995477203654942439927453978964087790153206786350984695) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (5 : Rat)) = N3.frac (1) (5) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt19 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-2703085742324688995477203654942439927453978964087790153206786350984695 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19118125444591819373791757231957202354557204176035872580144483216616725037 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (5 : Rat)) + ((-(q11EdgeS005G003082TAtanDown ^ 2)) * q11EdgeS005G003082TAtanH3)) = N3.frac (19118125444591819373791757231957202354557204176035872580144483216616725037) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G003082TAtanH2 = N3.frac (19118125444591819373791757231957202354557204176035872580144483216616725037) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_194c4fb8234c94db
  have hInt23 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt25 : (19118125444591819373791757231957202354557204176035872580144483216616725037 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19118125444591819373791757231957202354557204176035872580144483216616725037 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (5 : Rat)) + ((-(q11EdgeS005G003082TAtanDown ^ 2)) * q11EdgeS005G003082TAtanH3)) = q11EdgeS005G003082TAtanH2 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (2 : Nat) + 1 = 5 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G003082TAtanDown ^ 2) 2 3 q11EdgeS005G003082TAtanH3 q11EdgeS005G003082TAtanH2
    q11EdgeS005G003082TAtanH3_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_17a263e85f746de1 : q11EdgeS005G003082TAtanH1 = N3.frac (9631253697761414728472249521856214072478942725927634541142787573184223242148083242026157286279387) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G003082TAtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082TAtanH1_exact : hsum (-q11EdgeS005G003082TAtanDown ^ 2) 1 5 = q11EdgeS005G003082TAtanH1 := by
  have hBridge1 : q11EdgeS005G003082TAtanDown = N3.frac (17295763867) (549755813888) := by simp only [q11EdgeS005G003082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17295763867 : Int) * (17295763867 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (299143447743022793689 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G003082TAtanDown * q11EdgeS005G003082TAtanDown) = N3.frac (299143447743022793689) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082TAtanDown ^ 2) = (q11EdgeS005G003082TAtanDown * q11EdgeS005G003082TAtanDown) := pow_two q11EdgeS005G003082TAtanDown
  have hBridge8 : (q11EdgeS005G003082TAtanDown ^ 2) = N3.frac (299143447743022793689) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082TAtanDown ^ 2)) = N3.frac (-299143447743022793689) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (299143447743022793689) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082TAtanH2 = N3.frac (19118125444591819373791757231957202354557204176035872580144483216616725037) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_194c4fb8234c94db
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt13 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (-299143447743022793689 : Int) * (19118125444591819373791757231957202354557204176035872580144483216616725037 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-5719061959878807333414816525944882076228068298669948266716555857432161276291114522753691891493 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G003082TAtanDown ^ 2)) * q11EdgeS005G003082TAtanH2) = N3.frac (-5719061959878807333414816525944882076228068298669948266716555857432161276291114522753691891493) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (3 : Rat)) = N3.frac (1) (3) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt19 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-5719061959878807333414816525944882076228068298669948266716555857432161276291114522753691891493 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9631253697761414728472249521856214072478942725927634541142787573184223242148083242026157286279387 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (3 : Rat)) + ((-(q11EdgeS005G003082TAtanDown ^ 2)) * q11EdgeS005G003082TAtanH2)) = N3.frac (9631253697761414728472249521856214072478942725927634541142787573184223242148083242026157286279387) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G003082TAtanH1 = N3.frac (9631253697761414728472249521856214072478942725927634541142787573184223242148083242026157286279387) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_17a263e85f746de1
  have hInt23 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt25 : (9631253697761414728472249521856214072478942725927634541142787573184223242148083242026157286279387 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9631253697761414728472249521856214072478942725927634541142787573184223242148083242026157286279387 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (3 : Rat)) + ((-(q11EdgeS005G003082TAtanDown ^ 2)) * q11EdgeS005G003082TAtanH2)) = q11EdgeS005G003082TAtanH1 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (1 : Nat) + 1 = 3 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G003082TAtanDown ^ 2) 1 4 q11EdgeS005G003082TAtanH2 q11EdgeS005G003082TAtanH1
    q11EdgeS005G003082TAtanH2_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_b2690eee10084cb9 : q11EdgeS005G003082TAtanH0 = N3.frac (8734907767675203623300289976825097225487831823211369744261176052460892839107267317786924730784570311153386201053125127517) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G003082TAtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082TAtanH0_exact : hsum (-q11EdgeS005G003082TAtanDown ^ 2) 0 6 = q11EdgeS005G003082TAtanH0 := by
  have hBridge1 : q11EdgeS005G003082TAtanDown = N3.frac (17295763867) (549755813888) := by simp only [q11EdgeS005G003082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17295763867 : Int) * (17295763867 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (299143447743022793689 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G003082TAtanDown * q11EdgeS005G003082TAtanDown) = N3.frac (299143447743022793689) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082TAtanDown ^ 2) = (q11EdgeS005G003082TAtanDown * q11EdgeS005G003082TAtanDown) := pow_two q11EdgeS005G003082TAtanDown
  have hBridge8 : (q11EdgeS005G003082TAtanDown ^ 2) = N3.frac (299143447743022793689) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082TAtanDown ^ 2)) = N3.frac (-299143447743022793689) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (299143447743022793689) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082TAtanH1 = N3.frac (9631253697761414728472249521856214072478942725927634541142787573184223242148083242026157286279387) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_17a263e85f746de1
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (-299143447743022793689 : Int) * (9631253697761414728472249521856214072478942725927634541142787573184223242148083242026157286279387 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-2881126437236086814709955782750571926651157407047708823037492864638420939954107400302953898708581351891622077314388643 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G003082TAtanDown ^ 2)) * q11EdgeS005G003082TAtanH1) = N3.frac (-2881126437236086814709955782750571926651157407047708823037492864638420939954107400302953898708581351891622077314388643) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (1 : Rat)) = N3.frac (1) (1) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt19 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-2881126437236086814709955782750571926651157407047708823037492864638420939954107400302953898708581351891622077314388643 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8734907767675203623300289976825097225487831823211369744261176052460892839107267317786924730784570311153386201053125127517 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (1 : Rat)) + ((-(q11EdgeS005G003082TAtanDown ^ 2)) * q11EdgeS005G003082TAtanH1)) = N3.frac (8734907767675203623300289976825097225487831823211369744261176052460892839107267317786924730784570311153386201053125127517) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G003082TAtanH0 = N3.frac (8734907767675203623300289976825097225487831823211369744261176052460892839107267317786924730784570311153386201053125127517) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b2690eee10084cb9
  have hInt23 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt25 : (8734907767675203623300289976825097225487831823211369744261176052460892839107267317786924730784570311153386201053125127517 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8734907767675203623300289976825097225487831823211369744261176052460892839107267317786924730784570311153386201053125127517 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (1 : Rat)) + ((-(q11EdgeS005G003082TAtanDown ^ 2)) * q11EdgeS005G003082TAtanH1)) = q11EdgeS005G003082TAtanH0 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (0 : Nat) + 1 = 1 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G003082TAtanDown ^ 2) 0 5 q11EdgeS005G003082TAtanH1 q11EdgeS005G003082TAtanH0
    q11EdgeS005G003082TAtanH1_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
theorem q11EdgeS005G003082TAtanP0_exact : (q11EdgeS005G003082TAtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G003082TAtanP0 := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : q11EdgeS005G003082TAtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G003082TAtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G003082TAtanP0 := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]
  exact hBridge6
private theorem root158SharedFracBridge_fe6dbacd5548d95a : q11EdgeS005G003082TAtanP1 = N3.frac (299143447743022793689) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G003082TAtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082TAtanP1_exact : (q11EdgeS005G003082TAtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G003082TAtanP1 := by
  have hBridge1 : q11EdgeS005G003082TAtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G003082TAtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082TAtanDown = N3.frac (17295763867) (549755813888) := by simp only [q11EdgeS005G003082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (17295763867 : Int) * (17295763867 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (299143447743022793689 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge7 : (q11EdgeS005G003082TAtanDown * q11EdgeS005G003082TAtanDown) = N3.frac (299143447743022793689) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G003082TAtanDown ^ 2) = (q11EdgeS005G003082TAtanDown * q11EdgeS005G003082TAtanDown) := pow_two q11EdgeS005G003082TAtanDown
  have hBridge9 : (q11EdgeS005G003082TAtanDown ^ 2) = N3.frac (299143447743022793689) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (1 : Int) * (299143447743022793689 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (299143447743022793689 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G003082TAtanP0 * (q11EdgeS005G003082TAtanDown ^ 2)) = N3.frac (299143447743022793689) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G003082TAtanP1 = N3.frac (299143447743022793689) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_fe6dbacd5548d95a
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (299143447743022793689 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (299143447743022793689 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G003082TAtanP0 * (q11EdgeS005G003082TAtanDown ^ 2)) = q11EdgeS005G003082TAtanP1 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082TAtanDown ^ 2) 0 q11EdgeS005G003082TAtanP0 q11EdgeS005G003082TAtanP1 q11EdgeS005G003082TAtanP0_exact hBridge19
private theorem root158SharedFracBridge_d0fc637c9052de44 : q11EdgeS005G003082TAtanP2 = N3.frac (89486802327582608959477483907406258228721) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G003082TAtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082TAtanP2_exact : (q11EdgeS005G003082TAtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G003082TAtanP2 := by
  have hBridge1 : q11EdgeS005G003082TAtanP1 = N3.frac (299143447743022793689) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_fe6dbacd5548d95a
  have hBridge2 : q11EdgeS005G003082TAtanDown = N3.frac (17295763867) (549755813888) := by simp only [q11EdgeS005G003082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (17295763867 : Int) * (17295763867 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (299143447743022793689 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge7 : (q11EdgeS005G003082TAtanDown * q11EdgeS005G003082TAtanDown) = N3.frac (299143447743022793689) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G003082TAtanDown ^ 2) = (q11EdgeS005G003082TAtanDown * q11EdgeS005G003082TAtanDown) := pow_two q11EdgeS005G003082TAtanDown
  have hBridge9 : (q11EdgeS005G003082TAtanDown ^ 2) = N3.frac (299143447743022793689) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (299143447743022793689 : Int) * (299143447743022793689 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (89486802327582608959477483907406258228721 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G003082TAtanP1 * (q11EdgeS005G003082TAtanDown ^ 2)) = N3.frac (89486802327582608959477483907406258228721) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G003082TAtanP2 = N3.frac (89486802327582608959477483907406258228721) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d0fc637c9052de44
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (89486802327582608959477483907406258228721 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (89486802327582608959477483907406258228721 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G003082TAtanP1 * (q11EdgeS005G003082TAtanDown ^ 2)) = q11EdgeS005G003082TAtanP2 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082TAtanDown ^ 2) 1 q11EdgeS005G003082TAtanP1 q11EdgeS005G003082TAtanP2 q11EdgeS005G003082TAtanP1_exact hBridge19
private theorem root158SharedFracBridge_f94421a5a7e57e29 : q11EdgeS005G003082TAtanP3 = N3.frac (26769390575771418685126915705950738402485252128273422157341769) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G003082TAtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082TAtanP3_exact : (q11EdgeS005G003082TAtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G003082TAtanP3 := by
  have hBridge1 : q11EdgeS005G003082TAtanP2 = N3.frac (89486802327582608959477483907406258228721) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d0fc637c9052de44
  have hBridge2 : q11EdgeS005G003082TAtanDown = N3.frac (17295763867) (549755813888) := by simp only [q11EdgeS005G003082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (17295763867 : Int) * (17295763867 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (299143447743022793689 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge7 : (q11EdgeS005G003082TAtanDown * q11EdgeS005G003082TAtanDown) = N3.frac (299143447743022793689) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G003082TAtanDown ^ 2) = (q11EdgeS005G003082TAtanDown * q11EdgeS005G003082TAtanDown) := pow_two q11EdgeS005G003082TAtanDown
  have hBridge9 : (q11EdgeS005G003082TAtanDown ^ 2) = N3.frac (299143447743022793689) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (89486802327582608959477483907406258228721 : Int) * (299143447743022793689 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (26769390575771418685126915705950738402485252128273422157341769 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G003082TAtanP2 * (q11EdgeS005G003082TAtanDown ^ 2)) = N3.frac (26769390575771418685126915705950738402485252128273422157341769) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G003082TAtanP3 = N3.frac (26769390575771418685126915705950738402485252128273422157341769) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f94421a5a7e57e29
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26769390575771418685126915705950738402485252128273422157341769 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (26769390575771418685126915705950738402485252128273422157341769 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G003082TAtanP2 * (q11EdgeS005G003082TAtanDown ^ 2)) = q11EdgeS005G003082TAtanP3 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082TAtanDown ^ 2) 2 q11EdgeS005G003082TAtanP2 q11EdgeS005G003082TAtanP3 q11EdgeS005G003082TAtanP2_exact hBridge19
private theorem root158SharedFracBridge_e524b4d8245d05cb : q11EdgeS005G003082TAtanP4 = N3.frac (8007887790815844240510740944458438239278240977942806599604644251134297524349295841) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G003082TAtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082TAtanP4_exact : (q11EdgeS005G003082TAtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G003082TAtanP4 := by
  have hBridge1 : q11EdgeS005G003082TAtanP3 = N3.frac (26769390575771418685126915705950738402485252128273422157341769) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f94421a5a7e57e29
  have hBridge2 : q11EdgeS005G003082TAtanDown = N3.frac (17295763867) (549755813888) := by simp only [q11EdgeS005G003082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (17295763867 : Int) * (17295763867 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (299143447743022793689 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge7 : (q11EdgeS005G003082TAtanDown * q11EdgeS005G003082TAtanDown) = N3.frac (299143447743022793689) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G003082TAtanDown ^ 2) = (q11EdgeS005G003082TAtanDown * q11EdgeS005G003082TAtanDown) := pow_two q11EdgeS005G003082TAtanDown
  have hBridge9 : (q11EdgeS005G003082TAtanDown ^ 2) = N3.frac (299143447743022793689) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (26769390575771418685126915705950738402485252128273422157341769 : Int) * (299143447743022793689 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (8007887790815844240510740944458438239278240977942806599604644251134297524349295841 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G003082TAtanP3 * (q11EdgeS005G003082TAtanDown ^ 2)) = N3.frac (8007887790815844240510740944458438239278240977942806599604644251134297524349295841) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G003082TAtanP4 = N3.frac (8007887790815844240510740944458438239278240977942806599604644251134297524349295841) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e524b4d8245d05cb
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8007887790815844240510740944458438239278240977942806599604644251134297524349295841 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (8007887790815844240510740944458438239278240977942806599604644251134297524349295841 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G003082TAtanP3 * (q11EdgeS005G003082TAtanDown ^ 2)) = q11EdgeS005G003082TAtanP4 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082TAtanDown ^ 2) 3 q11EdgeS005G003082TAtanP3 q11EdgeS005G003082TAtanP4 q11EdgeS005G003082TAtanP3_exact hBridge19
private theorem root158SharedFracBridge_9e990a58bcbaed79 : q11EdgeS005G003082TAtanP5 = N3.frac (2395507162883909746201503110758703927897170961936846997480905706192716635734213843566034224639768747449) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G003082TAtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082TAtanP5_exact : (q11EdgeS005G003082TAtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G003082TAtanP5 := by
  have hBridge1 : q11EdgeS005G003082TAtanP4 = N3.frac (8007887790815844240510740944458438239278240977942806599604644251134297524349295841) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e524b4d8245d05cb
  have hBridge2 : q11EdgeS005G003082TAtanDown = N3.frac (17295763867) (549755813888) := by simp only [q11EdgeS005G003082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (17295763867 : Int) * (17295763867 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (299143447743022793689 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge7 : (q11EdgeS005G003082TAtanDown * q11EdgeS005G003082TAtanDown) = N3.frac (299143447743022793689) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G003082TAtanDown ^ 2) = (q11EdgeS005G003082TAtanDown * q11EdgeS005G003082TAtanDown) := pow_two q11EdgeS005G003082TAtanDown
  have hBridge9 : (q11EdgeS005G003082TAtanDown ^ 2) = N3.frac (299143447743022793689) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (8007887790815844240510740944458438239278240977942806599604644251134297524349295841 : Int) * (299143447743022793689 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (2395507162883909746201503110758703927897170961936846997480905706192716635734213843566034224639768747449 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G003082TAtanP4 * (q11EdgeS005G003082TAtanDown ^ 2)) = N3.frac (2395507162883909746201503110758703927897170961936846997480905706192716635734213843566034224639768747449) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G003082TAtanP5 = N3.frac (2395507162883909746201503110758703927897170961936846997480905706192716635734213843566034224639768747449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9e990a58bcbaed79
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2395507162883909746201503110758703927897170961936846997480905706192716635734213843566034224639768747449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (2395507162883909746201503110758703927897170961936846997480905706192716635734213843566034224639768747449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G003082TAtanP4 * (q11EdgeS005G003082TAtanDown ^ 2)) = q11EdgeS005G003082TAtanP5 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082TAtanDown ^ 2) 4 q11EdgeS005G003082TAtanP4 q11EdgeS005G003082TAtanP5 q11EdgeS005G003082TAtanP4_exact hBridge19
private theorem root158SharedFracBridge_4b871f52165274ce : q11EdgeS005G003082TAtanP6 = N3.frac (716600271798199646783625786743157275530555367981067798396001988088872603957069847507043187805285924137194291083468272049361) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G003082TAtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082TAtanP6_exact : (q11EdgeS005G003082TAtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G003082TAtanP6 := by
  have hBridge1 : q11EdgeS005G003082TAtanP5 = N3.frac (2395507162883909746201503110758703927897170961936846997480905706192716635734213843566034224639768747449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9e990a58bcbaed79
  have hBridge2 : q11EdgeS005G003082TAtanDown = N3.frac (17295763867) (549755813888) := by simp only [q11EdgeS005G003082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (17295763867 : Int) * (17295763867 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (299143447743022793689 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge7 : (q11EdgeS005G003082TAtanDown * q11EdgeS005G003082TAtanDown) = N3.frac (299143447743022793689) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G003082TAtanDown ^ 2) = (q11EdgeS005G003082TAtanDown * q11EdgeS005G003082TAtanDown) := pow_two q11EdgeS005G003082TAtanDown
  have hBridge9 : (q11EdgeS005G003082TAtanDown ^ 2) = N3.frac (299143447743022793689) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (2395507162883909746201503110758703927897170961936846997480905706192716635734213843566034224639768747449 : Int) * (299143447743022793689 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (716600271798199646783625786743157275530555367981067798396001988088872603957069847507043187805285924137194291083468272049361 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G003082TAtanP5 * (q11EdgeS005G003082TAtanDown ^ 2)) = N3.frac (716600271798199646783625786743157275530555367981067798396001988088872603957069847507043187805285924137194291083468272049361) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G003082TAtanP6 = N3.frac (716600271798199646783625786743157275530555367981067798396001988088872603957069847507043187805285924137194291083468272049361) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_4b871f52165274ce
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (716600271798199646783625786743157275530555367981067798396001988088872603957069847507043187805285924137194291083468272049361 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (716600271798199646783625786743157275530555367981067798396001988088872603957069847507043187805285924137194291083468272049361 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G003082TAtanP5 * (q11EdgeS005G003082TAtanDown ^ 2)) = q11EdgeS005G003082TAtanP6 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082TAtanDown ^ 2) 5 q11EdgeS005G003082TAtanP5 q11EdgeS005G003082TAtanP6 q11EdgeS005G003082TAtanP5_exact hBridge19
def q11EdgeS005G003082TAtanSeries : QI := ⟨((593582495207672141872660541633952721597760934778678346739813505228063667583934583261690311554275342059813305598352730856001535157456725754535912143038948253 : Rat) / (45045 * 2 ^ 507)), ((593582495224837567184258033640136037124729175324701365507575445719696952671898544994011544172290499285886045583199445121288876637908135621703782105871309923 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS005G003082TAtanShifted : QI := ⟨((1214862359276455961123647660467983715780968480408110381218229907112000823428110727727894155350661747462570202609994888004799599380793013744947953852326603992652051501649677 : Rat) / (4295825958251953125 * 2 ^ 507)), ((1214862359278092983650433613669045591551100115041403887540675449117065458354770802321517812292645292154384291751113483072626980313441360705224555114603669826111062531010803 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G003082TAtanPositive : QI := ⟨((1214862359276455961123647660467983715780968480408110381218229907112000823428110727727894155350661747462570202609994888004799599380793013744947953852326603992652051501649677 : Rat) / (4295825958251953125 * 2 ^ 507)), ((1214862359278092983650433613669045591551100115041403887540675449117065458354770802321517812292645292154384291751113483072626980313441360705224555114603669826111062531010803 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G003082TAtanValue : QI := ⟨((742117073413 : Rat) / 1099511627776), ((742117073415 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_980655bafb834797 : q11EdgeS005G003082TAtanSeries.lo = N3.frac (593582495207672141872660541633952721597760934778678346739813505228063667583934583261690311554275342059813305598352730856001535157456725754535912143038948253) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G003082TAtanSeries, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
private theorem root158SharedFracBridge_50a49399bccbbfc1 : q11EdgeS005G003082TAtanSeries.hi = N3.frac (593582495224837567184258033640136037124729175324701365507575445719696952671898544994011544172290499285886045583199445121288876637908135621703782105871309923) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G003082TAtanSeries, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
theorem q11EdgeS005G003082TAtanSeries_exact : atser q11EdgeS005G003082TAtanRatio = q11EdgeS005G003082TAtanSeries := by
  exact q11Atser082_exact q11EdgeS005G003082TAtanRatio q11EdgeS005G003082TAtanDown q11EdgeS005G003082TAtanUp q11EdgeS005G003082TAtanH0 q11EdgeS005G003082TAtanP6 q11EdgeS005G003082TAtanSeries
    q11EdgeS005G003082TAtanDown_exact q11EdgeS005G003082TAtanUp_exact q11EdgeS005G003082TAtanH0_exact q11EdgeS005G003082TAtanP6_exact
    (by
      have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hBridge2 : q11EdgeS005G003082TAtanSeries.lo = N3.frac (593582495207672141872660541633952721597760934778678346739813505228063667583934583261690311554275342059813305598352730856001535157456725754535912143038948253) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_980655bafb834797
      have hBridge3 : q11EdgeS005G003082TAtanSeries.hi = N3.frac (593582495224837567184258033640136037124729175324701365507575445719696952671898544994011544172290499285886045583199445121288876637908135621703782105871309923) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_50a49399bccbbfc1
      have hBridge4 : q11EdgeS005G003082TAtanDown = N3.frac (17295763867) (549755813888) := by simp only [q11EdgeS005G003082TAtanDown, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge5 : q11EdgeS005G003082TAtanUp = N3.frac (34591527735) (1099511627776) := by simp only [q11EdgeS005G003082TAtanUp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge6 : q11EdgeS005G003082TAtanH0 = N3.frac (8734907767675203623300289976825097225487831823211369744261176052460892839107267317786924730784570311153386201053125127517) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b2690eee10084cb9
      have hBridge7 : q11EdgeS005G003082TAtanP6 = N3.frac (716600271798199646783625786743157275530555367981067798396001988088872603957069847507043187805285924137194291083468272049361) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_4b871f52165274ce
      have hInt8 : 0 < (1 : Int) := by decide +kernel
      have hInt9 : 0 < (549755813888 : Int) := by decide +kernel
      have hInt10 : (0 : Int) * 549755813888 ≤ (17295763867 : Int) * 1 := by decide +kernel
      have hBridge11 : (0 : Rat) ≤ q11EdgeS005G003082TAtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
      have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
      have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
      have hInt15 : (17295763867 : Int) * (8734907767675203623300289976825097225487831823211369744261176052460892839107267317786924730784570311153386201053125127517 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (151076902149734417419744634671793783971354393096071940726369479379078806797190518612089099163752473748767684150871038927938296028239 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
      have hBridge16 : (q11EdgeS005G003082TAtanDown * q11EdgeS005G003082TAtanH0) = N3.frac (151076902149734417419744634671793783971354393096071940726369479379078806797190518612089099163752473748767684150871038927938296028239) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
      have hInt17 : (2 : Int)*6+1 = 13 := by decide +kernel
      have hBridge18 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
      have hBridge19 : ((2 : Rat)*6+1) = (13 : Rat) := by exact_mod_cast hInt17
      have hBridge20 : ((2 : Rat)*6+1) = N3.frac (13) (1) := hBridge19.trans hBridge18
      have hInt21 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt22 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt24 : (17295763867 : Int) * (716600271798199646783625786743157275530555367981067798396001988088872603957069847507043187805285924137194291083468272049361 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (12394149088049680566492397649601747215619542787969841167574811742847687168286889887707517595651159318295788170480130820752264024238987 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
      have hBridge25 : (q11EdgeS005G003082TAtanDown * q11EdgeS005G003082TAtanP6) = N3.frac (12394149088049680566492397649601747215619542787969841167574811742847687168286889887707517595651159318295788170480130820752264024238987) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt21 hInt22 hInt23 hInt24)
      have hInt26 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt27 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt28 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt29 : (13 : Int) ≠ 0 := by decide +kernel
      have hInt30 : (12394149088049680566492397649601747215619542787969841167574811742847687168286889887707517595651159318295788170480130820752264024238987 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (12394149088049680566492397649601747215619542787969841167574811742847687168286889887707517595651159318295788170480130820752264024238987 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
      have hBridge31 : ((q11EdgeS005G003082TAtanDown * q11EdgeS005G003082TAtanP6) / ((2 : Rat)*6+1)) = N3.frac (12394149088049680566492397649601747215619542787969841167574811742847687168286889887707517595651159318295788170480130820752264024238987) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge25 hBridge20).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
      have hInt32 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
      have hInt33 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt34 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt35 : ((151076902149734417419744634671793783971354393096071940726369479379078806797190518612089099163752473748767684150871038927938296028239 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (12394149088049680566492397649601747215619542787969841167574811742847687168286889887707517595651159318295788170480130820752264024238987 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (593582495207672141872660541633952721597760934778678346739813505228063667583934583261690311554275342059813305598352730856001535157456725754535912143038948253 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
      have hBridge36 : ((q11EdgeS005G003082TAtanDown * q11EdgeS005G003082TAtanH0) - ((q11EdgeS005G003082TAtanDown * q11EdgeS005G003082TAtanP6) / ((2 : Rat)*6+1))) = N3.frac (593582495207672141872660541633952721597760934778678346739813505228063667583934583261690311554275342059813305598352730856001535157456725754535912143038948253) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge31).trans (N3.sub hInt32 hInt33 hInt34 hInt35)
      have hInt37 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
      have hInt38 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt39 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt40 : ((151076902149734417419744634671793783971354393096071940726369479379078806797190518612089099163752473748767684150871038927938296028239 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (12394149088049680566492397649601747215619542787969841167574811742847687168286889887707517595651159318295788170480130820752264024238987 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (593582495207672141958551994814137007923553250490418454944056936748694666875228028639624783630503488981626402536215264931791347178884032342349101831015128163 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
      have hBridge41 : ((q11EdgeS005G003082TAtanDown * q11EdgeS005G003082TAtanH0) + ((q11EdgeS005G003082TAtanDown * q11EdgeS005G003082TAtanP6) / ((2 : Rat)*6+1))) = N3.frac (593582495207672141958551994814137007923553250490418454944056936748694666875228028639624783630503488981626402536215264931791347178884032342349101831015128163) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge31).trans (N3.add hInt37 hInt38 hInt39 hInt40)
      have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt43 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt45 : ((34591527735 : Int) * 549755813888 - (17295763867 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
      have hBridge46 : (q11EdgeS005G003082TAtanUp - q11EdgeS005G003082TAtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt42 hInt43 hInt44 hInt45)
      have hInt47 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt48 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt49 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt50 : ((593582495207672141958551994814137007923553250490418454944056936748694666875228028639624783630503488981626402536215264931791347178884032342349101831015128163 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (593582495224837567184258033640136037124729175324701365507575445719696952671898544994011544172290499285886045583199445121288876637908135621703782105871309923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
      have hBridge51 : (((q11EdgeS005G003082TAtanDown * q11EdgeS005G003082TAtanH0) + ((q11EdgeS005G003082TAtanDown * q11EdgeS005G003082TAtanP6) / ((2 : Rat)*6+1))) + (q11EdgeS005G003082TAtanUp - q11EdgeS005G003082TAtanDown)) = N3.frac (593582495224837567184258033640136037124729175324701365507575445719696952671898544994011544172290499285886045583199445121288876637908135621703782105871309923) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge41 hBridge46).trans (N3.add hInt47 hInt48 hInt49 hInt50)
      have hInt52 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt54 : (593582495207672141872660541633952721597760934778678346739813505228063667583934583261690311554275342059813305598352730856001535157456725754535912143038948253 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (593582495207672141872660541633952721597760934778678346739813505228063667583934583261690311554275342059813305598352730856001535157456725754535912143038948253 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
      have hBridge55 : ((q11EdgeS005G003082TAtanDown * q11EdgeS005G003082TAtanH0) - ((q11EdgeS005G003082TAtanDown * q11EdgeS005G003082TAtanP6) / ((2 : Rat)*6+1))) = q11EdgeS005G003082TAtanSeries.lo := by simpa only [hBridge36, hBridge2] using N3.eq hInt52 hInt53 hInt54
      have hInt56 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt58 : (593582495224837567184258033640136037124729175324701365507575445719696952671898544994011544172290499285886045583199445121288876637908135621703782105871309923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (593582495224837567184258033640136037124729175324701365507575445719696952671898544994011544172290499285886045583199445121288876637908135621703782105871309923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
      have hBridge59 : (((q11EdgeS005G003082TAtanDown * q11EdgeS005G003082TAtanH0) + ((q11EdgeS005G003082TAtanDown * q11EdgeS005G003082TAtanP6) / ((2 : Rat)*6+1))) + (q11EdgeS005G003082TAtanUp - q11EdgeS005G003082TAtanDown)) = q11EdgeS005G003082TAtanSeries.hi := by simpa only [hBridge51, hBridge3] using N3.eq hInt56 hInt57 hInt58
      simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan]
      exact ⟨hBridge55, hBridge59⟩)
private theorem root158SharedFracBridge_3a8a2813f4550545 : q11EdgeS005G003082TAtanShifted.lo = N3.frac (1214862359276455961123647660467983715780968480408110381218229907112000823428110727727894155350661747462570202609994888004799599380793013744947953852326603992652051501649677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G003082TAtanShifted, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
private theorem root158SharedFracBridge_5ced73c150404466 : q11EdgeS005G003082TAtanShifted.hi = N3.frac (1214862359278092983650433613669045591551100115041403887540675449117065458354770802321517812292645292154384291751113483072626980313441360705224555114603669826111062531010803) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G003082TAtanShifted, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
theorem q11EdgeS005G003082TAtanShifted_exact : atanS q11EdgeS005G003082TAtanReduced = q11EdgeS005G003082TAtanShifted := by
  exact q11AtanS082_exact q11EdgeS005G003082TAtanReduced q11EdgeS005G003082TAtanRatio q11EdgeS005G003082TAtanIndex q11EdgeS005G003082TAtanSeries q11EdgeS005G003082TAtanShifted
    q11EdgeS005G003082TAtanIndex_exact q11EdgeS005G003082TAtanRatio_exact q11EdgeS005G003082TAtanSeries_exact
    (by
      have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hBridge2 : q11EdgeS005G003082TAtanShifted.lo = N3.frac (1214862359276455961123647660467983715780968480408110381218229907112000823428110727727894155350661747462570202609994888004799599380793013744947953852326603992652051501649677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3a8a2813f4550545
      have hBridge3 : q11EdgeS005G003082TAtanShifted.hi = N3.frac (1214862359278092983650433613669045591551100115041403887540675449117065458354770802321517812292645292154384291751113483072626980313441360705224555114603669826111062531010803) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5ced73c150404466
      have hInt4 : (10 : Int)^21 = 1000000000000000000000 := by decide +kernel
      have hBridge5 : (1000000000000000000000 : Rat) = N3.frac (1000000000000000000000) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1000000000000000000000 : Int)
      have hBridge6 : ((10 : Rat)^21) = (1000000000000000000000 : Rat) := by exact_mod_cast hInt4
      have hBridge7 : ((10 : Rat)^21) = N3.frac (1000000000000000000000) (1) := hBridge6.trans hBridge5
      have hBridge8 : (643501108793284386802 : Rat) = N3.frac (643501108793284386802) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (643501108793284386802 : Int)
      have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt11 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt12 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt13 : (643501108793284386802 : Int) * 1 * (500000000000000000000 : Int) = (321750554396642193401 : Int) * 1 * (1000000000000000000000 : Int) := by decide +kernel
      have hBridge14 : ((643501108793284386802 : Rat) / ((10 : Rat)^21)) = N3.frac (321750554396642193401) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge8 hBridge7).trans (N3.div hInt9 hInt12 hInt10 hInt11 hInt13)
      have hBridge15 : (643501108793284386803 : Rat) = N3.frac (643501108793284386803) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (643501108793284386803 : Int)
      have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt18 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt19 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt20 : (643501108793284386803 : Int) * 1 * (1000000000000000000000 : Int) = (643501108793284386803 : Int) * 1 * (1000000000000000000000 : Int) := by decide +kernel
      have hBridge21 : ((643501108793284386803 : Rat) / ((10 : Rat)^21)) = N3.frac (643501108793284386803) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge15 hBridge7).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
      have hBridge22 : q11EdgeS005G003082TAtanSeries.lo = N3.frac (593582495207672141872660541633952721597760934778678346739813505228063667583934583261690311554275342059813305598352730856001535157456725754535912143038948253) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_980655bafb834797
      have hBridge23 : q11EdgeS005G003082TAtanSeries.hi = N3.frac (593582495224837567184258033640136037124729175324701365507575445719696952671898544994011544172290499285886045583199445121288876637908135621703782105871309923) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_50a49399bccbbfc1
      have hInt24 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt25 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
      have hInt27 : ((321750554396642193401 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (593582495207672141872660541633952721597760934778678346739813505228063667583934583261690311554275342059813305598352730856001535157456725754535912143038948253 : Int) * 500000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1214862359276455961123647660467983715780968480408110381218229907112000823428110727727894155350661747462570202609994888004799599380793013744947953852326603992652051501649677 : Int) * 500000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
      have hBridge28 : (((643501108793284386802 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G003082TAtanSeries.lo) = N3.frac (1214862359276455961123647660467983715780968480408110381218229907112000823428110727727894155350661747462570202609994888004799599380793013744947953852326603992652051501649677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge14 hBridge22).trans (N3.add hInt24 hInt25 hInt26 hInt27)
      have hInt29 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt30 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
      have hInt32 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (593582495224837567184258033640136037124729175324701365507575445719696952671898544994011544172290499285886045583199445121288876637908135621703782105871309923 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1214862359278092983650433613669045591551100115041403887540675449117065458354770802321517812292645292154384291751113483072626980313441360705224555114603669826111062531010803 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
      have hBridge33 : (((643501108793284386803 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G003082TAtanSeries.hi) = N3.frac (1214862359278092983650433613669045591551100115041403887540675449117065458354770802321517812292645292154384291751113483072626980313441360705224555114603669826111062531010803) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge23).trans (N3.add hInt29 hInt30 hInt31 hInt32)
      have hInt34 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
      have hInt35 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
      have hInt36 : (1214862359276455961123647660467983715780968480408110381218229907112000823428110727727894155350661747462570202609994888004799599380793013744947953852326603992652051501649677 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1214862359276455961123647660467983715780968480408110381218229907112000823428110727727894155350661747462570202609994888004799599380793013744947953852326603992652051501649677 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
      have hBridge37 : (((643501108793284386802 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G003082TAtanSeries.lo) = q11EdgeS005G003082TAtanShifted.lo := by simpa only [hBridge28, hBridge2] using N3.eq hInt34 hInt35 hInt36
      have hInt38 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
      have hInt39 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
      have hInt40 : (1214862359278092983650433613669045591551100115041403887540675449117065458354770802321517812292645292154384291751113483072626980313441360705224555114603669826111062531010803 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1214862359278092983650433613669045591551100115041403887540675449117065458354770802321517812292645292154384291751113483072626980313441360705224555114603669826111062531010803 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
      have hBridge41 : (((643501108793284386803 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G003082TAtanSeries.hi) = q11EdgeS005G003082TAtanShifted.hi := by simpa only [hBridge33, hBridge3] using N3.eq hInt38 hInt39 hInt40
      simp only [q11QIFields082, q11EdgeS005G003082TAtanIndex, atTab, add, pt]
      exact ⟨hBridge37, hBridge41⟩)
private theorem root158SharedFracBridge_9b31a1d9e33f41b5 : q11EdgeS005G003082TAtanPositive.lo = N3.frac (1214862359276455961123647660467983715780968480408110381218229907112000823428110727727894155350661747462570202609994888004799599380793013744947953852326603992652051501649677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G003082TAtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a9cf09839dafc9b6 : q11EdgeS005G003082TAtanPositive.hi = N3.frac (1214862359278092983650433613669045591551100115041403887540675449117065458354770802321517812292645292154384291751113483072626980313441360705224555114603669826111062531010803) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G003082TAtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082TAtanPositive_exact : atanP q11EdgeS005G003082TAtanMagnitude = q11EdgeS005G003082TAtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G003082TAtanMagnitude q11EdgeS005G003082TAtanReduced q11EdgeS005G003082TAtanShifted q11EdgeS005G003082TAtanPositive q11EdgeS005G003082TAtanReduced_exact q11EdgeS005G003082TAtanShifted_exact ?_
  have hBridge1 : q11EdgeS005G003082TAtanMagnitude = N3.frac (800345449) (1000000000) := by simp only [q11EdgeS005G003082TAtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082TAtanShifted.lo = N3.frac (1214862359276455961123647660467983715780968480408110381218229907112000823428110727727894155350661747462570202609994888004799599380793013744947953852326603992652051501649677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3a8a2813f4550545
  have hBridge3 : q11EdgeS005G003082TAtanShifted.hi = N3.frac (1214862359278092983650433613669045591551100115041403887540675449117065458354770802321517812292645292154384291751113483072626980313441360705224555114603669826111062531010803) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5ced73c150404466
  have hBridge4 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt5 : 0 < (1000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (800345449 : Int) * 1 ≤ (1 : Int) * 1000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G003082TAtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G003082TAtanPositive.lo = N3.frac (1214862359276455961123647660467983715780968480408110381218229907112000823428110727727894155350661747462570202609994888004799599380793013744947953852326603992652051501649677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9b31a1d9e33f41b5
  have hBridge10 : q11EdgeS005G003082TAtanPositive.hi = N3.frac (1214862359278092983650433613669045591551100115041403887540675449117065458354770802321517812292645292154384291751113483072626980313441360705224555114603669826111062531010803) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a9cf09839dafc9b6
  have hInt11 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (1214862359276455961123647660467983715780968480408110381218229907112000823428110727727894155350661747462570202609994888004799599380793013744947953852326603992652051501649677 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1214862359276455961123647660467983715780968480408110381218229907112000823428110727727894155350661747462570202609994888004799599380793013744947953852326603992652051501649677 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : q11EdgeS005G003082TAtanShifted.lo = q11EdgeS005G003082TAtanPositive.lo := by simpa only [hBridge2, hBridge9] using N3.eq hInt11 hInt12 hInt13
  have hInt15 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt17 : (1214862359278092983650433613669045591551100115041403887540675449117065458354770802321517812292645292154384291751113483072626980313441360705224555114603669826111062531010803 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1214862359278092983650433613669045591551100115041403887540675449117065458354770802321517812292645292154384291751113483072626980313441360705224555114603669826111062531010803 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge18 : q11EdgeS005G003082TAtanShifted.hi = q11EdgeS005G003082TAtanPositive.hi := by simpa only [hBridge3, hBridge10] using N3.eq hInt15 hInt16 hInt17
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge14, hBridge18⟩
theorem q11EdgeS005G003082TAtanValue_exact : atanI q11LiteralS005G003082T = q11EdgeS005G003082TAtanValue := by
  refine q11AtanI082_exact q11LiteralS005G003082T q11EdgeS005G003082TAtanMagnitude q11EdgeS005G003082TAtanPositive q11EdgeS005G003082TAtanValue q11EdgeS005G003082TAtanMagnitude_exact q11EdgeS005G003082TAtanPositive_exact ?_
  have hBridge1 : q11LiteralS005G003082T = N3.frac (800345449) (1000000000) := by simp only [q11LiteralS005G003082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082TAtanPositive.lo = N3.frac (1214862359276455961123647660467983715780968480408110381218229907112000823428110727727894155350661747462570202609994888004799599380793013744947953852326603992652051501649677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9b31a1d9e33f41b5
  have hBridge3 : q11EdgeS005G003082TAtanPositive.hi = N3.frac (1214862359278092983650433613669045591551100115041403887540675449117065458354770802321517812292645292154384291751113483072626980313441360705224555114603669826111062531010803) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a9cf09839dafc9b6
  have hBridge4 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1000000000 ≤ (800345449 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11LiteralS005G003082T := by simpa only [hBridge4, hBridge1] using N3.le hInt5 hInt6 hInt7
  have hInt9 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt10 : (742117073413 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (1214862359276455961123647660467983715780968480408110381218229907112000823428110727727894155350661747462570202609994888004799599380793013744947953852326603992652051501649677 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1681952469999923282361489441763880363220689417169955878620939202434395987817638210695482767959525402169486944028518619733593214747924169624719374626709889764621507574628352 rfl
  have hInt11 : (1214862359276455961123647660467983715780968480408110381218229907112000823428110727727894155350661747462570202609994888004799599380793013744947953852326603992652051501649677 : Int) * 1099511627776 < ((742117073413 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 117972822147070254439586362601344292682614305535242527656830080718562347864106971491002843720410544593961428609737525268972597277337152764040189890666110235378492425371647 rfl
  have hBridge12 : (rdn q11EdgeS005G003082TAtanPositive.lo) = N3.frac (742117073413) 1099511627776 := root129_rdn_cert (742117073413 : Int) hInt9 hBridge2 hInt10 hInt11
  have hInt13 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : ((742117073415 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (1214862359278092983650433613669045591551100115041403887540675449117065458354770802321517812292645292154384291751113483072626980313441360705224555114603669826111062531010803 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1681952480985333711191714477111982904761625675027402887446369503584638647600621783131126774582542869328110807879351211770036391612010312327112768968965231232610485170864127 rfl
  have hInt15 : (1214862359278092983650433613669045591551100115041403887540675449117065458354770802321517812292645292154384291751113483072626980313441360705224555114603669826111062531010803 : Int) * 1099511627776 ≤ (742117073415 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 117972811161659825609361327253241751141678047677795518831399779568319688081123399055358837097393077435337564758904933232529420413251010061646795548410768767389514829135872 rfl
  have hBridge16 : (rup q11EdgeS005G003082TAtanPositive.hi) = N3.frac (742117073415) 1099511627776 := root129_rup_cert (742117073415 : Int) hInt13 hBridge3 hInt14 hInt15
  have hBridge17 : q11EdgeS005G003082TAtanValue.lo = N3.frac (742117073413) (1099511627776) := by simp only [q11EdgeS005G003082TAtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge18 : q11EdgeS005G003082TAtanValue.hi = N3.frac (742117073415) (1099511627776) := by simp only [q11EdgeS005G003082TAtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (742117073413 : Int) * 1099511627776 = (742117073413 : Int) * 1099511627776 := by decide +kernel
  have hBridge22 : (rdn q11EdgeS005G003082TAtanPositive.lo) = q11EdgeS005G003082TAtanValue.lo := by simpa only [hBridge12, hBridge17] using N3.eq hInt19 hInt20 hInt21
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (742117073415 : Int) * 1099511627776 = (742117073415 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rup q11EdgeS005G003082TAtanPositive.hi) = q11EdgeS005G003082TAtanValue.hi := by simpa only [hBridge16, hBridge18] using N3.eq hInt23 hInt24 hInt25
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge22, hBridge26⟩
def q11EdgeS005G003082T : QI := ⟨((742117073413 : Rat) / 549755813888), ((742117073415 : Rat) / 549755813888)⟩
theorem q11EdgeS005G003082T_exact : smul 2 (atanI q11LiteralS005G003082T) = q11EdgeS005G003082T := by
  exact q11TFromAtan082_exact q11LiteralS005G003082T q11EdgeS005G003082TAtanValue q11EdgeS005G003082T q11EdgeS005G003082TAtanValue_exact
    (by
      have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
      have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hInt3 : 0 < (1 : Int) := by decide +kernel
      have hInt4 : 0 < (1 : Int) := by decide +kernel
      have hInt5 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
      have hBridge6 : (0 : Rat) ≤ (2 : Rat) := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
      have hBridge7 : q11EdgeS005G003082TAtanValue.lo = N3.frac (742117073413) (1099511627776) := by simp only [q11EdgeS005G003082TAtanValue, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge8 : q11EdgeS005G003082TAtanValue.hi = N3.frac (742117073415) (1099511627776) := by simp only [q11EdgeS005G003082TAtanValue, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge9 : q11EdgeS005G003082T.lo = N3.frac (742117073413) (549755813888) := by simp only [q11EdgeS005G003082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge10 : q11EdgeS005G003082T.hi = N3.frac (742117073415) (549755813888) := by simp only [q11EdgeS005G003082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt14 : (2 : Int) * (742117073413 : Int) * (549755813888 : Int) = (742117073413 : Int) * 1 * 1099511627776 := by decide +kernel
      have hBridge15 : ((2 : Rat) * q11EdgeS005G003082TAtanValue.lo) = N3.frac (742117073413) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge7).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
      have hInt16 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt18 : (742117073413 : Int) * 549755813888 = (742117073413 : Int) * 549755813888 := by decide +kernel
      have hBridge19 : ((2 : Rat) * q11EdgeS005G003082TAtanValue.lo) = q11EdgeS005G003082T.lo := by simpa only [hBridge15, hBridge9] using N3.eq hInt16 hInt17 hInt18
      have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt23 : (2 : Int) * (742117073415 : Int) * (549755813888 : Int) = (742117073415 : Int) * 1 * 1099511627776 := by decide +kernel
      have hBridge24 : ((2 : Rat) * q11EdgeS005G003082TAtanValue.hi) = N3.frac (742117073415) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge8).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
      have hInt25 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt26 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt27 : (742117073415 : Int) * 549755813888 = (742117073415 : Int) * 549755813888 := by decide +kernel
      have hBridge28 : ((2 : Rat) * q11EdgeS005G003082TAtanValue.hi) = q11EdgeS005G003082T.hi := by simpa only [hBridge24, hBridge10] using N3.eq hInt25 hInt26 hInt27
      simp only [q11QIFields082, smul, if_pos hBridge6]
      exact ⟨hBridge19, hBridge28⟩)

end Li2Lean.P0.Q11Data
end
